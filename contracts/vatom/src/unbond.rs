//! Redemption and the batched unbonding lifecycle (request -> process ->
//! finalize -> claim).

use cosmwasm_std::{
    attr, coin, from_json, to_json_binary, BankMsg, Decimal, DepsMut, Env, MessageInfo, Order,
    Reply, Response, StdError, StdResult, Storage, SubMsg, Uint128,
};
use serde::{Deserialize, Serialize};

use crate::consts::*;
use crate::error::ContractError;
use crate::helpers::*;
use crate::proto::*;
use crate::state::*;

/// Rides along with each undelegation submessage so its reply knows which
/// `(batch, validator)` entry the chain's completion time belongs to. Carried in
/// the submessage `payload` rather than encoded into the reply id (which stays a
/// single constant) or parked in storage.
#[derive(Serialize, Deserialize)]
struct UndelegatePayload {
    batch_id: u64,
    validator: String,
}

pub(crate) fn execute_redeem(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    receiver: Option<String>,
    min_atom_out: Option<Uint128>,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_not_paused(&config)?;
    let vatom = one_coin(&info, &config.receipt_denom)?;
    if vatom < config.min_redeem_amount {
        return Err(ContractError::InvalidReceiptFunds);
    }
    let receiver = receiver
        .map(|receiver| deps.api.addr_validate(&receiver))
        .transpose()?
        .unwrap_or_else(|| info.sender.clone());
    // Re-price against live delegations *before* quoting this exit, exactly as `Stake`
    // does before pricing a mint.
    //
    // Folding the correction in at `ProcessUnbondBatch` is not a substitute. Processing
    // rescales the batch's aggregate
    // `backing`, but each request's `atom_amount` was already written at whatever rate
    // was stored when it arrived, and `claim_payout` applies one uniform
    // `slashing_effect` across the batch. So a request priced before anyone reconciled
    // keeps its inflated figure and is paid out of its batch-mates' share: with pool
    // and supply both 1000 against a live delegation slashed to 900, two 100-vATOM
    // exits into one batch settle at 94 and 86 instead of 90 and 90.
    //
    // The pool itself is unharmed either way — the proportional split at processing
    // keeps continuing holders whole — so the entire loss lands inside the batch, on
    // whoever redeemed later. It would also be worth front-running: see a slash land,
    // redeem in the same block, take a larger slice of whatever the batch realizes.
    reconcile_pool(deps.storage, &deps.querier, &env.contract.address, &config)?;

    // vATOM sent to this contract by plain bank transfer is deliberately left alone.
    // It stays in the supply and can never be redeemed, so it behaves exactly like
    // more locked supply: its backing stays in the pool, attributed to nobody.
    // Burning it here would make the stray's backing extractable by whoever staked
    // just before the burn and redeemed just after, and with `LOCKED_RECEIPT_SUPPLY`
    // there is no floor on redemptions that stray supply could block, so nothing
    // needs absorbing.
    let atom_due = atom_for_receipt(deps.storage, vatom, env.block.time.seconds())?;
    if atom_due.is_zero() {
        return Err(ContractError::ZeroAmount);
    }
    // The redeemer's own bound on what this exit is worth. The only things that move the
    // rate inside a block are a slash reconciled above and the vesting schedule, but only
    // the redeemer knows what they were willing to accept.
    if let Some(minimum) = min_atom_out {
        if atom_due < minimum {
            return Err(ContractError::SlippageExceeded {
                actual: atom_due.to_string(),
                minimum: minimum.to_string(),
            });
        }
    }

    // Burn the vATOM and reduce the pool now, so the exchange rate immediately
    // reflects the exit. The ATOM stays delegated until `ProcessUnbondBatch`
    // dispatches this batch's aggregated undelegation; the proceeds are paid at
    // `Claim` after the unbonding period. `backing` tracks alongside `total_atom`
    // so the open batch's still-bonded ATOM shares any pre-process slash with the
    // pool (see `UnbondBatch.backing` and `ProcessUnbondBatch`).
    let batch_id = STATE.load(deps.storage)?.current_unbond_batch_id;
    let mut batch = UNBOND_BATCHES
        .may_load(deps.storage, batch_id)?
        .ok_or(ContractError::UnbondBatchNotFound)?;

    let response = Response::new().add_message(burn_msg(
        env.contract.address.as_str(),
        &config.receipt_denom,
        vatom,
    )?);

    // Join the batch at its current backing per unit, so a slash reconciled before this
    // request arrived stays with the requests that were here for it (`UnbondBatch::total_units`).
    // Unimpaired, `backing == units` and this is 1:1. Floored, so rounding favors the
    // requests already in the batch. `max(1)`: if the existing backing has been written off
    // entirely, the newcomer's units dwarf the old ones and they share under 1 uatom of it.
    let units_before = batch.units();
    let units = if units_before.is_zero() {
        atom_due
    } else {
        atom_due
            .checked_multiply_ratio(units_before, batch.backing.max(Uint128::one()))
            .map_err(|_| ContractError::Overflow)?
    };
    batch.total_units = Some(checked_add(units_before, units)?);
    batch.total_atom = checked_add(batch.total_atom, atom_due)?;
    batch.backing = checked_add(batch.backing, atom_due)?;
    batch.request_count = batch
        .request_count
        .checked_add(1)
        .ok_or(ContractError::Overflow)?;
    UNBOND_BATCHES.save(deps.storage, batch_id, &batch)?;

    let withdrawal = next_withdrawal(
        deps.storage,
        info.sender.clone(),
        receiver.clone(),
        atom_due,
        units,
        batch_id,
        env.block.time.seconds(),
    )?;
    let request_id = withdrawal.id;
    WITHDRAWALS.save(deps.storage, request_id, &withdrawal)?;
    // Index for both parties who may claim it, so either can list their withdrawals.
    WITHDRAWALS_BY_CLAIMANT.save(deps.storage, (&withdrawal.owner, request_id), &())?;
    if withdrawal.receiver != withdrawal.owner {
        WITHDRAWALS_BY_CLAIMANT.save(deps.storage, (&withdrawal.receiver, request_id), &())?;
    }

    STATE.update(deps.storage, |mut state| -> Result<_, ContractError> {
        state.total_pooled_atom = checked_sub(state.total_pooled_atom, atom_due)?;
        state.total_receipt_supply = checked_sub(state.total_receipt_supply, vatom)?;
        state.pending_claim_atom = checked_add(state.pending_claim_atom, atom_due)?;
        Ok(state)
    })?;

    Ok(response.add_attributes([
        attr("action", "redeem"),
        attr("owner", info.sender),
        attr("receiver", receiver),
        attr("burned_vatom", vatom),
        attr("atom_due", atom_due),
        attr("request_id", request_id.to_string()),
        attr("batch_id", batch_id.to_string()),
    ]))
}

/// Close the open unbond batch (when old enough) and dispatch its aggregated chain
/// undelegation: one `MsgUndelegate` per validator, split proportional to the
/// contract's current live delegation. Then open a fresh batch.
///
/// Processing is **time-based only** (`unbond_batch_seconds`). A new batch opens
/// with `created_at = now`, so two processes are always ≥ `unbond_batch_seconds`
/// apart; with `unbond_batch_seconds ≥ ceil(unbonding_period / 7)` (enforced by
/// `validate_batch_window`) at most 7 batches can be unbonding per validator at
/// once, keeping the contract under Cosmos's 7-entries-per-(delegator,validator)
/// limit *by construction* — there is no early "full batch" path that could create
/// entries faster than the cadence and exhaust the limit. Process gas is
/// `O(validators)` regardless of how many requests the batch holds (requests are
/// only counters here), so batch size is not a gas concern.
///
/// Slashing in the pre-process window is shared between continuing holders and this
/// exiting batch: the live `AllDelegations` total backs both `total_pooled_atom`
/// and `batch.backing`, so the batch undelegates its *proportional* slashed share
/// and the pool keeps the rest. Reading the live delegation also bounds every
/// `MsgUndelegate` by the actual delegation, so a slash can't make one exceed the
/// delegation and brick the batch.
///
/// This protects the pool, and that is all it protects. It does not stop a redeemer
/// front-running a slash to exit at the stale rate: rescaling the batch's total leaves
/// each already-recorded request's `atom_amount` alone, so a stale one would simply be
/// paid a larger fraction of the batch. That is closed where it arises, by `Redeem`
/// reconciling before it quotes.
///
/// The undelegations are `reply_on_success` submessages: their replies carry the
/// chain's own `MsgUndelegateResponse.completion_time`, from which the batch's
/// `first_arrival_at` / `claimable_at` are built. Maturity is therefore a fact
/// reported by the staking module, not a local `now + configured_period`
/// forecast — see [`record_unbonding_completion`] and
/// [`execute_finalize_unbond_batch`].
pub(crate) fn execute_process_unbond_batch(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_not_paused(&config)?;

    let state = STATE.load(deps.storage)?;
    let batch_id = state.current_unbond_batch_id;
    let batch = UNBOND_BATCHES
        .may_load(deps.storage, batch_id)?
        .ok_or(ContractError::UnbondBatchNotFound)?;
    if batch.total_atom.is_zero() {
        return Err(ContractError::UnbondBatchEmpty);
    }
    let now = env.block.time.seconds();
    if now
        < batch
            .created_at
            .saturating_add(effective_batch_seconds(&config, &state))
    {
        return Err(ContractError::UnbondBatchNotReady);
    }

    // Re-price the pool and this batch against live delegation before undelegating, via
    // the one shared implementation — then reload both, since it rewrites them.
    //
    // Sharing it matters. `reconcile_pool` also scales the still-vesting reward lump down
    // with the pool. A separate copy that skipped that step would leave the full unslashed
    // lump subtracted from a slashed pool, under-stating the rate until the lump vested
    // out: redeemers in that window would be under-paid, and depositors over-minted, by up
    // to the slash fraction of the lump. Two copies of one proportional split also tend to
    // drift apart, since a fix applied to one is easily missed in the other, so `Stake`,
    // `Redeem`, `Reconcile`, `RestakeRewards` and this path all reconcile through the same
    // function.
    reconcile_pool(deps.storage, &deps.querier, &env.contract.address, &config)?;
    let mut state = STATE.load(deps.storage)?;
    let mut batch = UNBOND_BATCHES.load(deps.storage, batch_id)?;

    // After reconciling, `total_pooled_atom + batch.backing` never exceeds the live
    // delegation, so the split below is normally the identity. It stays as a bound:
    // every `MsgUndelegate` is sized from what is actually delegated, so a stale figure
    // can never make one exceed its delegation and brick the batch. It protects the pool
    // and the batch's aggregate — not the per-request split inside the batch, which is
    // why `Redeem` reconciles before it quotes.
    let delegations =
        current_delegations(&deps.querier, &env.contract.address, &config.atom_denom)?;
    let delegated_sum: Uint128 = delegations
        .iter()
        .try_fold(Uint128::zero(), |acc, (_, d)| checked_add(acc, *d))?;
    let combined = checked_add(state.total_pooled_atom, batch.backing)?;
    let effective = delegated_sum.min(combined);
    // The batch's slash-adjusted backing (and what we'll undelegate). `combined` is
    // only zero if both pool and batch are zero, which can't happen here (batch
    // total_atom > 0 implies backing > 0).
    let batch_undelegate = if combined.is_zero() {
        Uint128::zero()
    } else {
        batch.backing.multiply_ratio(effective, combined)
    };
    // The pool keeps the remainder of the live backing; this folds slash
    // recognition into processing so the pool can never be left over-credited.
    state.total_pooled_atom = checked_sub(effective, batch_undelegate)?;

    // A zero undelegation (only when the batch's backing has been slashed to nothing)
    // emits no `MsgUndelegate`; the batch still moves to Unbonding and finalizes at a
    // ~zero realized balance (effect 0), so it can never get stuck unprocessable.
    let allocations = if batch_undelegate.is_zero() {
        Vec::new()
    } else {
        split_undelegation(&delegations, batch_undelegate)?
    };

    // Before emitting any message, check every validator we'll undelegate from still
    // has a free unbonding-entry slot (Cosmos caps these at 7 per
    // (delegator, validator)). Done up front so the whole call reverts cleanly if
    // any validator is at the limit — nothing is half-processed.
    for (validator, _amount) in &allocations {
        let in_flight = UNBONDING_ENTRIES
            .may_load(deps.storage, validator.clone())?
            .unwrap_or(0);
        if in_flight >= MAX_UNBONDING_ENTRIES_PER_VALIDATOR {
            return Err(ContractError::ValidatorUnbondingEntryLimit(
                validator.clone(),
            ));
        }
    }

    let mut response = Response::new();
    for (validator, amount) in &allocations {
        let in_flight = UNBONDING_ENTRIES
            .may_load(deps.storage, validator.clone())?
            .unwrap_or(0);
        UNBONDING_ENTRIES.save(deps.storage, validator.clone(), &(in_flight + 1))?;
        // `0` marks "completion time not known yet"; the reply below overwrites it
        // with the chain's. Written here as well so the entry-slot release in
        // `apply_finalization` is keyed off the messages we actually emitted.
        UNBOND_BATCH_VALIDATORS.save(deps.storage, (batch_id, validator.clone()), &0)?;
        response = response.add_submessage(
            SubMsg::reply_on_success(
                undelegate_msg(validator, coin(amount.u128(), &config.atom_denom)),
                REPLY_UNDELEGATE,
            )
            .with_payload(to_json_binary(&UndelegatePayload {
                batch_id,
                validator: validator.clone(),
            })?),
        );
    }

    batch.status = UnbondBatchStatus::Unbonding;
    // Record the slash-adjusted amount actually undelegated; the finalize
    // balance read confirms it and any further (post-process) slash.
    batch.backing = batch_undelegate;
    // Maturity is not forecast here: each undelegation's reply folds the chain's
    // real completion time into `first_arrival_at` / `claimable_at`, and inserts
    // the `PROCESSED_UNFINALIZED` marker once it is known.
    batch.first_arrival_at = None;
    batch.claimable_at = None;
    batch.forecast_maturity = false;
    if allocations.is_empty() {
        // Nothing was undelegated (backing slashed to nothing), so no reply will
        // arrive to set the times — and nothing is in flight to wait for. Treat it
        // as arrived now; it finalizes at a zero realized balance (effect 0).
        batch.first_arrival_at = Some(now);
        batch.claimable_at = Some(now);
        PROCESSED_UNFINALIZED.save(deps.storage, (now, batch_id), &())?;
    }
    UNBOND_BATCHES.save(deps.storage, batch_id, &batch)?;

    // Open the next batch.
    let new_batch_id = state.next_unbond_batch_id;
    state.current_unbond_batch_id = new_batch_id;
    state.next_unbond_batch_id = new_batch_id.checked_add(1).ok_or(ContractError::Overflow)?;
    STATE.save(deps.storage, &state)?;
    UNBOND_BATCHES.save(
        deps.storage,
        new_batch_id,
        &UnbondBatch {
            id: new_batch_id,
            status: UnbondBatchStatus::Open,
            total_atom: Uint128::zero(),
            backing: Uint128::zero(),
            request_count: 0,
            created_at: now,
            first_arrival_at: None,
            claimable_at: None,
            forecast_maturity: false,
            slashing_effect: None,
            unclaimed_atom: Uint128::zero(),
            claimed_count: 0,
            arrival_observed_height: None,
            total_units: None,
        },
    )?;

    Ok(response.add_attributes([
        attr("action", "process_unbond_batch"),
        attr("caller", info.sender),
        attr("batch_id", batch_id.to_string()),
        attr("total_atom", batch.total_atom),
        attr("undelegated_atom", batch_undelegate),
        attr("validators", allocations.len().to_string()),
        attr("new_batch_id", new_batch_id.to_string()),
    ]))
}

/// Fold one undelegation's chain-reported completion time into its batch.
///
/// Called from `reply` for every `REPLY_UNDELEGATE` submessage
/// `ProcessUnbondBatch` emitted. `first_arrival_at` accumulates the **min** and
/// `claimable_at` the **max** across the batch's entries: the first is when the
/// batch's ATOM may start landing in the bank (so another batch's finalize can no
/// longer attribute the balance to itself), the second is when all of it has
/// landed (so this batch may be finalized and claimed).
///
/// There are two outcomes, and neither aborts processing — see [`UndelegateCompletion`] for
/// why that matters:
///
/// - an explicit, usable completion time is used as-is (the normal path on Gaia v27);
/// - anything else — no response, a response that will not decode, or one whose timestamp is
///   absent, non-positive, or has out-of-range nanos — is unknown. Maturity is forecast from
///   `unbonding_period_seconds` and the batch is flagged `forecast_maturity`, which bars it
///   from the permissionless finalize and routes it to the governed one.
///
/// A response whose completion time is absent or zero is deliberately *not* read as an
/// immediate release with this block as the arrival time: that reading would turn a
/// malformed response into a settlement at a 100% haircut.
///
/// Also records the period the chain actually demonstrated in
/// `State::last_observed_unbonding_seconds`, so a divergence from the configured
/// value is observable rather than silent.
pub(crate) fn record_unbonding_completion(
    deps: DepsMut,
    env: Env,
    reply: Reply,
) -> Result<Response, ContractError> {
    let payload: UndelegatePayload = from_json(&reply.payload)?;
    let result = reply
        .result
        .into_result()
        .map_err(|err| ContractError::Std(StdError::generic_err(err)))?;
    let now = env.block.time.seconds();

    let mut batch = UNBOND_BATCHES
        .may_load(deps.storage, payload.batch_id)?
        .ok_or(ContractError::UnbondBatchNotFound)?;

    // `observed` carries the period the chain demonstrated, and is `Some` only on the
    // branch that actually learned it. Deriving that from the match arm rather than
    // from `source` below matters: `source` is display text, so keying an accounting
    // side effect off it would let a cosmetic rename of the attribute silently
    // disable the drift signal, with nothing failing.
    //
    // `arrival` and `maturity` are the earliest second this entry's ATOM may be in the bank
    // and the earliest second it is certainly due. A chain-reported time gives both from one
    // instant, rounded in opposite directions (see `UndelegateCompletion::At`).
    let (arrival, maturity, source, observed) = match undelegate_completion(&result.msg_responses) {
        UndelegateCompletion::At { arrival, maturity } => (
            arrival,
            maturity,
            "chain",
            Some(maturity.saturating_sub(now)),
        ),
        UndelegateCompletion::Unreported => {
            let config = CONFIG.load(deps.storage)?;
            let state = STATE.load(deps.storage)?;
            batch.forecast_maturity = true;
            // Nothing is known about when this entry completes, so for the arrival bound
            // assume the worst: it may already be in the bank. Treating a forecast arrival of
            // `now + period` as fact would let the governed path omit this batch from a joint
            // settlement while its ATOM (early, because the chain's period was shorter than
            // configured) sat in the shared balance.
            //
            // Maturity uses the longer of the configured period and the one the chain last
            // demonstrated. `settleable_from` re-applies that rule later, against whatever
            // has been observed by then.
            (
                now,
                now.saturating_add(
                    config
                        .unbonding_period_seconds
                        .max(state.last_observed_unbonding_seconds),
                ),
                "forecast",
                None,
            )
        }
    };

    UNBOND_BATCH_VALIDATORS.save(
        deps.storage,
        (payload.batch_id, payload.validator.clone()),
        &maturity,
    )?;
    // Re-key the pending-finalization marker whenever the batch's max moves.
    if let Some(previous) = batch.claimable_at {
        PROCESSED_UNFINALIZED.remove(deps.storage, (previous, payload.batch_id));
    }
    batch.first_arrival_at = Some(
        batch
            .first_arrival_at
            .map_or(arrival, |earliest| earliest.min(arrival)),
    );
    let claimable_at = batch
        .claimable_at
        .map_or(maturity, |latest| latest.max(maturity));
    batch.claimable_at = Some(claimable_at);
    let forecast = batch.forecast_maturity;
    UNBOND_BATCHES.save(deps.storage, payload.batch_id, &batch)?;
    PROCESSED_UNFINALIZED.save(deps.storage, (claimable_at, payload.batch_id), &())?;

    // Expose the period the chain really applied, so operators can alert when it
    // drifts from the (immutable) configured value.
    if let Some(observed) = observed {
        STATE.update(deps.storage, |mut state| -> Result<_, ContractError> {
            state.last_observed_unbonding_seconds = observed;
            Ok(state)
        })?;
    }

    Ok(Response::new().add_attributes([
        attr("action", "record_unbonding_completion"),
        attr("batch_id", payload.batch_id.to_string()),
        attr("validator", payload.validator),
        attr("completion_at", maturity.to_string()),
        attr("maturity_source", source),
        attr("forecast_maturity", forecast.to_string()),
        attr("claimable_at", claimable_at.to_string()),
    ]))
}

/// Split `amount` across `delegations` proportional to each validator's current
/// delegation, clamped so a validator is never asked to undelegate more than it
/// has. Each validator first gets its floored proportional share; the rounding
/// remainder is then distributed across validators with spare capacity
/// (`delegated − share`), so when the total delegation covers `amount` the full
/// `amount` is always dispatched (no silent under-undelegation, which would
/// otherwise show as a phantom `slashing_effect < 1`). If the total delegation is
/// below `amount` (only reachable after an un-reconciled slash, since the caller
/// already clamps to live backing) the whole live delegation is undelegated — the
/// shortfall is then measured exactly by `FinalizeUnbondBatch`'s balance read.
// `pub(crate)` only so the property tests can exercise the conservation invariant
// directly; nothing outside this module calls it.
pub(crate) fn split_undelegation(
    delegations: &[(String, Uint128)],
    amount: Uint128,
) -> Result<Vec<(String, Uint128)>, ContractError> {
    let total: Uint128 = delegations
        .iter()
        .try_fold(Uint128::zero(), |acc, (_, d)| checked_add(acc, *d))?;
    if total.is_zero() {
        return Err(ContractError::InsufficientLiquidity);
    }
    let to_undelegate = amount.min(total);

    // Floored proportional shares, then place the leftover where there's room.
    let mut shares: Vec<Uint128> = delegations
        .iter()
        .map(|(_, delegated)| to_undelegate.multiply_ratio(*delegated, total))
        .collect();
    let allocated = shares
        .iter()
        .try_fold(Uint128::zero(), |acc, s| checked_add(acc, *s))?;
    let mut remainder = checked_sub(to_undelegate, allocated)?;
    for (index, (_, delegated)) in delegations.iter().enumerate() {
        if remainder.is_zero() {
            break;
        }
        let spare = checked_sub(*delegated, shares[index])?;
        let add = spare.min(remainder);
        shares[index] = checked_add(shares[index], add)?;
        remainder = checked_sub(remainder, add)?;
    }

    let out = delegations
        .iter()
        .zip(shares)
        .filter(|(_, share)| !share.is_zero())
        .map(|((validator, _), share)| (validator.clone(), share))
        .collect();
    Ok(out)
}

/// Finalize a matured batch so its requests can be claimed, measuring the realized
/// amount from the contract's **actual ATOM balance** (Drop's approach: read what
/// truly arrived, never forecast).
///
/// `realized = bank - claimable_reserve_atom` is only attributable to this batch
/// while the bank holds nothing else, which needs two things — and both are
/// checked rather than assumed:
///
/// 1. **No rewards.** Staking rewards are routed to the `rewards-vault`, so the
///    contract's own bank never receives them.
/// 2. **No other batch's proceeds.** Every in-flight batch's `first_arrival_at`
///    is the chain's own completion time for its earliest unbonding entry, so
///    "another batch's ATOM may already be here" is decidable: if any *other*
///    processed-unfinalized batch has reached its `first_arrival_at`, this call
///    is refused (`MultipleMaturedBatches`) and the governed
///    `AdminFinalizeUnbondBatch` must be used. Note this catches a *partial*
///    early arrival (one fast validator in an otherwise-unbonding batch), which a
///    comparison of predicted maturities cannot see.
///
/// Permissionless under those conditions. Mandatory before any claim.
pub(crate) fn execute_finalize_unbond_batch(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    batch_id: u64,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    // Pause freezes the value-moving paths: while paused, only the admin-only
    // `AdminFinalizeUnbondBatch` can finalize (incident recovery). That path is
    // deliberately *not* paused-only: it is reached by ordinary keeper
    // lateness, and requiring a pause would mean freezing the protocol over a
    // missed cron.
    ensure_not_paused(&config)?;
    let batch = load_finalizable_batch(deps.storage, &env, batch_id)?;

    // This path is only sound while every in-flight batch's arrival time is a fact.
    // A forecast one (the chain did not report a completion time) cannot be trusted
    // to say whether its ATOM is already here, so neither this batch nor any other
    // in flight may be forecast-based.
    if batch.forecast_maturity {
        return Err(ContractError::ForecastMaturityRequiresGovernance(batch_id));
    }
    // The actual-balance read can only be attributed to one batch. Any *arrival* by
    // another in-flight batch — even a partial one, from a single validator that
    // completed early — means the unreserved balance is no longer this batch's
    // alone, so fail closed to the governed path.
    let now = env.block.time.seconds();
    for item in PROCESSED_UNFINALIZED.range(deps.storage, None, None, Order::Ascending) {
        let ((_, other_id), ()) = item?;
        if other_id == batch_id {
            continue;
        }
        let other = UNBOND_BATCHES
            .may_load(deps.storage, other_id)?
            .ok_or(ContractError::UnbondBatchNotFound)?;
        if other.forecast_maturity {
            return Err(ContractError::ForecastMaturityRequiresGovernance(other_id));
        }
        if other.first_arrival_at.is_some_and(|arrival| arrival <= now) {
            return Err(ContractError::MultipleMaturedBatches);
        }
    }

    // The balance below is only evidence of what came back once the chain has actually
    // delivered it, which does not happen until the end-of-block work of the block that
    // first sees maturity — after this transaction. Observe here, settle at a later height.
    if !arrival_confirmed(&batch, &env) {
        let mut batch = batch;
        let observed = record_arrival_observation(deps.storage, &env, &mut batch)?;
        return Ok(Response::new().add_attributes([
            attr("action", "observe_arrival"),
            attr("caller", info.sender),
            attr("batch_id", batch_id.to_string()),
            attr("observed_at_height", observed.to_string()),
            // Not settled. Call again at any later height to settle.
            attr("settled", "false"),
        ]));
    }

    let reserve = STATE.load(deps.storage)?.claimable_reserve_atom;
    let bank = deps
        .querier
        .query_balance(env.contract.address.as_str(), &config.atom_denom)?
        .amount;
    // bank == reserve + this batch's arrived proceeds. Three things make that true, and all
    // three are load-bearing: rewards are segregated to the vault, no other batch has begun
    // arriving (checked above), and the arrival was observed at an earlier height so the
    // chain has actually delivered (see `UnbondBatch::arrival_observed_height`).
    //
    // Clamp to `backing`, the slash-adjusted amount this batch actually undelegated,
    // which is the most it can possibly receive. That is tighter than the recorded
    // `total_atom` (they differ when a slash landed before processing), so unsolicited
    // `uatom` sent to the contract can at most lift a batch up to what it really
    // undelegated: a donor subsidizing claimants, never a pool loss, never an overpay
    // beyond expected, and never enough to paper over a pre-process slash. This matches
    // Drop's `min(balance, expected)`.
    let realized = unreserved_balance(bank, reserve)?.min(batch.backing);

    // A shortfall is not settled here. The balance read can show one for two reasons: the
    // batch was slashed while unbonding, or its ATOM has not been delivered yet even though
    // maturity has passed — the SDK lets a staking hook put an unbonding entry on hold past
    // its completion time. The bank cannot tell those apart, and settling the second as the
    // first is a permanent write-off of principal that turns up later. So anything beyond
    // rounding goes to the governed path, where someone can look before it becomes final;
    // its floor (see `execute_admin_finalize_unbond_batches`) still forces a credit of
    // everything that did arrive. Rounding is one uatom per validator entry: the staking
    // module can return one less than requested when it converts shares back to tokens.
    let entries = UNBOND_BATCH_VALIDATORS
        .prefix(batch_id)
        .keys(deps.storage, None, None, Order::Ascending)
        .count();
    if checked_add(realized, Uint128::from(entries as u128))? < batch.backing {
        return Err(ContractError::ShortfallRequiresGovernance {
            batch_id,
            realized: realized.to_string(),
            backing: batch.backing.to_string(),
        });
    }
    let effect = apply_finalization(deps.storage, batch_id, batch, realized)?;

    Ok(Response::new().add_attributes([
        attr("action", "finalize_unbond_batch"),
        attr("caller", info.sender),
        attr("batch_id", batch_id.to_string()),
        attr("realized_atom", realized),
        attr("slashing_effect", effect.to_string()),
        attr("settled", "true"),
    ]))
}

/// Settle **every** batch whose ATOM has arrived, in one governed call.
///
/// The permissionless path can only attribute the balance when a single batch has
/// arrived and its maturity is chain-reported. Otherwise the proceeds are commingled
/// and someone has to say which batch bears which part of any shortfall — a question
/// the contract cannot answer, because it sees one bank balance and not its
/// provenance.
///
/// Two simpler per-batch bounds explain why the API has this
/// shape:
///
/// 1. Bound each batch by the whole unreserved balance. That stops the admin crediting
///    money that does not *exist*, but not money that is not *ours*: a sibling's
///    proceeds would be fair game.
/// 2. Bound each batch by the balance minus its siblings' backing. That closes the first
///    hole and creates the opposite trap: when two or more arrived batches were slashed,
///    each is blocked by the others' full backing while the bank holds only their slashed
///    proceeds, so **no** batch can be settled at its true fraction and the operator
///    must permanently under-credit one.
///
/// There is no per-batch bound that is both safe and satisfiable, because the
/// constraint is a global one. So the contract checks the *total* credited against
/// the unreserved balance and leaves the split to the caller, capping each credit at
/// what its own batch undelegated. That is the whole of the arithmetic — no
/// reservation bookkeeping — and it is exact whenever the set is complete, which is
/// why completeness is enforced rather than assumed.
///
/// Admin-only; deliberately **not** paused-only, since it is reached by ordinary
/// keeper lateness and demanding a pause would freeze every user path over a missed
/// cron. It still works while paused, which is what incident recovery needs.
pub(crate) fn execute_admin_finalize_unbond_batches(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    finalizations: Vec<crate::msg::BatchFinalization>,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_admin(&config, &info.sender)?;
    // An empty list would otherwise pass every check below and return success having
    // done nothing, which a monitor watching for a completed settlement would read as
    // one.
    if finalizations.is_empty() {
        return Err(ContractError::NothingToFinalize);
    }
    let now = env.block.time.seconds();
    let state = STATE.load(deps.storage)?;

    // Every batch whose ATOM may already be sitting in the bank — keyed on *arrival*,
    // not maturity, because that is the question being asked.
    let mut arrived: Vec<u64> = Vec::new();
    for item in PROCESSED_UNFINALIZED.range(deps.storage, None, None, Order::Ascending) {
        let ((_, id), ()) = item?;
        let batch = UNBOND_BATCHES
            .may_load(deps.storage, id)?
            .ok_or(ContractError::UnbondBatchNotFound)?;
        if batch
            .first_arrival_at
            .is_some_and(|arrived_at| arrived_at <= now)
        {
            arrived.push(id);
        }
    }

    // A batch that has begun arriving but not finished has an unknown amount in the
    // bank, which would make the total check below meaningless. Wait for it rather
    // than guess: that is a bounded delay, and guessing is unbounded harm.
    for &id in &arrived {
        let batch = UNBOND_BATCHES.load(deps.storage, id)?;
        let ready_at = settleable_from(&batch, &config, &state);
        if now < ready_at {
            return Err(ContractError::PartiallyArrivedBatchPending {
                batch_id: id,
                ready_at,
            });
        }
    }

    // Same arrival rule as the permissionless path. Being admin-only does not help here:
    // the caller's `slashing_effect` figures are worked out from the contract's balance, and
    // that balance is not yet evidence in the block where maturity first passes. Observing
    // every batch in the set and returning is a one-block delay; settling early is permanent.
    let mut unobserved = Vec::new();
    for finalization in &finalizations {
        let batch = load_finalizable_batch(deps.storage, &env, finalization.batch_id)?;
        if !arrival_confirmed(&batch, &env) {
            unobserved.push(batch);
        }
    }
    if !unobserved.is_empty() {
        let ids: Vec<String> = unobserved.iter().map(|b| b.id.to_string()).collect();
        for mut batch in unobserved {
            record_arrival_observation(deps.storage, &env, &mut batch)?;
        }
        return Ok(Response::new().add_attributes([
            attr("action", "observe_arrival"),
            attr("caller", info.sender),
            attr("batch_ids", ids.join(",")),
            attr("observed_at_height", env.block.height.to_string()),
            attr("settled", "false"),
        ]));
    }

    let bank = deps
        .querier
        .query_balance(env.contract.address.as_str(), &config.atom_denom)?
        .amount;
    let available = unreserved_balance(bank, state.claimable_reserve_atom)?;

    // Price every batch first, then check the total, then write. Nothing is applied
    // until the whole set is known good.
    let mut total_requested = Uint128::zero();
    let mut plan = Vec::with_capacity(finalizations.len());
    for finalization in &finalizations {
        // The full domain `[0, 1]` is valid: a governed settlement must be able to
        // record a total loss.
        if finalization.slashing_effect > Decimal::one() {
            return Err(ContractError::InvalidSlashingEffect);
        }
        let batch = load_finalizable_batch(deps.storage, &env, finalization.batch_id)?;
        // Capped at what this batch actually undelegated, so a generous effect on one
        // batch cannot reach past its own obligation.
        // The effect is per batch unit, exactly as `apply_finalization` records it.
        let requested = batch
            .units()
            .mul_floor(finalization.slashing_effect)
            .min(batch.backing);
        // A forecast maturity cannot tell a slash apart from ATOM that
        // has not landed yet, so crediting less than the full backing
        // needs to be deliberate. This looks only at the batch's own
        // numbers: comparing against a sibling-adjusted balance would
        // make the safe default unsatisfiable next to a slashed
        // sibling.
        if batch.forecast_maturity && !finalization.accept_shortfall && requested < batch.backing {
            return Err(ContractError::ForecastBatchShortfallNotAccepted {
                batch_id: finalization.batch_id,
                requested: requested.to_string(),
                backing: batch.backing.to_string(),
            });
        }
        total_requested = checked_add(total_requested, requested)?;
        plan.push((
            finalization.batch_id,
            batch,
            requested,
            finalization.accept_shortfall,
        ));
    }
    // Completeness is what makes the total exact: settling a subset would let the
    // omitted batches' proceeds pad the ones in hand. Checked after pricing so that a
    // caller re-submitting an already-settled batch gets that precise error rather than
    // a set mismatch against an empty expected list.
    let mut provided: Vec<u64> = finalizations.iter().map(|f| f.batch_id).collect();
    provided.sort_unstable();
    let deduped = {
        let mut d = provided.clone();
        d.dedup();
        d
    };
    let mut expected = arrived.clone();
    expected.sort_unstable();
    if deduped.len() != provided.len() || provided != expected {
        let fmt = |ids: &[u64]| {
            ids.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        };
        return Err(ContractError::FinalizationSetMismatch {
            expected: fmt(&expected),
            provided: fmt(&provided),
        });
    }

    if total_requested > available {
        return Err(ContractError::AdminFinalizeExceedsAvailable {
            requested: total_requested.to_string(),
            available: available.to_string(),
        });
    }

    // And a floor. The cap above stops the admin crediting money that is not there; the floor
    // stops it crediting *less* than is there. Without it, settling a fully funded batch at
    // zero would write the haircut permanently and leave the uncredited ATOM in the bank,
    // where it lifts nobody's rate and nothing can sweep it. When every batch in the set has
    // a chain-reported maturity, all of them have fully arrived
    // (`PartiallyArrivedBatchPending` above), so what the set is owed is known: the
    // unreserved balance, up to what the set undelegated — the same `min(balance, backing)`
    // the permissionless path credits. The split between batches is the admin's call; the
    // total is not.
    //
    // The floor tops the plan up rather than refusing it. A refusal would be deniable: a
    // multisig proposal fixes its figures blocks before it executes, and 1 uatom sent to this
    // contract in between would make the passed proposal fail. Topping up treats such a
    // donation exactly as the permissionless path does — it lifts claimants, up to backing.
    // The excess is spread in proportion to each batch's remaining headroom, so a batch the
    // admin zeroed is restored first in proportion to what it is missing.
    //
    // The floor is per batch. Each batch is protected up to its backing — except a forecast
    // batch the admin has written down with `accept_shortfall`, whose ceiling is what the
    // admin credited it: that write-off is the one discretion the override grants, and it
    // applies to that batch alone, never to its siblings in the same call. So the set is
    // topped up to `min(available, Σ caps)`, and the excess is spread in proportion to each
    // batch's headroom under its own cap. A written-down batch has none.
    let caps: Vec<Uint128> = plan
        .iter()
        .map(|(_, batch, requested, accepted)| {
            if batch.forecast_maturity && *accepted {
                *requested
            } else {
                batch.backing
            }
        })
        .collect();
    let mut topped_up = Uint128::zero();
    let protected = caps
        .iter()
        .try_fold(Uint128::zero(), |acc, c| checked_add(acc, *c))?;
    let excess = available.min(protected).saturating_sub(total_requested);
    if !excess.is_zero() {
        // Headroom sums to at least `excess`: `excess <= Σ caps - total_requested`.
        let headroom: Vec<Uint128> = plan
            .iter()
            .zip(&caps)
            .map(|((_, _, requested, _), cap)| cap.saturating_sub(*requested))
            .collect();
        let room = headroom
            .iter()
            .try_fold(Uint128::zero(), |acc, h| checked_add(acc, *h))?;
        let mut given = Uint128::zero();
        for (entry, h) in plan.iter_mut().zip(&headroom) {
            let share = excess.multiply_ratio(*h, room);
            entry.2 = checked_add(entry.2, share)?;
            given = checked_add(given, share)?;
        }
        // Flooring leaves fewer than one uatom per batch; hand it out in order, within caps.
        let mut left = checked_sub(excess, given)?;
        for (entry, cap) in plan.iter_mut().zip(&caps) {
            if left.is_zero() {
                break;
            }
            let spare = cap.saturating_sub(entry.2);
            let extra = spare.min(left);
            entry.2 = checked_add(entry.2, extra)?;
            left = checked_sub(left, extra)?;
        }
        topped_up = checked_sub(excess, left)?;
        total_requested = checked_add(total_requested, topped_up)?;
    }

    let mut attributes = vec![
        attr("action", "admin_finalize_unbond_batches"),
        attr("admin", info.sender),
        attr("batches", plan.len().to_string()),
        attr("credited_atom", total_requested),
        attr("available_atom", available),
        attr("topped_up_atom", topped_up),
    ];
    for (batch_id, batch, realized, accepted) in plan {
        let forecast = batch.forecast_maturity;
        let effect = apply_finalization(deps.storage, batch_id, batch, realized)?;
        attributes.push(attr(format!("batch_{batch_id}_realized"), realized));
        attributes.push(attr(
            format!("batch_{batch_id}_slashing_effect"),
            effect.to_string(),
        ));
        attributes.push(attr(
            format!("batch_{batch_id}_forecast_maturity"),
            forecast.to_string(),
        ));
        attributes.push(attr(
            format!("batch_{batch_id}_accept_shortfall"),
            accepted.to_string(),
        ));
    }
    Ok(Response::new().add_attributes(attributes))
}

/// When a batch may be settled.
///
/// For a chain-reported maturity that is simply `claimable_at`: the staking module
/// said so. For a **forecast** one it is also no earlier than the processing time plus
/// the longest unbonding period known *now* — configured, or the one the chain last
/// demonstrated — because a forecast built from a too-short period comes due before the
/// ATOM can possibly have arrived, and settling then both haircuts claims permanently and
/// releases the batch's `UNBONDING_ENTRIES` slots while the chain still holds the entries.
///
/// A forecast batch's `first_arrival_at` *is* its processing time
/// (`record_unbonding_completion` records an unreported entry as possibly-arrived at
/// once), which is what makes this computable without another field. (Adding the
/// period shortfall on top of `claimable_at` instead would count it twice for a batch
/// that also has a chain-reported entry, whose maturity already reflects the real
/// period.)
fn settleable_from(batch: &UnbondBatch, config: &Config, state: &State) -> u64 {
    let claimable_at = batch.claimable_at.unwrap_or(u64::MAX);
    if !batch.forecast_maturity {
        return claimable_at;
    }
    let period = config
        .unbonding_period_seconds
        .max(state.last_observed_unbonding_seconds);
    let forecast_due = batch
        .first_arrival_at
        .map_or(u64::MAX, |processed| processed.saturating_add(period));
    claimable_at.max(forecast_due)
}

/// How long a batch must accumulate before it may be processed.
///
/// `unbond_batch_seconds` is validated at instantiate against `unbonding_period_seconds`, which
/// is fixed at deployment — so the cadence bound is only as good as that configured period. If
/// the chain's real unbonding period is longer (a deployment misconfiguration, or a chain
/// parameter raised afterwards), batches are processed faster than they retire, all seven
/// per-validator unbonding slots fill, and `ProcessUnbondBatch` fails until an earlier batch
/// completes. Redemptions stall for reasons no operator can see from the configuration.
///
/// The contract cannot query the staking parameter — CosmWasm exposes no such query, and adding
/// the `stargate` feature to reach it would widen the trusted surface this build deliberately
/// keeps narrow. But it does not need to: `last_observed_unbonding_seconds` is the period the
/// chain *demonstrated* on the most recent batch. Deriving the floor from whichever is larger
/// makes the cadence adapt on its own, one batch after the mismatch first appears.
///
/// The explicit seven-entry counter stays as defense in depth: this widens the gap so the limit
/// is not reached, the counter still fails closed if it is.
fn effective_batch_seconds(config: &Config, state: &State) -> u64 {
    // Ceiling division: seven batches must not fit inside one real unbonding period.
    let observed_floor = state
        .last_observed_unbonding_seconds
        .div_ceil(MAX_UNBONDING_ENTRIES_PER_VALIDATOR as u64);
    config.unbond_batch_seconds.max(observed_floor)
}

/// Has this batch's maturity been observed at a **strictly earlier** height?
///
/// This is the guard that makes the balance read meaningful. Transactions run before the
/// staking module's end-of-block work, and that end-of-block work is what delivers a matured
/// undelegation into the delegator's account. So a settlement in the same block that first
/// sees maturity reads a bank the ATOM has not reached yet. One block later, the observing
/// block's end-of-block work has run and the funds are present.
///
/// Drop expresses the same rule as `expected_release_time < ica_balance_local_time` — the
/// balance observation must postdate the release time. Stride gets it structurally, since it
/// only ever reads host state through a light client, which sees committed blocks.
fn arrival_confirmed(batch: &UnbondBatch, env: &Env) -> bool {
    batch
        .arrival_observed_height
        .is_some_and(|observed| env.block.height > observed)
}

/// Record that this batch has been seen matured, if it has not been already. Returns the
/// height the observation is anchored to.
///
/// Deliberately a successful no-op rather than an error: a keeper that simply calls
/// `FinalizeUnbondBatch` on a matured batch records the observation on the first call and
/// settles on the next, with no new message to learn and no choreography. Erroring instead
/// would also be self-defeating — the write would be reverted with the transaction, so the
/// observation could never be recorded at all.
fn record_arrival_observation(
    storage: &mut dyn Storage,
    env: &Env,
    batch: &mut UnbondBatch,
) -> Result<u64, ContractError> {
    let observed = *batch
        .arrival_observed_height
        .get_or_insert(env.block.height);
    UNBOND_BATCHES.save(storage, batch.id, batch)?;
    Ok(observed)
}

/// Load a batch and assert it is processed, matured, and not yet finalized —
/// the common precondition for both finalization paths.
fn load_finalizable_batch(
    storage: &dyn Storage,
    env: &Env,
    batch_id: u64,
) -> Result<UnbondBatch, ContractError> {
    let batch = UNBOND_BATCHES
        .may_load(storage, batch_id)?
        .ok_or(ContractError::UnbondBatchNotFound)?;
    let claimable_at = batch
        .claimable_at
        .ok_or(ContractError::UnbondBatchNotProcessed)?;
    if batch.slashing_effect.is_some() {
        return Err(ContractError::UnbondBatchAlreadyFinalized);
    }
    if env.block.time.seconds() < claimable_at {
        return Err(ContractError::WithdrawalNotMature);
    }
    Ok(batch)
}

/// Finalization writes shared by the permissionless and admin paths: clamp
/// `realized` to the recorded total, record the `slashing_effect`, release each
/// validator's in-flight unbonding-entry slot, then move the batch's obligation
/// out of in-flight `pending_claim_atom` and into the bank-backed
/// `claimable_reserve_atom`. Any shortfall (ATOM that never arrived) is simply
/// dropped from the in-flight counter. Returns the stored effect.
fn apply_finalization(
    storage: &mut dyn Storage,
    batch_id: u64,
    mut batch: UnbondBatch,
    realized: Uint128,
) -> Result<Decimal, ContractError> {
    // Local re-entry guard. Callers already reject a settled batch via
    // `load_finalizable_batch`, but that runs during pricing — before any write and
    // several checks away from this function — so a duplicate reaching here would
    // credit the reserve twice and decrement `pending_claim_atom` twice. Enforce it
    // where the write happens rather than trusting the distance.
    if batch.slashing_effect.is_some() {
        return Err(ContractError::UnbondBatchAlreadyFinalized);
    }
    // Never more than the batch's face obligation; and `backing <= total_atom` always, since
    // backing only ever moves down relative to face.
    let realized = realized.min(batch.total_atom);
    // The effect is per batch unit, which is what `claim_payout` multiplies. In a batch no
    // slash touched while it was open, units are face ATOM and this is the familiar
    // `realized / total_atom`.
    let units = batch.units();
    let effect = if units.is_zero() {
        Decimal::one()
    } else {
        Decimal::from_ratio(realized, units)
    };

    let validators: Vec<String> = UNBOND_BATCH_VALIDATORS
        .prefix(batch_id)
        .keys(storage, None, None, Order::Ascending)
        .collect::<StdResult<_>>()?;
    for validator in validators {
        UNBOND_BATCH_VALIDATORS.remove(storage, (batch_id, validator.clone()));
        // The batch's unbonding period has elapsed, so its on-chain entry for
        // this validator is gone — release the slot.
        let in_flight = UNBONDING_ENTRIES
            .may_load(storage, validator.clone())?
            .unwrap_or(0);
        UNBONDING_ENTRIES.save(storage, validator.clone(), &in_flight.saturating_sub(1))?;
    }

    batch.slashing_effect = Some(effect);
    batch.unclaimed_atom = realized;
    let total_atom = batch.total_atom;
    let claimable_at = batch.claimable_at.unwrap_or_default();
    UNBOND_BATCHES.save(storage, batch_id, &batch)?;
    // No longer pending finalization: its obligation moves into the reserve below.
    PROCESSED_UNFINALIZED.remove(storage, (claimable_at, batch_id));

    STATE.update(storage, |mut state| -> Result<_, ContractError> {
        state.pending_claim_atom = checked_sub(state.pending_claim_atom, total_atom)?;
        state.claimable_reserve_atom = checked_add(state.claimable_reserve_atom, realized)?;
        Ok(state)
    })?;
    Ok(effect)
}

pub(crate) fn execute_claim(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    request_id: u64,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    // Pause freezes claims too, so an emergency pause actually halts every
    // value-moving path (deliberate: claims/finalize are blocked, admin recovers).
    ensure_not_paused(&config)?;
    let mut withdrawal = WITHDRAWALS
        .may_load(deps.storage, request_id)?
        .ok_or(ContractError::WithdrawalNotFound)?;
    if withdrawal.owner != info.sender && withdrawal.receiver != info.sender {
        return Err(ContractError::Unauthorized);
    }
    if withdrawal.claimed {
        return Err(ContractError::WithdrawalClaimed);
    }
    let mut batch = UNBOND_BATCHES
        .may_load(deps.storage, withdrawal.batch_id)?
        .ok_or(ContractError::UnbondBatchNotFound)?;
    // The batch must have been dispatched to the chain and its unbonding period
    // elapsed before any of its requests can be claimed.
    let claimable_at = match batch.claimable_at {
        Some(claimable_at) => claimable_at,
        None => return Err(ContractError::UnbondBatchNotProcessed),
    };
    if env.block.time.seconds() < claimable_at {
        return Err(ContractError::WithdrawalNotMature);
    }
    // Finalization is mandatory before any claim. Otherwise a fast first claimer
    // could drain a slashed batch at full value, stranding later claimers with
    // the shortfall. `FinalizeUnbondBatch` records the realized fraction (1.0 if
    // there was no slash), so claims always pay the batch's true pro-rata share.
    let effect = batch
        .slashing_effect
        .ok_or(ContractError::UnbondBatchNotFinalized)?;
    batch.claimed_count = batch
        .claimed_count
        .checked_add(1)
        .ok_or(ContractError::Overflow)?;
    // The last claim sweeps whatever realized ATOM is left for the batch, so the
    // per-withdrawal floor below can never strand rounding dust permanently in
    // `claimable_reserve_atom` (e.g. three 1-uatom claims at a 1/3 haircut: the
    // first two floor to 0, the last takes the surviving 1 uatom). Earlier claims
    // are floored and clamped so they can never overshoot the remaining balance.
    // Shared with the `Withdrawal` query, so what a user is shown before confirming is
    // exactly what they are paid. `claimed_count` was already incremented above, hence
    // the `- 1` to ask the question as of before this claim.
    let payout = claim_payout(
        &UnbondBatch {
            claimed_count: batch.claimed_count - 1,
            ..batch.clone()
        },
        &withdrawal,
        effect,
    );
    batch.unclaimed_atom = checked_sub(batch.unclaimed_atom, payout)?;
    withdrawal.claimed = true;
    // Record what was actually transferred. The batch-derived inputs to `claim_payout` move as
    // siblings claim, so this is the only place the historical figure exists.
    withdrawal.paid_atom = Some(payout);
    WITHDRAWALS.save(deps.storage, request_id, &withdrawal)?;
    UNBOND_BATCHES.save(deps.storage, withdrawal.batch_id, &batch)?;
    STATE.update(deps.storage, |mut state| -> Result<_, ContractError> {
        // Paid out of the bank-backed reserve the batch's finalization moved its
        // obligation into; never out of the in-flight counter.
        state.claimable_reserve_atom = checked_sub(state.claimable_reserve_atom, payout)?;
        Ok(state)
    })?;

    let mut response = Response::new();
    // Skip a zero-amount bank send: the SDK rejects empty/zero coins, which would
    // make a fully-haircut withdrawal impossible to mark claimed. The withdrawal
    // is still settled (claimed = true) above.
    if !payout.is_zero() {
        response = response.add_message(BankMsg::Send {
            to_address: withdrawal.receiver.to_string(),
            amount: vec![coin(payout.u128(), config.atom_denom)],
        });
    }
    Ok(response.add_attributes([
        attr("action", "claim"),
        attr("request_id", request_id.to_string()),
        attr("amount", payout),
    ]))
}
