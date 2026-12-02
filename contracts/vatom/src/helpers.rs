//! Shared internal helpers: validation, share math, the reward-vesting basis,
//! delegation fan-out, and id/version bookkeeping. Used by every handler.

use cosmwasm_std::{
    coin, Addr, Binary, Decimal, MessageInfo, QuerierWrapper, Response, StdResult, Storage, Uint128,
};
use prost::Message;

use crate::consts::*;
use crate::error::ContractError;
use crate::proto::{delegate_msg, QueryValidatorRequest, QueryValidatorResponse};
use crate::state::*;

/// The contract's current live delegations in `denom`, as `(validator, amount)`
/// with zero-amount entries dropped. Native, slash-adjusted, `O(validators)`.
/// Shared by `ProcessUnbondBatch` (undelegation targets), `Reconcile` (the
/// slash-adjusted backing) and `Compound` (reward-withdrawal targets).
pub(crate) fn current_delegations(
    querier: &QuerierWrapper,
    contract: &Addr,
    denom: &str,
) -> Result<Vec<(String, Uint128)>, ContractError> {
    let mut out = Vec::new();
    for delegation in querier.query_all_delegations(contract.as_str())? {
        if delegation.amount.denom == denom && !delegation.amount.amount.is_zero() {
            out.push((delegation.validator, delegation.amount.amount));
        }
    }
    Ok(out)
}

/// The chain's currently *bonded* validator set (`StakingQuery::AllValidators`).
///
/// Bond status matters beyond mere existence: an unbonded validator earns no
/// rewards, so delegating to one silently stops the pool compounding.
///
/// (It does *not* undelegate faster. On cosmos-sdk v0.53 `Keeper.Undelegate`
/// always creates an unbonding entry at `blockTime + unbondingTime` whatever the
/// validator's status — `IsBonded()` only gates the bonded→not-bonded pool
/// transfer. Verified on Gaia v27. Older SDKs did return immediately, so this is
/// version-specific.)
///
/// If a chain's `AllValidators` were to report every validator rather than only
/// the bonded ones, every check built on this degrades to a plain existence
/// check: weaker, but never wrong.
pub(crate) fn bonded_validator_set(querier: &QuerierWrapper) -> Result<Vec<String>, ContractError> {
    Ok(querier
        .query_all_validators()?
        .into_iter()
        .map(|validator| validator.address)
        .collect())
}

/// Reject a configured set containing a validator that is not currently bonded.
///
/// Deposits route around a validator that later leaves the active set, but a set
/// that starts out with one is almost always a mistake: a mistyped address, or
/// the wrong network's operator. Applied at both `instantiate` and
/// `UpdateValidators`, because a one-time deploy is exactly as capable of
/// carrying a fat-fingered address as an update.
pub(crate) fn ensure_validators_bonded(
    querier: &QuerierWrapper,
    validators: &[ValidatorConfig],
) -> Result<(), ContractError> {
    let bonded = bonded_validator_set(querier)?;
    for validator in validators {
        if !bonded.iter().any(|address| address == &validator.address) {
            return Err(ContractError::ValidatorNotBonded(validator.address.clone()));
        }
    }
    Ok(())
}

pub(crate) fn validate_validators(validators: &[ValidatorConfig]) -> Result<(), ContractError> {
    if validators.is_empty() {
        return Err(ContractError::EmptyValidatorSet);
    }
    for (index, validator) in validators.iter().enumerate() {
        if validator.address.trim().is_empty() {
            return Err(ContractError::InvalidConfig(
                "validator address is empty".into(),
            ));
        }
        // A repeated address splits one validator's weight across two entries. Nothing
        // breaks — `allocate` emits two delegations to it — but the set no longer says
        // what it appears to: a reader counting entries sees more diversification than
        // exists, and a guardian removal or redelegation reasons about one row of two.
        // Sets are at most `ABSOLUTE_MAX_VALIDATORS` long, so the quadratic scan is fine.
        if validators[..index]
            .iter()
            .any(|earlier| earlier.address == validator.address)
        {
            return Err(ContractError::InvalidConfig(format!(
                "validator {} appears more than once",
                validator.address
            )));
        }
    }
    let total = validators.iter().try_fold(0u64, |acc, validator| {
        acc.checked_add(validator.weight_bps)
            .ok_or(ContractError::Overflow)
    })?;
    if total != BPS_DENOMINATOR {
        return Err(ContractError::InvalidWeights);
    }
    // Each always-included validator takes one of a deposit's delegation slots, and at least
    // one must remain for filling shortfalls, or the rest of the set would never converge.
    let always = validators.iter().filter(|v| v.always_include).count();
    if always >= MAX_DELEGATIONS_PER_DEPOSIT {
        return Err(ContractError::InvalidConfig(format!(
            "{always} validators are always_include; at most {} may be",
            MAX_DELEGATIONS_PER_DEPOSIT - 1
        )));
    }
    Ok(())
}

/// Re-spread weights across a reduced validator set, in proportion to what each held.
///
/// Weights must total `BPS_DENOMINATOR` exactly, so removing a validator cannot simply drop its
/// entry — the survivors have to absorb its share. Proportional is the only choice that adds no
/// judgment: it preserves the relative allocation the admin chose rather than inventing a new
/// one. The remainder from integer division goes to the last survivor, the same way `allocate`
/// disposes of rounding dust, so the total is exact rather than approximately right.
///
/// **Absorbing a share concentrates the set.** Preserving ratios is not the same as preserving
/// exposure: dropping all but one
/// survivor gives it the whole allocation. That is why a guardian's removal halts new delegation
/// until an admin declares a set — see `execute_guardian_remove_validators`.
pub(crate) fn renormalise_weights(
    mut survivors: Vec<ValidatorConfig>,
) -> Result<Vec<ValidatorConfig>, ContractError> {
    if survivors.is_empty() {
        return Err(ContractError::EmptyValidatorSet);
    }
    let total: u64 = survivors.iter().try_fold(0u64, |acc, v| {
        acc.checked_add(v.weight_bps).ok_or(ContractError::Overflow)
    })?;
    // Every surviving weight being zero is not expressible through any message that reaches
    // here — `validate_validators` rejects a set that does not total the denominator — but the
    // division below would panic on it, and a panic in a guardian's emergency path is the worst
    // possible place to discover an unreachable case was reachable.
    if total == 0 {
        return Err(ContractError::InvalidWeights);
    }
    let last = survivors.len() - 1;
    let mut assigned = 0u64;
    for (index, validator) in survivors.iter_mut().enumerate() {
        validator.weight_bps = if index == last {
            BPS_DENOMINATOR
                .checked_sub(assigned)
                .ok_or(ContractError::Overflow)?
        } else {
            let share = (validator.weight_bps as u128 * BPS_DENOMINATOR as u128) / total as u128;
            let share = u64::try_from(share).map_err(|_| ContractError::Overflow)?;
            assigned = assigned.checked_add(share).ok_or(ContractError::Overflow)?;
            share
        };
    }
    Ok(survivors)
}

/// The unbond batch window must be in `(0, unbonding_period]` and large enough that
/// no more than `MAX_UNBONDING_ENTRIES_PER_VALIDATOR` batches can span one unbonding
/// period — keeping the contract under the Cosmos per-validator unbonding-entry
/// limit. Ceiling division so an indivisible period can't sneak in an extra batch.
pub(crate) fn validate_batch_window(
    unbond_batch_seconds: u64,
    unbonding_period_seconds: u64,
) -> Result<(), ContractError> {
    let min = unbonding_period_seconds
        .div_ceil(MAX_UNBONDING_ENTRIES_PER_VALIDATOR as u64)
        .max(1);
    if unbond_batch_seconds < min || unbond_batch_seconds > unbonding_period_seconds {
        return Err(ContractError::InvalidConfig(
            "unbond_batch_seconds out of range".into(),
        ));
    }
    Ok(())
}

pub(crate) fn ensure_admin(config: &Config, sender: &Addr) -> Result<(), ContractError> {
    if config.admin != sender {
        return Err(ContractError::Unauthorized);
    }
    Ok(())
}

/// Refuse the two paths that create delegations while a guardian's reduction is unreviewed.
///
/// Deliberately not folded into `ensure_not_paused`: this stops new stake without stopping
/// exits, and conflating them would mean a removed validator froze everyone's claims.
pub(crate) fn ensure_deposits_not_halted(config: &Config) -> Result<(), ContractError> {
    if config.deposits_halted {
        return Err(ContractError::DepositsHalted);
    }
    Ok(())
}

pub(crate) fn ensure_not_paused(config: &Config) -> Result<(), ContractError> {
    if config.paused {
        return Err(ContractError::Paused);
    }
    Ok(())
}

pub(crate) fn one_coin(info: &MessageInfo, denom: &str) -> Result<Uint128, ContractError> {
    if info.funds.len() != 1 || info.funds[0].denom != denom {
        return Err(ContractError::InvalidFunds(denom.to_owned()));
    }
    Ok(info.funds[0].amount)
}

/// Reward lump not yet recognized into the exchange rate: the still-locked fraction
/// of `vesting_rewards`, decreasing linearly to zero over `REWARD_VESTING_SECONDS`.
/// (xERC4626 "locked profit" — see `State`.)
pub(crate) fn unvested_rewards(state: &State, now: u64) -> Uint128 {
    if state.vesting_rewards.is_zero() {
        return Uint128::zero();
    }
    let end = state
        .vesting_started_at
        .saturating_add(REWARD_VESTING_SECONDS);
    if now >= end {
        return Uint128::zero();
    }
    let remaining = (end - now).min(REWARD_VESTING_SECONDS);
    state
        .vesting_rewards
        .multiply_ratio(remaining, REWARD_VESTING_SECONDS)
}

/// Pooled ATOM recognized by the exchange rate now: real backing minus the reward
/// lump still vesting in. The rate (`mint_amount` / `atom_for_receipt` / the
/// `ExchangeRate` query) is driven by this, not the raw `total_pooled_atom`, so a
/// reward fold raises it gradually instead of in a single step.
pub(crate) fn effective_pooled_atom(state: &State, now: u64) -> Uint128 {
    state
        .total_pooled_atom
        .saturating_sub(unvested_rewards(state, now))
}

/// Re-price `total_pooled_atom` (and the open batch's backing) against the contract's live
/// delegation, exactly as the permissionless `Reconcile` does, and persist the result.
///
/// Called before pricing a mint. `Reconcile` being permissionless is not enough on its own: it
/// is *optional*, so after a slash there is a public window in which the stored pool is too
/// high and a deposit mints too few shares. With pool and supply both 1000 and live delegation
/// slashed to 900, a 100 ATOM deposit mints 100 vATOM at the stale rate of 1.0; once someone
/// reconciles, that is 100/1100 of a 900+100 pool — about 90.9 ATOM. The correct post-slash
/// rate of 0.9 would have minted about 111.1. The difference is taken from the depositor and
/// handed to existing holders, and nothing afterwards can make them whole.
///
/// `Redeem` calls this for the same reason. `ProcessUnbondBatch` also folds the
/// correction in before undelegating, but that fixes only the batch's *aggregate*
/// `backing`, not its parts: each request's `atom_amount` is already written, and one
/// uniform `slashing_effect` is applied across all of them at claim time, so a
/// request priced before the correction keeps its inflated figure at its batch-mates'
/// expense. Correcting an aggregate does not correct a split that was already
/// recorded.
pub(crate) fn reconcile_pool(
    storage: &mut dyn Storage,
    querier: &QuerierWrapper,
    contract: &Addr,
    config: &Config,
) -> Result<Uint128, ContractError> {
    let delegations = current_delegations(querier, contract, &config.atom_denom)?;
    reconcile_pool_against(storage, &delegations)
}

/// `reconcile_pool` against delegations the caller has already read — `Stake` and
/// `RestakeRewards` need the same list to allocate, and reading it twice cost a second
/// `AllDelegations` query per deposit. Reconciling changes the books, never the delegations,
/// so the list is still current afterwards.
pub(crate) fn reconcile_pool_against(
    storage: &mut dyn Storage,
    delegations: &[(String, Uint128)],
) -> Result<Uint128, ContractError> {
    let mut state = STATE.load(storage)?;
    let mut batch = UNBOND_BATCHES.may_load(storage, state.current_unbond_batch_id)?;
    let backing = batch.as_ref().map(|b| b.backing).unwrap_or_default();

    let delegated = delegations
        .iter()
        .try_fold(Uint128::zero(), |acc, (_, amount)| {
            checked_add(acc, *amount)
        })?;
    let combined = checked_add(state.total_pooled_atom, backing)?;
    // Only ever downward: rewards enter the rate through the vesting path alone, so an
    // increase here would be an unvested rate jump.
    if delegated >= combined || combined.is_zero() {
        return Ok(Uint128::zero());
    }
    let slashed = checked_sub(combined, delegated)?;

    let old_pooled = state.total_pooled_atom;
    let new_backing = backing.multiply_ratio(delegated, combined);
    state.total_pooled_atom = checked_sub(delegated, new_backing)?;
    if let Some(batch) = batch.as_mut() {
        batch.backing = new_backing;
        UNBOND_BATCHES.save(storage, batch.id, batch)?;
    }
    // The still-vesting lump is real delegated backing inside the pool, so it is slashed too.
    if !state.vesting_rewards.is_zero() && !old_pooled.is_zero() {
        state.vesting_rewards = state
            .vesting_rewards
            .multiply_ratio(state.total_pooled_atom, old_pooled);
    }
    STATE.save(storage, &state)?;
    Ok(slashed)
}

pub(crate) fn mint_amount(
    storage: &dyn Storage,
    atom_amount: Uint128,
    now: u64,
) -> Result<Uint128, ContractError> {
    let state = STATE.load(storage)?;
    if state.total_receipt_supply.is_zero() {
        // A genuine first deposit mints 1:1 — but only if the pool really is empty. With no
        // supply outstanding, any pooled ATOM belongs to nobody, and minting 1:1 against it
        // would hand the whole balance to whoever deposits next.
        //
        // The path that could break this is `RestakeRewards`: it is permissionless, and after
        // the last holder exited, rewards still accruing in the vault could otherwise be folded
        // into the pool while the supply was zero, letting the next depositor redeem their own
        // deposit plus the previous cohort's rewards. It refuses to fold at zero supply (see
        // `execute_restake_rewards`), which keeps the invariant `supply == 0 ⟹ pool == 0`.
        // This asserts that invariant rather than being a reachable branch. If it ever fires,
        // something upstream has broken, and handing the pool to the next depositor is the
        // wrong recovery: refusing leaves the balance in place for an admin to examine.
        if !state.total_pooled_atom.is_zero() {
            return Err(ContractError::UnownedPool {
                pooled: state.total_pooled_atom.to_string(),
            });
        }
        return Ok(atom_amount);
    }
    let basis = effective_pooled_atom(&state, now);
    // With supply outstanding, a zero recognized basis is an inconsistent state
    // (only reachable via a catastrophic slash). Refuse rather than silently minting
    // 1:1 against real-but-unrecognized backing (an inflation mispricing).
    if basis.is_zero() {
        return Err(ContractError::ZeroBacking);
    }
    atom_amount
        .checked_multiply_ratio(state.total_receipt_supply, basis)
        .map_err(|_| ContractError::Overflow)
}

pub(crate) fn atom_for_receipt(
    storage: &dyn Storage,
    receipt: Uint128,
    now: u64,
) -> Result<Uint128, ContractError> {
    let state = STATE.load(storage)?;
    if state.total_receipt_supply.is_zero() {
        return Err(ContractError::InsufficientLiquidity);
    }
    // Every exit is priced against the vesting-adjusted basis, including
    // one that redeems everything in circulation. Paying a "full exit" the
    // whole pool, unvested lump included, would make the payout depend on
    // who else held receipts at execution: a deposit landing just before it
    // would turn it into a partial exit, and the depositor's own redemption
    // would then collect the lump. With `LOCKED_RECEIPT_SUPPLY` the
    // recorded supply never reaches zero anyway; an exit during vesting
    // forfeits the unvested part to whoever holds on, like every other
    // exit.
    let basis = effective_pooled_atom(&state, now);
    receipt
        .checked_multiply_ratio(basis, state.total_receipt_supply)
        .map_err(|_| ContractError::Overflow)
}

/// Which configured validators can take new stake right now: bonded and not jailed.
///
/// A validator that leaves the active set — jailed for downtime, or simply out-voted — must not
/// stop deposits. `Stake` and `RestakeRewards` route around it instead, and it receives stake
/// again as soon as it is back, with no admin involved.
///
/// Asked per validator through the Hub's gRPC `Validator` query (Gaia v28+), which reports the
/// bond status and the jailed flag. If that query is refused — an older chain, or a future one
/// that drops it from the accept list — eligibility falls back to membership of the bonded set
/// (`AllValidators`), which a jailed validator also leaves. Either way a validator that cannot be
/// confirmed bonded is skipped, never delegated to.
///
/// Returns each configured validator's eligibility and which source answered (`"grpc"`, or
/// `"bonded_set"` if any needed the fallback). Deposits report the source as `validator_query`,
/// so a chain that stops answering the gRPC query, at a higher gas cost, does not go unnoticed.
pub(crate) fn eligible_validators(
    querier: &QuerierWrapper,
    validators: &[ValidatorConfig],
) -> Result<(Vec<bool>, &'static str), ContractError> {
    let mut bonded_set: Option<Vec<String>> = None;
    let mut out = Vec::with_capacity(validators.len());
    for validator in validators {
        let request = QueryValidatorRequest {
            validator_addr: validator.address.clone(),
        };
        let answer = querier
            .query_grpc(
                GRPC_QUERY_VALIDATOR.to_owned(),
                Binary::new(request.encode_to_vec()),
            )
            .ok()
            .and_then(|bytes| QueryValidatorResponse::decode(bytes.as_slice()).ok())
            .and_then(|response| response.validator);
        let eligible = match answer {
            Some(v) if v.operator_address == validator.address => {
                v.status == BOND_STATUS_BONDED && !v.jailed
            }
            _ => {
                if bonded_set.is_none() {
                    bonded_set = Some(bonded_validator_set(querier)?);
                }
                bonded_set
                    .as_ref()
                    .is_some_and(|set| set.iter().any(|a| a == &validator.address))
            }
        };
        out.push(eligible);
    }
    let source = if bonded_set.is_some() {
        "bonded_set"
    } else {
        "grpc"
    };
    Ok((out, source))
}

/// Split `amount` towards the configured weights, among the eligible validators only.
///
/// Each eligible validator's target is its weight's share of what the eligible set will hold
/// after this deposit; the deposit goes to the (at most `MAX_DELEGATIONS_PER_DEPOSIT`)
/// validators furthest below their targets, in proportion to how far below they are. So:
///
/// - **Weights are reached across deposits, not within each one.** A set of 32 at equal weight
///   ends up equal, while each deposit costs at most five delegations.
/// - **A validator that drops out and returns is caught up** by the deposits that follow, with
///   nothing redelegated — it is simply the most underweight for a while.
/// - **Ineligible validators are skipped entirely**, and their stake is left out of the target
///   arithmetic, so the eligible ones are weighted among themselves.
/// - **An `always_include` validator** takes its exact weight share of every deposit first, and
///   occupies one of the five slots; the remainder is filled by shortfall as above.
///
/// Dispatches exactly `amount`, the rounding remainder going to the validator furthest below
/// target. Ties go to configuration order.
pub(crate) fn allocate(
    validators: &[ValidatorConfig],
    eligible: &[bool],
    current: &[(String, Uint128)],
    amount: Uint128,
) -> Result<Vec<(String, Uint128)>, ContractError> {
    let picked: Vec<(usize, &ValidatorConfig)> = validators
        .iter()
        .enumerate()
        .filter(|(i, v)| eligible.get(*i).copied().unwrap_or(false) && v.weight_bps > 0)
        .collect();
    if picked.is_empty() {
        return Err(ContractError::NoEligibleValidator);
    }
    let held = |address: &str| -> Uint128 {
        current
            .iter()
            .filter(|(a, _)| a == address)
            .fold(Uint128::zero(), |acc, (_, d)| acc.saturating_add(*d))
    };
    let total_weight: u64 = picked.iter().map(|(_, v)| v.weight_bps).sum();
    let mut after = amount;
    for (_, v) in &picked {
        after = checked_add(after, held(&v.address))?;
    }

    // Always-included validators take their weight share of this deposit off the top.
    let mut fixed: Vec<(usize, Uint128)> = Vec::new();
    for (i, v) in picked.iter().filter(|(_, v)| v.always_include) {
        fixed.push((*i, amount.multiply_ratio(v.weight_bps, total_weight)));
    }
    let fixed_total = fixed
        .iter()
        .try_fold(Uint128::zero(), |acc, (_, a)| checked_add(acc, *a))?;
    let slots = MAX_DELEGATIONS_PER_DEPOSIT - fixed.len();
    let others: Vec<&(usize, &ValidatorConfig)> =
        picked.iter().filter(|(_, v)| !v.always_include).collect();
    if others.is_empty() {
        // Only always-included validators can take stake: split it among them by weight,
        // the rounding remainder to the first.
        let rest = checked_sub(amount, fixed_total)?;
        fixed[0].1 = checked_add(fixed[0].1, rest)?;
        return Ok(fixed
            .into_iter()
            .map(|(i, a)| (validators[i].address.clone(), a))
            .collect());
    }
    let amount = checked_sub(amount, fixed_total)?;

    // (config index, deficit), largest first; a stable sort keeps configuration order on ties.
    let mut deficits: Vec<(usize, Uint128)> = others
        .iter()
        .map(|(i, v)| {
            let target = after.multiply_ratio(v.weight_bps, total_weight);
            (*i, target.saturating_sub(held(&v.address)))
        })
        .collect();
    deficits.sort_by_key(|d| std::cmp::Reverse(d.1));
    let mut chosen: Vec<(usize, Uint128)> = deficits
        .into_iter()
        .filter(|(_, d)| !d.is_zero())
        .take(slots)
        .collect();
    if chosen.is_empty() {
        // Every eligible validator sits exactly on target (only rounding can leave nothing
        // underweight): weight the deposit as configured among the first few.
        chosen = others
            .iter()
            .take(slots)
            .map(|(i, v)| (*i, Uint128::from(v.weight_bps)))
            .collect();
    }

    let gap: Uint128 = chosen
        .iter()
        .try_fold(Uint128::zero(), |acc, (_, d)| checked_add(acc, *d))?;
    let mut shares: Vec<Uint128> = if gap >= amount {
        // Fill the gaps proportionally: nobody is pushed past their target by more than rounding.
        chosen
            .iter()
            .map(|(_, d)| amount.multiply_ratio(*d, gap))
            .collect()
    } else {
        // More validators are underweight than one deposit reaches: close these gaps, and spread
        // the rest over the same validators by weight. Later deposits balance the others.
        let rest = checked_sub(amount, gap)?;
        let chosen_weight: u64 = chosen.iter().map(|(i, _)| validators[*i].weight_bps).sum();
        chosen
            .iter()
            .map(|(i, d)| {
                checked_add(
                    *d,
                    rest.multiply_ratio(validators[*i].weight_bps, chosen_weight),
                )
            })
            .collect::<Result<_, ContractError>>()?
    };
    let dispatched = shares
        .iter()
        .try_fold(Uint128::zero(), |acc, s| checked_add(acc, *s))?;
    // Floor rounding leaves at most one unit per chosen validator; the largest gap takes it.
    shares[0] = checked_add(shares[0], checked_sub(amount, dispatched)?)?;

    let mut out: Vec<(String, Uint128)> = fixed
        .into_iter()
        .filter(|(_, a)| !a.is_zero())
        .map(|(i, a)| (validators[i].address.clone(), a))
        .collect();
    out.extend(
        chosen
            .iter()
            .zip(shares)
            .filter(|(_, share)| !share.is_zero())
            .map(|((i, _), share)| (validators[*i].address.clone(), share)),
    );
    Ok(out)
}

/// Append one native `MsgDelegate` per non-zero allocation to `response`. Shared by
/// `Stake` and `RestakeRewards`.
pub(crate) fn delegate_all(
    denom: &str,
    allocations: Vec<(String, Uint128)>,
    mut response: Response,
) -> Response {
    for (validator, amount) in allocations {
        if amount.is_zero() {
            continue;
        }
        response = response.add_message(delegate_msg(&validator, coin(amount.u128(), denom)));
    }
    response
}

/// The contract's ATOM that is not already spoken for by finalized-but-unclaimed payouts.
///
/// Both settlement routes need this, and both must treat
/// `bank < reserve` the same way: `claimable_reserve_atom`
/// is only ever incremented from this bank and decremented
/// when it is paid out, so a deficit means the contract is
/// insolvent against its own recorded reserve. Normalizing
/// that to zero would let settlement continue and write
/// irreversible results while the inconsistency stays
/// hidden. Kept in one place so the two routes cannot drift
/// apart.
pub(crate) fn unreserved_balance(
    bank: Uint128,
    reserve: Uint128,
) -> Result<Uint128, ContractError> {
    bank.checked_sub(reserve)
        .map_err(|_| ContractError::ClaimReserveInsolvent {
            bank: bank.to_string(),
            reserve: reserve.to_string(),
        })
}

/// What `Claim` pays for `withdrawal` out of `batch`, assuming the batch is finalized.
///
/// Shared by `execute_claim` and the `Withdrawal`/`Withdrawals` queries **on purpose**:
/// a front end that computed this itself would drift from what the contract actually
/// pays, and the number a user is shown before confirming a claim has to be the number
/// they get. The last claimant sweeps the rounding dust, so this depends on how many
/// claims the batch has already settled.
pub(crate) fn claim_payout(
    batch: &UnbondBatch,
    withdrawal: &Withdrawal,
    effect: Decimal,
) -> Uint128 {
    if batch.claimed_count.saturating_add(1) >= batch.request_count {
        batch.unclaimed_atom
    } else {
        withdrawal
            .units()
            .mul_floor(effect)
            .min(batch.unclaimed_atom)
    }
}

pub(crate) fn next_withdrawal(
    storage: &mut dyn Storage,
    owner: Addr,
    receiver: Addr,
    atom_amount: Uint128,
    units: Uint128,
    batch_id: u64,
    now: u64,
) -> Result<Withdrawal, ContractError> {
    let mut state = STATE.load(storage)?;
    let id = state.next_withdrawal_id;
    state.next_withdrawal_id = id.checked_add(1).ok_or(ContractError::Overflow)?;
    STATE.save(storage, &state)?;
    Ok(Withdrawal {
        id,
        owner,
        receiver,
        atom_amount,
        batch_id,
        requested_at: now,
        claimed: false,
        paid_atom: None,
        units: Some(units),
    })
}

pub(crate) fn checked_add(left: Uint128, right: Uint128) -> Result<Uint128, ContractError> {
    left.checked_add(right).map_err(|_| ContractError::Overflow)
}

pub(crate) fn checked_sub(left: Uint128, right: Uint128) -> Result<Uint128, ContractError> {
    left.checked_sub(right).map_err(|_| ContractError::Overflow)
}

pub(crate) fn set_contract_version(storage: &mut dyn Storage) -> StdResult<()> {
    CONTRACT_INFO.save(
        storage,
        &ContractVersion {
            contract: CONTRACT_NAME.to_owned(),
            version: CONTRACT_VERSION.to_owned(),
        },
    )
}

/// Parse exactly three numeric dot-separated components, or fail.
///
/// Strict on purpose. A lenient parser that defaulted missing components to zero would read
/// `0.4` as `0.4.0` and `1.2.3.4` as `1.2.3`, and one that returned "unknown" for anything it
/// could not parse would let a SemVer prerelease like `0.3.0-beta.1` past the migration
/// floor.
///
/// Every version this contract has ever written is three plain numbers (it comes from
/// `CARGO_PKG_VERSION`), so rejecting everything else costs nothing and removes the ambiguity.
/// A prerelease is deliberately *not* accepted rather than silently coerced: if this crate ever
/// carries one, migration should fail loudly and the decision be made explicitly.
pub(crate) fn parse_version(version: &str) -> Option<(u64, u64, u64)> {
    let mut parts = version.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = parts.next()?.parse().ok()?;
    let patch = parts.next()?.parse().ok()?;
    // Trailing components mean this is not the shape we think it is.
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch))
}
