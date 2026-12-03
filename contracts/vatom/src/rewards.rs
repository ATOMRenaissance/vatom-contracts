//! Reward handling: compounding withdrawals, restaking, and slashing reconciliation.

use cosmwasm_std::{
    attr, to_json_binary, CosmosMsg, DepsMut, Env, MessageInfo, Response, SubMsg, Uint128, WasmMsg,
};
use serde::Serialize;

use crate::consts::*;
use crate::error::ContractError;
use crate::helpers::*;
use crate::proto::*;
use crate::state::*;

/// The `rewards-vault` `ExecuteMsg::Sweep { denom, amount }`, mirrored here so the
/// main contract can call the vault without depending on its crate.
///
/// The encoding must match the vault's byte for byte. Nothing checks that at
/// compile time, so it is pinned from both sides by wire-format tests: one here,
/// asserting the exact JSON this contract emits, and one in the vault, asserting
/// that the same JSON deserializes into its own message types.
#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum VaultExecuteMsg {
    Sweep {
        denom: String,
        amount: Option<Uint128>,
    },
}

/// The exact JSON this contract sends the vault for a sweep. Exposed for the
/// wire-format regression test.
#[cfg(test)]
pub(crate) fn vault_sweep_json(denom: &str, amount: Uint128) -> Result<String, ContractError> {
    Ok(cosmwasm_std::to_json_string(&VaultExecuteMsg::Sweep {
        denom: denom.to_owned(),
        amount: Some(amount),
    })?)
}

/// Build the `WasmMsg` that sweeps exactly `amount` of the vault's `denom` back to
/// this contract. Emitted before the restake delegations so the funds arrive
/// first. An explicit amount (not "whole balance") means a deposit landing in the
/// vault between the balance query and this sweep stays in the vault rather than
/// being forwarded and mis-read later as unbond proceeds.
pub(crate) fn wasm_sweep_msg(
    vault: &str,
    denom: &str,
    amount: Uint128,
) -> Result<CosmosMsg, ContractError> {
    Ok(CosmosMsg::Wasm(WasmMsg::Execute {
        contract_addr: vault.to_owned(),
        msg: to_json_binary(&VaultExecuteMsg::Sweep {
            denom: denom.to_owned(),
            amount: Some(amount),
        })?,
        funds: vec![],
    }))
}

/// Withdraw accrued staking rewards (to the rewards vault) for a page of the
/// validators the contract actually has a delegation with. Paginated by index so
/// the call stays within block gas for a large set.
///
/// The targets come from the **live delegations**, not `config.validators`: when
/// `UpdateValidators` drops a validator, the contract's delegation to it persists
/// (it only winds down as future batches undelegate) and keeps accruing rewards.
/// Iterating the configured set would leave those rewards unwithdrawn — invisible
/// to `RestakeRewards`, which compounds the vault — until the validator happened
/// to be re-added.
///
/// Pagination note: `AllDelegations` ordering is chain-defined, so `start_after`
/// is only stable within a block. That is fine for a permissionless keeper call —
/// a shifted page means a validator is withdrawn twice (a no-op) or missed until
/// the next run, never double-counted, since the vault balance is the authority.
pub(crate) fn execute_compound(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    start_after: Option<u32>,
    limit: Option<u32>,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_not_paused(&config)?;
    let limit = limit
        .unwrap_or(DEFAULT_COMPOUND_LIMIT)
        .min(MAX_COMPOUND_LIMIT) as usize;
    let start = start_after.map_or(0, |index| index as usize + 1);
    let delegations =
        current_delegations(&deps.querier, &env.contract.address, &config.atom_denom)?;

    let mut response = Response::new();
    let mut last_index = start_after;
    let mut count = 0usize;
    let mut skipped = 0usize;
    for (index, (validator, _)) in delegations.iter().enumerate().skip(start).take(limit) {
        last_index = Some(index as u32);
        // Below `MIN_COMPOUND_REWARD` the withdrawal would mostly feed the community pool through
        // the SDK's rounding, so leave it to accrue. If the query is refused, withdraw anyway:
        // that is the behavior before this check, and costs at most the rounding it avoids.
        let accrued = deps
            .querier
            .query_delegation_rewards(env.contract.address.as_str(), validator.as_str())
            .ok()
            .map(|coins| {
                coins
                    .iter()
                    .filter(|c| c.denom == config.atom_denom)
                    .map(|c| c.amount.to_uint_floor())
                    .fold(cosmwasm_std::Uint256::zero(), |a, b| a.saturating_add(b))
            });
        if let Some(accrued) = accrued {
            if accrued < cosmwasm_std::Uint256::from(MIN_COMPOUND_REWARD) {
                skipped += 1;
                continue;
            }
        }
        // reply_on_error so a single un-withdrawable validator (e.g. tombstoned /
        // removed) is isolated and swallowed in `reply` rather than aborting the
        // whole compound call. Successful withdrawals fire no reply.
        response = response.add_submessage(SubMsg::reply_on_error(
            withdraw_reward_msg(validator),
            REPLY_COMPOUND_BASE + index as u64,
        ));
        count += 1;
    }

    let mut attrs = vec![
        attr("action", "compound"),
        attr("caller", info.sender),
        attr("validators", count.to_string()),
        attr("skipped_below_minimum", skipped.to_string()),
    ];
    if let Some(last_index) = last_index {
        attrs.push(attr("last_validator_index", last_index.to_string()));
    }
    Ok(response.add_attributes(attrs))
}

pub(crate) fn execute_restake_rewards(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_not_paused(&config)?;
    ensure_deposits_not_halted(&config)?;
    let now = env.block.time.seconds();
    // Recognize any unobserved slash *before* the fold, like every other path that changes
    // the pool.
    //
    // Folding first would put the fresh lump into a pool still carrying an unrecognized loss.
    // The next reconcile would then scale `vesting_rewards` down by the slash fraction as if
    // the lump had been delegated when the slash hit, which it had not, so the unvested
    // amount would shrink and the rate jump by the difference in a single step. A rate jump
    // at a known moment is exactly what the vesting window exists to prevent.
    let current = current_delegations(&deps.querier, &env.contract.address, &config.atom_denom)?;
    reconcile_pool_against(deps.storage, &current)?;
    // Refuse to fold while a vesting window is still running. Folding mid-window
    // would restart the clock on the still-unvested carryover (the xERC4626
    // "deposit resets the unlock" footgun), which — since this call is
    // permissionless — could be used to grief redeemers by re-locking rewards just
    // before their exit. Once the window has elapsed the carryover is fully vested
    // (zero), so a fresh fold starts cleanly. Rewards simply accumulate in the
    // vault until then; they are not lost.
    let state = STATE.load(deps.storage)?;
    if !unvested_rewards(&state, now)?.is_zero() {
        return Err(ContractError::RewardVestingActive);
    }
    // With no receipts outstanding there is nobody for a fold to vest to, and folding anyway
    // would put unowned ATOM in the pool for the next depositor to mint 1:1 against — capturing
    // the previous cohort's rewards.
    //
    // Their destination is the community pool, never a future holder: either `SweepOrphanedRewards`
    // sends it there, or the next cohort's first stake does so atomically in its own transaction.
    // Recognizing them for whoever staked next would be exactly the capture this refusal exists
    // to prevent.
    if state.total_receipt_supply.is_zero() {
        return Err(ContractError::NoSupplyToRestakeInto);
    }
    let vault = config
        .rewards_vault
        .clone()
        .ok_or(ContractError::RewardsVaultNotSet)?;
    // Rewards are segregated in the vault (the contract's distribution
    // withdraw-address), so the rewards to compound are exactly the vault's
    // balance — never confused with the contract's own bank, which holds only
    // claim reserves and unbonded proceeds. Read it, then `Sweep` it back and
    // delegate it in this same transaction (sweep is ordered before the delegates,
    // so the funds have arrived by the time they're delegated).
    let balance = deps
        .querier
        .query_balance(vault.as_str(), &config.atom_denom)?
        .amount;
    // Everything in the vault accrued for the current cohort: a cohort cannot start until the
    // previous one's principal is settled, and its first stake disposes of whatever the vault
    // then holds (see `execute_stake`), so nothing here belongs to holders who have left.
    let rewards = balance;
    if rewards.is_zero() {
        return Err(ContractError::ZeroAmount);
    }

    let (eligible, validator_query) = eligible_validators(&deps.querier, &config.validators)?;
    let allocations = allocate(&config.validators, &eligible, &current, rewards)?;
    let response =
        Response::new().add_message(wasm_sweep_msg(vault.as_str(), &config.atom_denom, rewards)?);
    let response = delegate_all(&config.atom_denom, allocations, response);

    STATE.update(deps.storage, |mut state| -> Result<_, ContractError> {
        state.total_pooled_atom = checked_add(state.total_pooled_atom, rewards)?;
        // Start a fresh vesting window for the folded lump, recognized into the rate
        // linearly over `REWARD_VESTING_SECONDS` rather than instantly (the rate
        // basis `effective_pooled_atom` excludes the unvested remainder), so the
        // rate doesn't jump — defeating the JIT reward sandwich. The guard above
        // guarantees no prior window is active, so there is no carryover to re-lock.
        state.vesting_rewards = rewards;
        state.vesting_started_at = now;
        Ok(state)
    })?;

    Ok(response.add_attributes([
        attr("action", "restake_rewards"),
        attr("caller", info.sender),
        attr("rewards", rewards),
        attr("validator_query", validator_query),
    ]))
}

/// Re-price the pool and the open batch against the contract's live total
/// delegation. A single native `AllDelegations` query gives the slash-adjusted
/// bonded total, which backs both `total_pooled_atom` (continuing holders) and the
/// open batch's `backing` (redeemed-but-not-yet-undelegated ATOM, still delegated).
/// If the live total is below `total_pooled_atom + backing`, the shortfall (a slash)
/// is split **proportionally** between the two and both are scaled down together —
/// so a pre-process slash is shared with the exiting batch instead of dumped on
/// whoever stays, and the operation stays idempotent (afterwards
/// `pooled + backing == delegated`, so a second call is a no-op). Reconcile only
/// ever *lowers* backing toward this truth — rewards enter the rate exclusively
/// through the vesting path (`RestakeRewards`), so an increase here would be an
/// unvested rate jump and is refused. Permissionless.
pub(crate) fn execute_reconcile(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_not_paused(&config)?;
    // The arithmetic lives in `reconcile_pool`, which `Stake` also calls
    // before pricing a mint, so there is one copy of the proportional slash
    // split.
    let slashed = reconcile_pool(deps.storage, &deps.querier, &env.contract.address, &config)?;
    let state = STATE.load(deps.storage)?;

    Ok(Response::new().add_attributes([
        attr("action", "reconcile"),
        attr("caller", info.sender),
        attr("slashed_atom", slashed),
        attr("pooled_atom", state.total_pooled_atom),
    ]))
}

/// Messages that move `amount` out of the vault and into the community pool.
///
/// Shared with `Stake`, which prepends them when reopening after a total exit rather than
/// demanding the vault already be empty — see `execute_stake`.
pub(crate) fn dispose_to_community_pool(
    vault: &str,
    denom: &str,
    amount: Uint128,
) -> Result<Vec<CosmosMsg>, ContractError> {
    Ok(vec![
        wasm_sweep_msg(vault, denom, amount)?,
        CosmosMsg::Distribution(cosmwasm_std::DistributionMsg::FundCommunityPool {
            amount: vec![cosmwasm_std::coin(amount.u128(), denom)],
        }),
    ])
}

/// Send the vault's balance of one non-ATOM denom to the community pool.
///
/// Consumer-chain rewards (`ibc/…`) reach the vault through every reward withdrawal, and no
/// other path can move them, because each one names the ATOM denom. Fixed destination, so
/// permissionless; not gated on pause, so they can be cleared before a vault rotation.
pub(crate) fn execute_sweep_foreign_rewards(
    deps: DepsMut,
    info: MessageInfo,
    denom: String,
    vault: Option<String>,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    if denom == config.atom_denom {
        return Err(ContractError::NotAForeignDenom(denom));
    }
    let vault = match vault {
        None => config
            .rewards_vault
            .clone()
            .ok_or(ContractError::RewardsVaultNotSet)?,
        Some(addr) => {
            let addr = deps.api.addr_validate(&addr)?;
            if !RETIRED_VAULTS.has(deps.storage, &addr) {
                return Err(ContractError::NotARetiredVault(addr.to_string()));
            }
            addr
        }
    };
    let amount = deps.querier.query_balance(vault.as_str(), &denom)?.amount;
    if amount.is_zero() {
        return Err(ContractError::ZeroAmount);
    }
    Ok(Response::new()
        .add_messages(dispose_to_community_pool(vault.as_str(), &denom, amount)?)
        .add_attributes([
            attr("action", "sweep_foreign_rewards"),
            attr("caller", info.sender),
            attr("vault", vault),
            attr("denom", denom),
            attr("amount", amount),
        ]))
}

/// Send the orphaned vault balance to the community pool.
///
/// Permissionless, because the destination is fixed: nobody can nominate themselves as the
/// recipient, so there is nothing to race for. The alternative destinations considered were the
/// last exiting batch — rejected, because crediting a batch out of the vault would break the
/// invariant that the contract's own bank contains only unbonded proceeds, which is what makes
/// `FinalizeUnbondBatch`'s balance read attributable — and an admin-nominated address, rejected
/// because it hands the admin a withdrawal path this contract otherwise does not have.
///
/// The sweep and the transfer are two messages in one transaction, so the funds pass through
/// the contract's bank without any other transaction observing them there.
pub(crate) fn execute_sweep_orphaned_rewards(
    deps: DepsMut,
    _env: Env,
    info: MessageInfo,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_not_paused(&config)?;
    let vault = config
        .rewards_vault
        .clone()
        .ok_or(ContractError::RewardsVaultNotSet)?;
    // Only while no vATOM is outstanding. With holders present the vault is theirs and
    // `RestakeRewards` is the way it reaches them; this path exists solely for the balance left
    // behind by a cohort that has gone, which nobody may inherit.
    let state = STATE.load(deps.storage)?;
    if !state.total_receipt_supply.is_zero() {
        return Err(ContractError::SupplyOutstanding);
    }
    let amount = deps
        .querier
        .query_balance(vault.as_str(), &config.atom_denom)?
        .amount;
    if amount.is_zero() {
        return Err(ContractError::ZeroAmount);
    }

    Ok(Response::new()
        .add_messages(dispose_to_community_pool(
            vault.as_str(),
            &config.atom_denom,
            amount,
        )?)
        .add_attributes([
            attr("action", "sweep_orphaned_rewards"),
            attr("caller", info.sender),
            attr("amount", amount),
        ]))
}
