//! Entry points: instantiate / migrate / execute (dispatch) / reply / query.
//! Handler bodies live in the `stake`, `unbond`, `rewards`, and `admin` modules;
//! shared accounting helpers in `helpers`.

#[cfg(not(feature = "library"))]
use cosmwasm_std::entry_point;
use cosmwasm_std::{
    attr, to_json_binary, Attribute, Binary, Decimal, Deps, DepsMut, Env, MessageInfo, Order,
    Reply, Response, StdError, StdResult, Uint128,
};
use cw_storage_plus::Bound;

use crate::consts::*;
use crate::error::ContractError;
use crate::helpers::*;
use crate::math;
use crate::msg::*;
use crate::proto::*;
use crate::state::*;
use crate::{admin, rewards, stake, unbond};

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn instantiate(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    msg: InstantiateMsg,
) -> Result<Response, ContractError> {
    // Shape first (cheap, no queries); on-chain bond-status is checked below, once
    // the rest of the config is known good.
    validate_validators(&msg.validators)?;
    let max_validators = msg.max_validators.unwrap_or(DEFAULT_MAX_VALIDATORS);
    // Cap the validator-set size so a `ProcessUnbondBatch`, which undelegates from every
    // validator holding stake (one `MsgUndelegate` plus one reply each), cannot exceed the
    // block gas budget. See `ABSOLUTE_MAX_VALIDATORS` for the measurements.
    //
    // Three distinct conditions, three distinct errors: a set that is too large, a zero
    // or over-limit `max_validators`, and weights that do not total 10000. Reporting them
    // all as a weight error would send an operator to debug the wrong arithmetic.
    if max_validators == 0 || max_validators > ABSOLUTE_MAX_VALIDATORS {
        return Err(ContractError::InvalidMaxValidators {
            max: max_validators,
            absolute: ABSOLUTE_MAX_VALIDATORS,
        });
    }
    if msg.validators.len() > max_validators as usize {
        return Err(ContractError::TooManyValidators {
            count: msg.validators.len(),
            max: max_validators,
        });
    }
    if msg.atom_denom.trim().is_empty() {
        return Err(ContractError::InvalidConfig("atom_denom is empty".into()));
    }
    if msg.receipt_subdenom.trim().is_empty() {
        return Err(ContractError::InvalidConfig(
            "receipt_subdenom is empty".into(),
        ));
    }
    // Display metadata is emitted once, at instantiate, and the denom admin is this
    // contract — so an empty field here is not a cosmetic slip that can be patched
    // later, it is a permanent one that only a migration can reach. Refuse instead.
    if msg.receipt_symbol.trim().is_empty() {
        return Err(ContractError::InvalidConfig(
            "receipt_symbol is empty".into(),
        ));
    }
    if msg.receipt_name.trim().is_empty() {
        return Err(ContractError::InvalidConfig("receipt_name is empty".into()));
    }
    if msg.receipt_description.trim().is_empty() {
        return Err(ContractError::InvalidConfig(
            "receipt_description is empty".into(),
        ));
    }
    // `display` names one of the denom units, so a symbol equal to the base denom
    // would leave the metadata self-contradictory: two units, one name, no way for a
    // wallet to tell which exponent applies.
    if msg.receipt_symbol.trim() == msg.receipt_subdenom.trim() {
        return Err(ContractError::InvalidConfig(
            "receipt_symbol must differ from receipt_subdenom".into(),
        ));
    }
    if msg.unbonding_period_seconds == 0
        || msg.unbonding_period_seconds > MAX_UNBONDING_PERIOD_SECONDS
    {
        return Err(ContractError::InvalidConfig(
            "unbonding_period_seconds out of range".into(),
        ));
    }
    let unbond_batch_seconds = msg
        .unbond_batch_seconds
        .unwrap_or_else(|| (msg.unbonding_period_seconds / 6).max(1));
    validate_batch_window(unbond_batch_seconds, msg.unbonding_period_seconds)?;

    let protocol_fee_bps = msg.protocol_fee_bps.unwrap_or_default();
    if protocol_fee_bps != 0 {
        return Err(ContractError::NonZeroProtocolFee);
    }

    // Every configured validator must be bonded on chain, checked here exactly as
    // `UpdateValidators` checks it. A one-time deploy is no less able to carry a typo,
    // and a set that starts with an inactive validator is almost always a mistake: a
    // mistyped address, or an operator address copied from the wrong network. Deposits
    // would route around it, but its weight would sit idle from the first block.
    ensure_validators_bonded(&deps.querier, &msg.validators)?;

    let min_stake_amount = msg.min_stake_amount.unwrap_or_else(Uint128::one);
    let min_redeem_amount = msg.min_redeem_amount.unwrap_or_else(Uint128::one);
    if min_stake_amount.is_zero() || min_redeem_amount.is_zero() {
        return Err(ContractError::InvalidConfig(
            "minimum stake/redeem amounts must be non-zero".into(),
        ));
    }

    let admin = msg
        .admin
        .map(|admin| deps.api.addr_validate(&admin))
        .transpose()?
        .unwrap_or(info.sender);
    let receipt_denom = format!("factory/{}/{}", env.contract.address, msg.receipt_subdenom);
    let config = Config {
        admin,
        deposits_halted: false,
        // Appointed after deployment with `UpdateConfig`, not at instantiate: the guardian is an
        // operational decision (which multisig, which people) that should not be baked into a
        // deploy transaction, and an instance without one is simply an instance where only the
        // admin can pause.
        guardian: None,
        atom_denom: msg.atom_denom,
        receipt_subdenom: msg.receipt_subdenom,
        receipt_denom: receipt_denom.clone(),
        unbonding_period_seconds: msg.unbonding_period_seconds,
        unbond_batch_seconds,
        validators: msg.validators,
        protocol_fee_bps,
        min_stake_amount,
        min_redeem_amount,
        max_validators,
        paused: false,
        // Set post-instantiate via SetRewardsVault (the vault is deployed with
        // this contract as its owner, so its address isn't known yet). Staking is
        // gated until it is configured.
        rewards_vault: None,
        deposit_cap: msg.deposit_cap,
    };
    // A fresh instance writes every pending batch in the current format.
    PENDING_QUEUE_FORMAT_V023.save(deps.storage, &true)?;
    set_contract_version(deps.storage)?;
    CONFIG.save(deps.storage, &config)?;
    STATE.save(
        deps.storage,
        &State {
            total_pooled_atom: Uint128::zero(),
            total_receipt_supply: Uint128::zero(),
            pending_claim_atom: Uint128::zero(),
            claimable_reserve_atom: Uint128::zero(),
            next_withdrawal_id: 1,
            current_unbond_batch_id: 1,
            next_unbond_batch_id: 2,
            vesting_rewards: Uint128::zero(),
            vesting_started_at: 0,
            last_observed_unbonding_seconds: 0,
        },
    )?;
    // Open the first unbond batch.
    UNBOND_BATCHES.save(
        deps.storage,
        1,
        &UnbondBatch {
            id: 1,
            status: UnbondBatchStatus::Open,
            total_atom: Uint128::zero(),
            backing: Uint128::zero(),
            request_count: 0,
            created_at: env.block.time.seconds(),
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

    // Order is load-bearing: the denom must exist before its metadata can be set, and
    // both messages are plain `add_message`, so they are delivered in sequence after
    // this call commits. If the metadata message fails the whole instantiate reverts,
    // which is the outcome worth having — a half-deployed contract whose token is
    // unreadable forever is strictly worse than a deploy that refuses.
    Ok(Response::new()
        .add_message(create_denom_msg(
            env.contract.address.as_str(),
            &config.receipt_subdenom,
        )?)
        .add_message(set_denom_metadata_msg(
            env.contract.address.as_str(),
            &receipt_denom,
            msg.receipt_symbol.trim(),
            msg.receipt_name.trim(),
            msg.receipt_description.trim(),
        )?)
        .add_attributes([
            attr("action", "instantiate"),
            attr("receipt_denom", receipt_denom),
            attr("receipt_symbol", msg.receipt_symbol.trim()),
        ]))
}

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn migrate(deps: DepsMut, env: Env, _msg: MigrateMsg) -> Result<Response, ContractError> {
    let stored = CONTRACT_INFO.load(deps.storage)?;
    if stored.contract != CONTRACT_NAME {
        return Err(ContractError::CannotMigrate(stored.contract));
    }
    // A version that will not parse must stop the migration, not skip the checks that depend
    // on it. Otherwise an unparseable stored version (a SemVer prerelease, a truncated value,
    // anything from a contract that wrote the same cw2 name) would bypass both the downgrade
    // guard and the storage-compatibility floor. The floor is load-bearing: pre-0.10.0
    // layouts are incompatible, and interpreting them as current storage mis-accounts every
    // holder.
    let from = parse_version(&stored.version).ok_or_else(|| ContractError::UnparseableVersion {
        version: stored.version.clone(),
    })?;
    let to = parse_version(CONTRACT_VERSION).ok_or_else(|| ContractError::UnparseableVersion {
        version: CONTRACT_VERSION.to_owned(),
    })?;
    {
        if to < from {
            return Err(ContractError::CannotDowngrade {
                from: stored.version,
                to: CONTRACT_VERSION.to_owned(),
            });
        }
        // Reject in-place upgrades from a pre-rewrite (LSM-era) storage layout. The
        // plain-delegation rewrite removed positions/records and changed `State` and
        // `UnbondBatch`, so old storage is *semantically* incompatible — interpreting
        // it as plain delegations would mis-account every holder. There is no
        // conversion path; such instances must redeploy fresh. (Same contract name,
        // incompatible layout, so the name check above can't catch it.)
        if from < MIN_COMPATIBLE_VERSION {
            return Err(ContractError::IncompatibleVersion {
                from: stored.version,
                min: format!(
                    "{}.{}.{}",
                    MIN_COMPATIBLE_VERSION.0, MIN_COMPATIBLE_VERSION.1, MIN_COMPATIBLE_VERSION.2
                ),
            });
        }
    }

    // A pool created before `LOCKED_RECEIPT_SUPPLY` existed has no locked supply, and none can
    // be added now: the locked units have to be paid for by a deposit. Upgraded in place with
    // receipts outstanding, it could still be redeemed down to a handful of units — the small
    // denominator both share-inflation routes need. An empty pool is fine: its next deposit
    // locks.
    //
    if from < LOCKED_SUPPLY_SINCE {
        let supply = STATE.load(deps.storage)?.total_receipt_supply;
        if !supply.is_zero() {
            return Err(ContractError::LivePoolWithoutLockedSupply {
                supply: supply.to_string(),
            });
        }
    }

    // Nor may it carry processed, unsettled batches whose timestamps might be in the old format.
    // Before 0.23.0 a batch whose undelegation reply reported no completion time stored its
    // *forecast* maturity as its first possible arrival; 0.23.0 stores the processing time, and
    // both settlement routes rely on that. A legacy value would let governed settlement leave a
    // batch out of the set while its ATOM is already in the bank, and would delay the batch's
    // own settlement by a second period.
    //
    // The version being migrated *from* cannot show which format the queue holds: a pre-0.23
    // pool migrated through 0.23–0.27 (which did not check) can still carry legacy entries. So
    // the format is certified by a marker, set at instantiate, or here once the queue is seen
    // empty. Without it, the queue must be settled on the current code first. Finalized but
    // unclaimed withdrawals are unaffected.
    if !PENDING_QUEUE_FORMAT_V023
        .may_load(deps.storage)?
        .unwrap_or(false)
    {
        let unsettled = PROCESSED_UNFINALIZED
            .keys(deps.storage, None, None, Order::Ascending)
            .count();
        if unsettled > 0 {
            return Err(ContractError::LegacyBatchesUnsettled { count: unsettled });
        }
        PENDING_QUEUE_FORMAT_V023.save(deps.storage, &true)?;
    }

    set_contract_version(deps.storage)?;

    // The live-delegation union bound added in v0.13.0 constrains `UpdateValidators`, which
    // governs only *future* transitions. An instance migrated from v0.10–v0.12 may already hold
    // delegations with more validators than the ceiling, because those versions permitted it,
    // and nothing here can undo that — such delegations drain only through unbond processing,
    // the very operation whose gas bound the ceiling protects.
    //
    // Refusing the migration would be worse than reporting it: it would strand exactly the
    // instance that most needs fixing, and a stranded instance cannot drain either. So report
    // the number and leave the decision with the operator, who drains by processing batches
    // until it is within the ceiling. Emitted unconditionally so a migration can be audited
    // without a second query.
    // A config that will not load is a genuine storage problem, and migrating past it silently
    // is not a service to anyone.
    let config = CONFIG.load(deps.storage)?;

    let mut attrs = vec![
        attr("action", "migrate"),
        attr("from_version", stored.version),
        attr("to_version", CONTRACT_VERSION),
    ];
    attrs.extend(migration_diagnostic(current_delegations(
        &deps.querier,
        &env.contract.address,
        &config.atom_denom,
    )));
    Ok(Response::new().add_attributes(attrs))
}

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn execute(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    msg: ExecuteMsg,
) -> Result<Response, ContractError> {
    // Only `Stake` and `Redeem` take funds, and each validates exactly what it receives.
    // Every other message refuses attached coins outright. Accepting them silently would
    // drop ATOM into the very bank balance settlement measures — crediting nobody and
    // padding some batch's proceeds — and strand any other denom for good.
    if !matches!(msg, ExecuteMsg::Stake { .. } | ExecuteMsg::Redeem { .. })
        && !info.funds.is_empty()
    {
        return Err(ContractError::NonPayable);
    }
    match msg {
        ExecuteMsg::Stake { min_receipt_out } => {
            stake::execute_stake(deps, env, info, min_receipt_out)
        }
        ExecuteMsg::Redeem {
            receiver,
            min_atom_out,
        } => unbond::execute_redeem(deps, env, info, receiver, min_atom_out),
        ExecuteMsg::Compound { start_after, limit } => {
            rewards::execute_compound(deps, env, info, start_after, limit)
        }
        ExecuteMsg::RestakeRewards {} => rewards::execute_restake_rewards(deps, env, info),
        ExecuteMsg::SweepOrphanedRewards {} => {
            rewards::execute_sweep_orphaned_rewards(deps, env, info)
        }
        ExecuteMsg::SweepForeignRewards { denom, vault } => {
            rewards::execute_sweep_foreign_rewards(deps, info, denom, vault)
        }
        ExecuteMsg::Reconcile {} => rewards::execute_reconcile(deps, env, info),
        ExecuteMsg::ProcessUnbondBatch {} => unbond::execute_process_unbond_batch(deps, env, info),
        ExecuteMsg::FinalizeUnbondBatch { batch_id } => {
            unbond::execute_finalize_unbond_batch(deps, env, info, batch_id)
        }
        ExecuteMsg::AdminFinalizeUnbondBatches { finalizations } => {
            unbond::execute_admin_finalize_unbond_batches(deps, env, info, finalizations)
        }
        ExecuteMsg::AdminFinalizeUnbondBatch {
            batch_id,
            slashing_effect,
            accept_shortfall,
        } => unbond::execute_admin_finalize_unbond_batches(
            deps,
            env,
            info,
            vec![BatchFinalization {
                batch_id,
                slashing_effect,
                accept_shortfall,
            }],
        ),
        ExecuteMsg::Claim { request_id } => unbond::execute_claim(deps, env, info, request_id),
        ExecuteMsg::SetRewardsVault {
            vault,
            expected_code_id,
        } => admin::execute_set_rewards_vault(deps, env, info, vault, expected_code_id),
        ExecuteMsg::SetPaused { paused } => admin::execute_set_paused(deps, info, paused),
        ExecuteMsg::SetDepositCap { cap } => admin::execute_set_deposit_cap(deps, info, cap),
        ExecuteMsg::UpdateConfig {
            admin,
            guardian,
            clear_guardian,
            min_stake_amount,
            min_redeem_amount,
            unbond_batch_seconds,
        } => admin::execute_update_config(
            deps,
            info,
            admin::ConfigUpdate {
                admin,
                guardian,
                clear_guardian,
                min_stake_amount,
                min_redeem_amount,
                unbond_batch_seconds,
            },
        ),
        ExecuteMsg::UpdateValidators { validators } => {
            admin::execute_update_validators(deps, env, info, validators)
        }
        ExecuteMsg::AdminRedelegate {
            src_validator,
            dst_validator,
            amount,
        } => admin::execute_admin_redelegate(deps, env, info, src_validator, dst_validator, amount),
        ExecuteMsg::Guardian(msg) => match msg {
            GuardianMsg::Pause {} => admin::execute_guardian_pause(deps, info),
            GuardianMsg::LowerDepositCap { cap } => {
                admin::execute_guardian_lower_cap(deps, info, cap)
            }
            GuardianMsg::RemoveValidators { validators } => {
                admin::execute_guardian_remove_validators(deps, info, validators)
            }
        },
    }
}

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn reply(deps: DepsMut, env: Env, reply: Reply) -> Result<Response, ContractError> {
    // `ProcessUnbondBatch`'s undelegations (`reply_on_success`): record the chain's
    // real unbonding completion time for the batch. Errors here propagate, which
    // reverts the whole process call — a batch whose maturity is unknown must not
    // exist.
    if reply.id == REPLY_UNDELEGATE {
        return unbond::record_unbonding_completion(deps, env, reply);
    }
    // The best-effort reward withdrawals in `Compound` (`reply_on_error`, ids
    // `>= REPLY_COMPOUND_BASE`): swallow the failure so one un-withdrawable
    // validator (e.g. tombstoned) doesn't abort the whole batch. The failing
    // submessage's own effects are already rolled back. Reject any other id rather
    // than silently swallowing it, so a future reply-bearing submessage can't have
    // its failures ignored by accident.
    if reply.id < REPLY_COMPOUND_BASE {
        return Err(ContractError::UnexpectedReply(reply.id));
    }
    Ok(Response::new().add_attributes([
        attr("action", "compound_reward_skipped"),
        attr("reply_id", reply.id.to_string()),
    ]))
}

/// Attributes describing the live-validator count at migration time.
///
/// Split out from `migrate` so both arms are testable. The failure
/// arm matters most: reporting zero when the query failed would give
/// the most reassuring possible answer exactly when the check had not
/// run.
pub(crate) fn migration_diagnostic(
    live: Result<Vec<(String, Uint128)>, ContractError>,
) -> Vec<Attribute> {
    match live {
        Ok(live) => {
            let mut attrs = vec![attr("live_validators", live.len().to_string())];
            if live.len() > ABSOLUTE_MAX_VALIDATORS as usize {
                attrs.push(attr(
                    "warning",
                    format!(
                        "{} validators hold live delegations, above the ceiling of {} that \
                         ProcessUnbondBatch's gas budget assumes. Drain by processing unbond \
                         batches before relying on that bound.",
                        live.len(),
                        ABSOLUTE_MAX_VALIDATORS
                    ),
                ));
            }
            attrs
        }
        // Never fabricate a count. The migration is still allowed to proceed — refusing on a
        // transient query failure would block an upgrade for a reason unrelated to it — but it
        // says so, in terms an operator can act on.
        Err(_) => vec![
            attr("live_validators", "unknown"),
            attr("live_validators_unknown", "true"),
            attr(
                "warning",
                "the live-delegation query failed, so the validator count could not be \
                 established. Verify it out of band before relying on ProcessUnbondBatch's gas \
                 bound.",
            ),
        ],
    }
}

/// Assemble a [`WithdrawalInfo`]: the stored record plus the batch-derived facts that
/// make it interpretable. Kept in one place so every caller — and every front end —
/// sees the same view, and so `payout_atom` comes from the same `claim_payout` the
/// contract pays from rather than a reimplementation that can drift.
fn withdrawal_info(
    storage: &dyn cosmwasm_std::Storage,
    request_id: u64,
    now: u64,
) -> StdResult<WithdrawalInfo> {
    let withdrawal = WITHDRAWALS.load(storage, request_id)?;
    let batch = UNBOND_BATCHES.load(storage, withdrawal.batch_id)?;
    let config = CONFIG.load(storage)?;
    let matured = batch.claimable_at.is_some_and(|at| now >= at);
    // Once claimed, report what was actually paid. Recomputing from the batch is wrong: the
    // inputs move as siblings claim, and an exhausted batch recomputes to zero.
    let payout_atom = if withdrawal.claimed {
        withdrawal.paid_atom
    } else {
        batch
            .slashing_effect
            .map(|effect| claim_payout(&batch, &withdrawal, effect))
            .transpose()
            .map_err(|e| StdError::generic_err(e.to_string()))?
    };
    Ok(WithdrawalInfo {
        claimable_at: batch.claimable_at,
        forecast_maturity: batch.forecast_maturity,
        slashing_effect: batch.slashing_effect,
        payout_atom,
        // Every *lifecycle* precondition in `execute_claim`, the pause included. It
        // cannot cover the authorization precondition: `Claim` requires the sender to
        // be the owner or receiver, and a query has no sender. Callers holding a
        // request id they do not own must check that themselves — hence the field
        // name.
        ready_to_claim: !config.paused
            && !withdrawal.claimed
            && matured
            && batch.slashing_effect.is_some(),
        withdrawal,
    })
}

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn query(deps: Deps, env: Env, msg: QueryMsg) -> StdResult<Binary> {
    match msg {
        QueryMsg::Config {} => to_json_binary(&CONFIG.load(deps.storage)?),
        QueryMsg::State {} => to_json_binary(&STATE.load(deps.storage)?),
        QueryMsg::Withdrawal { request_id } => {
            let now = env.block.time.seconds();
            to_json_binary(&withdrawal_info(deps.storage, request_id, now)?)
        }
        QueryMsg::Withdrawals {
            claimant,
            start_after,
            limit,
        } => {
            let claimant = deps.api.addr_validate(&claimant)?;
            let now = env.block.time.seconds();
            let limit = limit.unwrap_or(DEFAULT_QUERY_LIMIT).min(MAX_QUERY_LIMIT) as usize;
            let withdrawals = WITHDRAWALS_BY_CLAIMANT
                .prefix(&claimant)
                .keys(
                    deps.storage,
                    start_after.map(Bound::exclusive),
                    None,
                    Order::Ascending,
                )
                .take(limit)
                .map(|id| withdrawal_info(deps.storage, id?, now))
                .collect::<StdResult<Vec<_>>>()?;
            to_json_binary(&WithdrawalsResponse { withdrawals })
        }
        QueryMsg::Batch { batch_id } => {
            to_json_binary(&UNBOND_BATCHES.load(deps.storage, batch_id)?)
        }
        QueryMsg::Batches { start_after, limit } => {
            let limit = limit.unwrap_or(DEFAULT_QUERY_LIMIT).min(MAX_QUERY_LIMIT) as usize;
            let start = start_after.map(Bound::exclusive);
            let batches = UNBOND_BATCHES
                .range(deps.storage, start, None, Order::Ascending)
                .take(limit)
                .map(|item| item.map(|(_, batch)| batch))
                .collect::<StdResult<Vec<_>>>()?;
            to_json_binary(&BatchesResponse { batches })
        }
        QueryMsg::PendingFinalization {} => {
            // Bounded by the cadence invariant (at most 7 in flight), so no pagination.
            let mut batches = Vec::new();
            for item in PROCESSED_UNFINALIZED.range(deps.storage, None, None, Order::Ascending) {
                let ((_, batch_id), ()) = item?;
                batches.push(UNBOND_BATCHES.load(deps.storage, batch_id)?);
            }
            to_json_binary(&BatchesResponse { batches })
        }
        QueryMsg::ExchangeRate {} => {
            let state = STATE.load(deps.storage)?;
            // Use the vesting-adjusted basis, so the quoted rate matches the rate
            // mint/redeem actually apply (unvested rewards are excluded until they
            // vest in).
            let basis = effective_pooled_atom(&state, env.block.time.seconds())
                .map_err(|e| StdError::generic_err(e.to_string()))?;
            let atom_per_vatom = Decimal::raw(
                math::ratio(basis.u128(), state.total_receipt_supply.u128())
                    .ok_or_else(|| StdError::generic_err("exchange rate overflows u128"))?,
            );
            to_json_binary(&ExchangeRateResponse { atom_per_vatom })
        }
    }
}
