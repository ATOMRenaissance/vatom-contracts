//! Admin-gated operations (rewards-vault binding, pause, config and validator updates,
//! redelegation) and the guardian's narrower, purely defensive ones.

use cosmwasm_std::{attr, Addr, DepsMut, Env, MessageInfo, Response, Uint128};
use serde::{Deserialize, Serialize};

use crate::consts::ABSOLUTE_MAX_VALIDATORS;
use crate::error::ContractError;
use crate::helpers::*;
use crate::proto::*;
use crate::state::*;
use std::collections::BTreeSet;

/// The `rewards-vault` `QueryMsg::Owner {}` / `OwnerResponse`, mirrored here so the
/// main contract can verify a candidate vault without depending on its crate.
///
/// The encoding must match the vault's byte for byte. Nothing checks that at
/// compile time, so it is pinned from both sides by wire-format tests: one here,
/// asserting the exact JSON this contract emits, and one in the vault, asserting
/// that the same JSON deserializes into its own message types.
#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum VaultQueryMsg {
    Owner {},
}

/// The exact JSON this contract sends the vault for the ownership check. Exposed
/// for the wire-format regression test.
#[cfg(test)]
pub(crate) fn vault_owner_query_json() -> Result<String, ContractError> {
    Ok(cosmwasm_std::to_json_string(&VaultQueryMsg::Owner {})?)
}

#[derive(Deserialize)]
struct VaultOwnerResponse {
    owner: String,
}

/// cw2 metadata the vault stores under the raw `contract_info` key.
#[derive(Deserialize)]
struct VaultContractInfo {
    contract: String,
}

/// The cw2 `contract` name the candidate vault must report.
const REWARDS_VAULT_CONTRACT_NAME: &str = "crates.io:vatom-rewards-vault";

/// Point the contract's distribution withdraw-address at the `rewards-vault` so
/// staking rewards never land in this contract's bank (leaving its balance to
/// hold only unbonded proceeds, which makes `FinalizeUnbondBatch`'s balance read
/// exact). Admin-only; must be called before staking (`Stake` is gated on it).
///
/// The candidate vault is *verified*, not trusted, at three levels:
/// 1. its **on-chain code id** must equal the mandatory `expected_code_id`, AND it
///    must be **immutable** (no wasm migrate admin) — **code-provenance proof**: a
///    lookalike running different bytecode is rejected, and a genuine vault whose
///    bytecode could be swapped later by a migrate admin is rejected too, so the
///    pin holds for the lifetime of the binding.
/// 2. its cw2 `contract_info` must report the `vatom-rewards-vault` name, and
/// 3. its `Owner {}` must equal this contract (so `RestakeRewards` can `Sweep` it).
///
/// (2) and (3) are self-reported and catch misconfiguration, not a crafted
/// lookalike — which is why (1) exists. Re-pointing an already-set vault is a
/// paused-only governance action, so a live binding can't be changed out from
/// under existing deposits by accident or a compromised key.
///
/// Whatever the outgoing vault holds moves to the incoming one **in the same
/// transaction**: swept into this contract and sent straight on. Nothing can sweep a
/// vault the config no longer points at, so leaving a balance behind would strand it.
///
/// Requiring the outgoing vault to be empty first would make rotation deniable:
/// draining it takes an unpaused `RestakeRewards`, the swap needs a pause, and
/// between the two anyone could send 1 uatom to the public vault address (or call
/// `Compound`) and force the whole sequence to start again a vesting window later.
/// Moving the balance inside the swap is safe even though the sweep passes ATOM
/// through this contract's bank, which settlement reads: the sweep and the onward
/// send are consecutive messages of one transaction, so no settlement can run between
/// them and the bank ends where it started. `dispose_to_community_pool` relies on the
/// same pattern.
pub(crate) fn execute_set_rewards_vault(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    vault: String,
    expected_code_id: u64,
) -> Result<Response, ContractError> {
    let mut config = CONFIG.load(deps.storage)?;
    ensure_admin(&config, &info.sender)?;
    if config.rewards_vault.is_some() && !config.paused {
        return Err(ContractError::Paused);
    }
    let vault = deps.api.addr_validate(&vault)?;
    // Replacing a live vault: carry its balance across (see above).
    let mut carry: Vec<cosmwasm_std::CosmosMsg> = Vec::new();
    let mut carried = Uint128::zero();
    if let Some(current) = &config.rewards_vault {
        if *current != vault {
            RETIRED_VAULTS.save(deps.storage, current, &())?;
            carried = deps
                .querier
                .query_balance(current.as_str(), &config.atom_denom)?
                .amount;
            if !carried.is_zero() {
                carry.push(crate::rewards::wasm_sweep_msg(
                    current.as_str(),
                    &config.atom_denom,
                    carried,
                )?);
                carry.push(
                    cosmwasm_std::BankMsg::Send {
                        to_address: vault.to_string(),
                        amount: vec![cosmwasm_std::coin(carried.u128(), &config.atom_denom)],
                    }
                    .into(),
                );
            }
        }
    }
    // (1) Code-provenance pin: the bound address must run exactly the expected
    // uploaded code id (what a self-reported cw2 name cannot prove) AND have no
    // migrate admin, so that code can never be swapped out from under the binding.
    let on_chain = deps
        .querier
        .query_wasm_contract_info(vault.as_str())
        .map_err(|_| ContractError::InvalidRewardsVault)?;
    if on_chain.code_id != expected_code_id || on_chain.admin.is_some() {
        return Err(ContractError::InvalidRewardsVault);
    }
    // (2) cw2 contract name.
    let info_bytes = deps
        .querier
        .query_wasm_raw(vault.as_str(), b"contract_info".to_vec())
        .map_err(|_| ContractError::InvalidRewardsVault)?
        .ok_or(ContractError::InvalidRewardsVault)?;
    let info: VaultContractInfo =
        cosmwasm_std::from_json(&info_bytes).map_err(|_| ContractError::InvalidRewardsVault)?;
    if info.contract != REWARDS_VAULT_CONTRACT_NAME {
        return Err(ContractError::InvalidRewardsVault);
    }
    // (3) Owner is this contract.
    let owner: VaultOwnerResponse = deps
        .querier
        .query_wasm_smart(vault.as_str(), &VaultQueryMsg::Owner {})
        .map_err(|_| ContractError::InvalidRewardsVault)?;
    if owner.owner != env.contract.address.as_str() {
        return Err(ContractError::InvalidRewardsVault);
    }
    config.rewards_vault = Some(vault.clone());
    CONFIG.save(deps.storage, &config)?;
    Ok(Response::new()
        .add_messages(carry)
        .add_message(set_withdraw_address_msg(vault.as_str()))
        .add_attributes([
            attr("action", "set_rewards_vault"),
            attr("rewards_vault", vault.as_str()),
            attr("carried_atom", carried.to_string()),
        ]))
}

pub(crate) fn execute_set_paused(
    deps: DepsMut,
    info: MessageInfo,
    paused: bool,
) -> Result<Response, ContractError> {
    CONFIG.update(deps.storage, |mut config| -> Result<_, ContractError> {
        ensure_admin(&config, &info.sender)?;
        config.paused = paused;
        Ok(config)
    })?;
    Ok(Response::new().add_attributes([
        attr("action", "set_paused"),
        attr("paused", paused.to_string()),
    ]))
}

/// Cap the pooled ATOM, or lift the cap. Admin-only.
///
/// Lowering it below the current pool is permitted: that blocks new deposits without
/// touching anyone's position, which is the behavior a rollout wants if something
/// looks wrong. It is deliberately not a pause — redemptions and claims continue.
pub(crate) fn execute_set_deposit_cap(
    deps: DepsMut,
    info: MessageInfo,
    cap: Option<Uint128>,
) -> Result<Response, ContractError> {
    let mut config = CONFIG.load(deps.storage)?;
    ensure_admin(&config, &info.sender)?;
    config.deposit_cap = cap;
    CONFIG.save(deps.storage, &config)?;
    Ok(Response::new().add_attributes([
        attr("action", "set_deposit_cap"),
        attr(
            "deposit_cap",
            cap.map_or_else(|| "none".into(), |c| c.to_string()),
        ),
    ]))
}

/// The mutable half of `Config`, as one value.
///
/// Grouped rather than passed as six positional arguments: the list grew past what a reader can
/// keep straight, and a mistaken argument order between two `Option<String>`s or two
/// `Option<Uint128>`s would compile and silently write the wrong field.
pub(crate) struct ConfigUpdate {
    pub admin: Option<String>,
    pub guardian: Option<String>,
    pub clear_guardian: bool,
    pub min_stake_amount: Option<Uint128>,
    pub min_redeem_amount: Option<Uint128>,
    pub unbond_batch_seconds: Option<u64>,
}

pub(crate) fn execute_update_config(
    deps: DepsMut,
    info: MessageInfo,
    update: ConfigUpdate,
) -> Result<Response, ContractError> {
    let ConfigUpdate {
        admin,
        guardian,
        clear_guardian,
        min_stake_amount,
        min_redeem_amount,
        unbond_batch_seconds,
    } = update;
    // Authenticate before touching any caller-supplied input so an unauthorized
    // caller never reaches (or learns about) input validation.
    let mut config = CONFIG.load(deps.storage)?;
    ensure_admin(&config, &info.sender)?;

    if let Some(admin) = admin {
        config.admin = deps.api.addr_validate(&admin)?;
    }
    // Appointing and retiring in one request states two intentions and cannot honor both.
    // Resolving it silently by clearing would let a malformed rotation payload report success
    // while leaving the emergency role empty, a fail-open in the control plane. Conflicting
    // intent is refused.
    if guardian.is_some() && clear_guardian {
        return Err(ContractError::InvalidConfig(
            "guardian and clear_guardian cannot both be set".into(),
        ));
    }
    if let Some(guardian) = guardian {
        config.guardian = Some(deps.api.addr_validate(&guardian)?);
    }
    if clear_guardian {
        // Explicit, because `guardian: None` has to keep meaning "leave it alone" for
        // every caller that omits the field. Pointing the guardian at the admin is not a
        // substitute: it stops being retirement the moment the admin role moves on,
        // leaving a former admin holding pause and validator-removal authority
        // indefinitely.
        config.guardian = None;
    }
    if let Some(min_stake_amount) = min_stake_amount {
        if min_stake_amount.is_zero() {
            return Err(ContractError::InvalidConfig(
                "min_stake_amount must be non-zero".into(),
            ));
        }
        config.min_stake_amount = min_stake_amount;
    }
    if let Some(min_redeem_amount) = min_redeem_amount {
        if min_redeem_amount.is_zero() {
            return Err(ContractError::InvalidConfig(
                "min_redeem_amount must be non-zero".into(),
            ));
        }
        config.min_redeem_amount = min_redeem_amount;
    }
    // `unbonding_period_seconds` is deliberately absent: it is fixed at
    // instantiate. Batch maturity is read from the chain's own
    // `MsgUndelegateResponse.completion_time`, so the configured period does
    // not decide when funds are considered to have arrived; it only bounds
    // the batch cadence below. Keeping it immutable removes a parameter
    // whose change could otherwise make a batch finalize before its ATOM
    // existed.
    if let Some(unbond_batch_seconds) = unbond_batch_seconds {
        config.unbond_batch_seconds = unbond_batch_seconds;
    }
    validate_batch_window(config.unbond_batch_seconds, config.unbonding_period_seconds)?;

    CONFIG.save(deps.storage, &config)?;
    Ok(Response::new().add_attribute("action", "update_config"))
}

/// Replace the validator set.
///
/// The count bound applies to the **union of the proposed set and the validators the contract
/// still has a live delegation with**, not merely to the proposed list.
///
/// A rotation does not move stake: `UpdateValidators` changes where *future* deposits go, while
/// the outgoing validators keep their delegations until later unbond batches happen to drain
/// them — which for a small or inactive position may be never. So repeated legitimate rotations
/// accumulate live delegations without limit, and the configured ceiling stops meaning anything
/// for the operation it exists to protect: `ProcessUnbondBatch` fans out over the *live* set, one
/// undelegation plus one reply each. The measured table in `consts.rs` puts 64 live validators at
/// roughly 41% of a Hub block, so an unbounded live set can eventually make that transaction
/// unpayable — at which point burned redemption receipts sit in a batch that cannot be processed.
///
/// Bounding the union is the cheap fix: it costs one delegation query on an admin-only path and
/// makes the ceiling apply to the iteration domain it was measured against. An operator rotating
/// beyond the bound has to drain the outgoing validators first, which is the behavior the gas
/// budget assumed all along.
pub(crate) fn execute_update_validators(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    validators: Vec<ValidatorConfig>,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_admin(&config, &info.sender)?;
    validate_validators(&validators)?;
    if validators.len() > config.max_validators as usize {
        return Err(ContractError::TooManyValidators {
            count: validators.len(),
            max: config.max_validators,
        });
    }
    // Reject a set containing a validator that is not
    // bonded. Beyond catching a fat-fingered address,
    // requiring *bonded* rather than merely *existing* keeps
    // the set free of validators that earn no rewards: stake
    // parked with one silently stops compounding for every
    // holder.
    ensure_validators_bonded(&deps.querier, &validators)?;

    // The bound that actually matters: how many validators will `ProcessUnbondBatch` iterate?
    let live = current_delegations(&deps.querier, &env.contract.address, &config.atom_denom)?;
    let proposed: BTreeSet<&str> = validators.iter().map(|v| v.address.as_str()).collect();
    let union = proposed.len()
        + live
            .iter()
            .filter(|(address, amount)| !amount.is_zero() && !proposed.contains(address.as_str()))
            .count();
    if union > ABSOLUTE_MAX_VALIDATORS as usize {
        return Err(ContractError::TooManyLiveValidators {
            union,
            absolute: ABSOLUTE_MAX_VALIDATORS,
        });
    }

    let mut config = config;
    config.validators = validators;
    // Declaring a set *is* the review a guardian's reduction was waiting for: the admin has just
    // stated the intended allocation, weights and all. Clearing the halt here rather than through
    // a separate message means resuming cannot be done without saying what the allocation should
    // be — and there is deliberately no guardian message that clears it.
    let resumed = config.deposits_halted;
    config.deposits_halted = false;
    CONFIG.save(deps.storage, &config)?;
    Ok(Response::new().add_attributes([
        attr("action", "update_validators"),
        attr("resumed_deposits", resumed.to_string()),
    ]))
}

// ── the guardian ─────────────────────────────────────────────────────────────────────────
//
// One authorization helper and three handlers, all of which end in a strictly smaller
// contract. There is no fourth handler, and that absence is the security property: a stolen
// guardian key has no message through which to move a token, raise a limit, or make itself the
// admin. The worst it can do is stop the protocol, which the admin then restarts.

/// The admin, or the appointed guardian. Never anyone else.
fn ensure_guardian(config: &Config, sender: &Addr) -> Result<(), ContractError> {
    if config.admin == sender || config.guardian.as_ref().is_some_and(|g| g == sender) {
        return Ok(());
    }
    Err(ContractError::Unauthorized)
}

/// Freeze the contract. Deliberately one-way: `SetPaused { paused: false }` is admin-only, so
/// whoever raised the alarm cannot also decide it is over.
pub(crate) fn execute_guardian_pause(
    deps: DepsMut,
    info: MessageInfo,
) -> Result<Response, ContractError> {
    let mut config = CONFIG.load(deps.storage)?;
    ensure_guardian(&config, &info.sender)?;
    config.paused = true;
    CONFIG.save(deps.storage, &config)?;
    Ok(Response::new().add_attributes([attr("action", "guardian_pause"), attr("by", info.sender)]))
}

/// Reduce the deposit cap, or introduce one. Refuses anything that is not strictly a reduction,
/// so this message cannot be used to widen exposure however it is called.
pub(crate) fn execute_guardian_lower_cap(
    deps: DepsMut,
    info: MessageInfo,
    cap: Uint128,
) -> Result<Response, ContractError> {
    let mut config = CONFIG.load(deps.storage)?;
    ensure_guardian(&config, &info.sender)?;
    if let Some(current) = config.deposit_cap {
        if cap >= current {
            return Err(ContractError::CapNotLowered {
                requested: cap.to_string(),
                current: current.to_string(),
            });
        }
    }
    config.deposit_cap = Some(cap);
    CONFIG.save(deps.storage, &config)?;
    Ok(Response::new().add_attributes([
        attr("action", "guardian_lower_deposit_cap"),
        attr("deposit_cap", cap.to_string()),
        attr("by", info.sender),
    ]))
}

/// Drop validators from the set so no further stake is delegated to them.
///
/// Survivor weights are re-normalized in proportion to what they held, rather than taken from
/// the caller: a guardian who could set weights could put the whole pool behind one validator,
/// which increases risk and is therefore an admin's decision. Removing every validator is
/// refused for the same reason a pause is reversible only by the admin — it would leave the
/// contract unable to stake at all.
pub(crate) fn execute_guardian_remove_validators(
    deps: DepsMut,
    info: MessageInfo,
    remove: Vec<String>,
) -> Result<Response, ContractError> {
    let mut config = CONFIG.load(deps.storage)?;
    ensure_guardian(&config, &info.sender)?;

    let removing: BTreeSet<&str> = remove.iter().map(String::as_str).collect();
    // Naming a validator that is not in the set is a mistake worth reporting rather than
    // ignoring: it usually means the wrong address, and a silent no-op would read as success
    // while the bad validator kept receiving stake.
    for address in &removing {
        if !config.validators.iter().any(|v| v.address == *address) {
            return Err(ContractError::NotInValidatorSet((*address).to_owned()));
        }
    }

    let survivors: Vec<ValidatorConfig> = config
        .validators
        .iter()
        .filter(|v| !removing.contains(v.address.as_str()))
        .cloned()
        .collect();
    if survivors.is_empty() {
        return Err(ContractError::EmptyValidatorSet);
    }

    config.validators = renormalise_weights(survivors)?;
    // Re-validated rather than trusted: the re-normalization is the only place in this contract
    // that computes weights, and a set whose weights do not total the denominator would make
    // every later `Stake` allocate wrongly.
    validate_validators(&config.validators)?;

    // The part that makes "a guardian can only subtract" true rather than merely intended.
    //
    // Removal is not purely subtractive: the survivors absorb the removed weight. A guardian who
    // removed all but one would therefore point every later deposit and every compounded reward
    // at a single validator — more concentration, more slashing exposure, and precisely the
    // decision this role is documented as unable to make. Refusing to leave a single survivor
    // would not fix it either, since three is concentrated compared to twenty and no threshold
    // is defensible.
    //
    // So the reduction takes effect and new delegation stops until an admin declares a set. The
    // guardian still gets what it needs — no further stake reaches the removed validators,
    // immediately — and the reallocation decision stays where it was always said to be.
    config.deposits_halted = true;

    let remaining = config.validators.len();
    CONFIG.save(deps.storage, &config)?;
    Ok(Response::new().add_attributes([
        attr("action", "guardian_remove_validators"),
        attr("removed", remove.join(",")),
        attr("remaining", remaining.to_string()),
        attr("deposits_halted", "true"),
        attr("by", info.sender),
    ]))
}

/// Move an existing delegation. Admin-only — this one *does* move funds, even though it moves
/// them between the contract's own delegations and cannot send them anywhere else.
///
/// `dst` must be in the configured set. Without that check this message could scatter stake
/// across validators the allocation never chose, and every later `ProcessUnbondBatch` would have
/// to fan out over them — the live-validator count the gas ceiling is measured against.
pub(crate) fn execute_admin_redelegate(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    src_validator: String,
    dst_validator: String,
    amount: Option<Uint128>,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_admin(&config, &info.sender)?;
    if src_validator == dst_validator {
        return Err(ContractError::RedelegateToSelf);
    }
    if !config.validators.iter().any(|v| v.address == dst_validator) {
        return Err(ContractError::RedelegateToUnconfigured(dst_validator));
    }
    // Configured is not the same as bonded: membership was checked against the bonded set
    // when the set was last declared, and a validator can be jailed since. The chain accepts
    // a redelegation to a jailed or unbonding validator, and the moved stake then earns
    // nothing and cannot be redelegated again for a full unbonding period — the opposite of
    // what an evacuation is for.
    if !bonded_validator_set(&deps.querier)?.contains(&dst_validator) {
        return Err(ContractError::ValidatorNotBonded(dst_validator));
    }

    // `None` means "all of it", read from the chain rather than from any stored figure: the
    // live delegation is slash-adjusted, and a stored number would over-ask and fail.
    let live = current_delegations(&deps.querier, &env.contract.address, &config.atom_denom)?;
    let held = live
        .iter()
        .find(|(address, _)| address == &src_validator)
        .map(|(_, amount)| *amount)
        .unwrap_or_default();
    let moving = amount.unwrap_or(held);
    if moving.is_zero() || moving > held {
        return Err(ContractError::InvalidConfig(format!(
            "cannot redelegate {moving} from {src_validator}, which holds {held}"
        )));
    }

    Ok(Response::new()
        .add_message(cosmwasm_std::StakingMsg::Redelegate {
            src_validator: src_validator.clone(),
            dst_validator: dst_validator.clone(),
            amount: cosmwasm_std::coin(moving.u128(), &config.atom_denom),
        })
        .add_attributes([
            attr("action", "admin_redelegate"),
            attr("src_validator", src_validator),
            attr("dst_validator", dst_validator),
            attr("amount", moving.to_string()),
        ]))
}
