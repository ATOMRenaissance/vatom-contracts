//! Bonding: deposit ATOM, mint vATOM, and delegate across the validator set.

use cosmwasm_std::{attr, DepsMut, Env, MessageInfo, Response};

use crate::consts::LOCKED_RECEIPT_SUPPLY;
use crate::error::ContractError;
use crate::helpers::*;
use crate::proto::*;
use crate::state::*;

pub(crate) fn execute_stake(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    min_receipt_out: Option<cosmwasm_std::Uint128>,
) -> Result<Response, ContractError> {
    let config = CONFIG.load(deps.storage)?;
    ensure_not_paused(&config)?;
    ensure_deposits_not_halted(&config)?;
    // Staking creates delegations whose rewards must be routed to the vault before
    // any accrue; refuse until the withdraw-address has been pointed there.
    if config.rewards_vault.is_none() {
        return Err(ContractError::RewardsVaultNotSet);
    }
    // Re-price against live delegations *before* the cap check and the mint, so a slash that
    // nobody has reconciled yet cannot make this deposit mint against a stale, too-high pool.
    // See `reconcile_pool` for the arithmetic of who loses what.
    let current = current_delegations(&deps.querier, &env.contract.address, &config.atom_denom)?;
    reconcile_pool_against(deps.storage, &current)?;

    // A new cohort may only start once the previous one is completely wound down.
    //
    // Snapshotting the vault balance at the first stake would not be enough.
    // The departed cohort's ATOM stays delegated until its batch is processed
    // and keeps accruing rewards in the distribution module, and a
    // permissionless `Compound` moves those into the vault *after* any
    // snapshot, where they would read as the new cohort's. A one-time bank
    // snapshot cannot classify a future distribution withdrawal by cohort; only
    // waiting can.
    //
    // `pending_claim_atom == 0` is the honest condition: every former batch has been finalized,
    // so its undelegations completed and their automatic reward withdrawals with them. Adding
    // "and the vault is empty" closes the last gap — whatever those withdrawals deposited must
    // be disposed of (`SweepOrphanedRewards`) rather than inherited.
    //
    // The cost is real and worth stating: after a *total* exit, deposits are closed until the
    // last batch finalizes, which is an unbonding period. That only happens when literally
    // every holder has left, and reopening sooner is precisely what created the hazard.
    //
    // Since v0.23.0 a pool's supply never returns to zero once it has taken a deposit (see
    // `LOCKED_RECEIPT_SUPPLY`), so a total exit can no longer happen in a pool created by this
    // version. The branch still runs for the very first deposit, and for an empty pool migrated
    // from an older version, which may still be winding a former cohort down.
    let mut disposal: Vec<cosmwasm_std::CosmosMsg> = Vec::new();
    let mut disposed = cosmwasm_std::Uint128::zero();
    let state = STATE.load(deps.storage)?;
    if state.total_receipt_supply.is_zero() {
        if !state.pending_claim_atom.is_zero() {
            return Err(ContractError::CohortWindDownIncomplete {
                pending: state.pending_claim_atom.to_string(),
            });
        }
        // Whatever the vault holds now is the departed cohort's, and is disposed of **in this
        // transaction** rather than being a precondition for it.
        //
        // Requiring the vault to already be empty would be a liveness bug: the
        // vault is an ordinary account that anyone can send to, so an
        // adversary could deny every reopening deposit for the cost of 1 uatom
        // plus gas, repeatedly, by donating between a sweep and the stake.
        // Disposing here removes that race: the invariant is "all pre-restart
        // vault funds are disposed of before this deposit is delegated", not
        // "a public account happened to be empty when this transaction was
        // broadcast".
        if let Some(vault) = config.rewards_vault.as_ref() {
            let stranded = deps
                .querier
                .query_balance(vault.as_str(), &config.atom_denom)?
                .amount;
            if !stranded.is_zero() {
                disposal = crate::rewards::dispose_to_community_pool(
                    vault.as_str(),
                    &config.atom_denom,
                    stranded,
                )?;
                disposed = stranded;
            }
        }
    }

    let amount = one_coin(&info, &config.atom_denom)?;
    if amount < config.min_stake_amount {
        return Err(ContractError::ZeroAmount);
    }
    // A deposit into an empty pool locks `LOCKED_RECEIPT_SUPPLY` of its 1:1 mint forever, so
    // it must exceed that by at least one unit — otherwise the depositor would be minted
    // nothing. See the constant for why the lock is the share-inflation defense.
    //
    // `min_stake_amount` cannot do this job: it is an operator setting, usually 1, and it
    // applies to every deposit alike.
    let first_deposit = state.total_receipt_supply.is_zero();
    if first_deposit && amount <= LOCKED_RECEIPT_SUPPLY {
        return Err(ContractError::FirstDepositTooSmall {
            amount: amount.to_string(),
            minimum: LOCKED_RECEIPT_SUPPLY.to_string(),
        });
    }

    // Bound exposure during a staged rollout. Checked against the resulting pool, so
    // redemptions free up room and the cap tracks live exposure rather than cumulative
    // inflow.
    if let Some(cap) = config.deposit_cap {
        let would_be = checked_add(STATE.load(deps.storage)?.total_pooled_atom, amount)?;
        if would_be > cap {
            return Err(ContractError::DepositCapExceeded {
                would_be: would_be.to_string(),
                cap: cap.to_string(),
            });
        }
    }

    // `priced` is what this deposit adds to the recorded supply; `minted` is what reaches the
    // depositor. They differ only on the first deposit, by the locked amount.
    let priced = mint_amount(deps.storage, amount, env.block.time.seconds())?;
    let minted = if first_deposit {
        checked_sub(priced, LOCKED_RECEIPT_SUPPLY)?
    } else {
        priced
    };
    // Reject deposits that round to zero shares. Without this guard a late
    // depositor could lose funds to a previously-inflated exchange rate (the
    // classic ERC4626 inflation attack), and a zero-share mint would also leave
    // `total_pooled_atom` and `total_receipt_supply` permanently desynchronized.
    if minted.is_zero() {
        return Err(ContractError::ZeroShares);
    }
    // The caller's own bound on what this deposit buys. The rate can move between signing and
    // inclusion — a slash reconciled above lowers it — and only the depositor knows what they
    // were willing to accept.
    if let Some(minimum) = min_receipt_out {
        if minted < minimum {
            return Err(ContractError::SlippageExceeded {
                actual: minted.to_string(),
                minimum: minimum.to_string(),
            });
        }
    }
    let (eligible, validator_query) = eligible_validators(&deps.querier, &config.validators)?;
    let allocations = allocate(&config.validators, &eligible, &current, amount)?;
    // Disposal first: the departed cohort's rewards leave before this deposit is delegated.
    let response = Response::new().add_messages(disposal).add_message(mint_msg(
        env.contract.address.as_str(),
        &config.receipt_denom,
        minted,
        info.sender.as_str(),
    )?);
    let response = delegate_all(&config.atom_denom, allocations, response);

    STATE.update(deps.storage, |mut state| -> Result<_, ContractError> {
        state.total_pooled_atom = checked_add(state.total_pooled_atom, amount)?;
        state.total_receipt_supply = checked_add(state.total_receipt_supply, priced)?;
        Ok(state)
    })?;

    let mut attrs = vec![
        attr("action", "stake"),
        attr("owner", info.sender),
        attr("atom_amount", amount),
        attr("minted_vatom", minted),
        attr("validator_query", validator_query),
    ];
    // Only when it happened: an attribute that is present and zero on every ordinary stake is
    // noise, and the interesting case is a cohort reopening.
    if !disposed.is_zero() {
        attrs.push(attr("orphaned_rewards_disposed", disposed));
    }
    if first_deposit {
        attrs.push(attr("locked_vatom", LOCKED_RECEIPT_SUPPLY));
    }
    Ok(response.add_attributes(attrs))
}
