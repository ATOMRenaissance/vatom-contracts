//! Rewards vault for the vATOM liquid staking contract.
//!
//! Drop (dATOM) keeps staking *rewards* on a separate account from the one that
//! holds delegations and receives unbonded proceeds, by pointing the delegator's
//! distribution withdraw-address at it (`MsgSetWithdrawAddress`). That separation
//! is what lets Drop read its delegator balance after a batch matures and treat
//! `actual / expected` as an exact slashing measurement — no rewards pollute it.
//!
//! A single CosmWasm contract cannot sign for a second bank account, so this
//! minimal companion contract *is* that second account. The main vATOM contract
//! sets this vault as its reward withdraw-address, so every staking reward
//! (including the ones the SDK auto-withdraws on undelegate/redeem) lands here
//! instead of in the main contract's bank. The main contract then `Sweep`s this
//! vault when it compounds. Its only privileged caller is its `owner` (the main
//! contract).

use cosmwasm_std::{
    entry_point, to_json_binary, Addr, BankMsg, Binary, Deps, DepsMut, Env, MessageInfo, Response,
    StdResult, Uint128,
};
use cw_storage_plus::Item;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use thiserror::Error;

pub const CONTRACT_NAME: &str = "crates.io:vatom-rewards-vault";
pub const CONTRACT_VERSION: &str = env!("CARGO_PKG_VERSION");

const OWNER: Item<Addr> = Item::new("owner");

/// cw2-format contract metadata under the standard `contract_info` key, so the
/// main vATOM contract can raw-query it during `SetRewardsVault` and confirm the
/// address is genuinely a `vatom-rewards-vault` (not just any contract that
/// happens to answer `Owner {}`).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct ContractInfo {
    pub contract: String,
    pub version: String,
}

const CONTRACT_INFO: Item<ContractInfo> = Item::new("contract_info");

#[derive(Error, Debug, PartialEq)]
pub enum ContractError {
    #[error("{0}")]
    Std(#[from] cosmwasm_std::StdError),
    #[error("unauthorized")]
    Unauthorized,
    #[error("asked to sweep {requested} {denom} but the vault holds {balance}")]
    InsufficientBalance {
        denom: String,
        requested: String,
        balance: String,
    },
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct InstantiateMsg {
    /// The vATOM main contract — the only address allowed to sweep this vault.
    pub owner: String,
}

/// NOTE: `rename_all = "snake_case"` is load-bearing, not cosmetic. The main vATOM
/// contract deliberately does not depend on this crate; it mirrors these messages
/// locally (`rewards::VaultExecuteMsg`, `admin::VaultQueryMsg`) and those mirrors
/// are `snake_case`. Without this attribute serde would derive `PascalCase` variants
/// here, so every `Sweep` the main contract sends would be rejected as an unknown
/// variant — breaking `RestakeRewards`. See `wire_format_is_snake_case`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum ExecuteMsg {
    /// Send `denom` to the owner. With `amount: Some(n)`, sends exactly `n` and
    /// leaves any remainder in the vault, refusing if the vault holds less than `n`;
    /// with `None`, sends the whole balance. Owner-only. The main contract passes an
    /// explicit amount (the balance it queried) so a deposit arriving between its query
    /// and this sweep can't be forwarded and mis-accounted as unbond proceeds.
    Sweep {
        denom: String,
        amount: Option<Uint128>,
    },
}

/// `snake_case` for the same reason as [`ExecuteMsg`]: the main contract's mirrored
/// `Owner {}` query must deserialize here, or `SetRewardsVault`'s ownership check
/// fails and the vault can never be bound.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum QueryMsg {
    Owner {},
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct OwnerResponse {
    pub owner: String,
}

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn instantiate(
    deps: DepsMut,
    _env: Env,
    _info: MessageInfo,
    msg: InstantiateMsg,
) -> Result<Response, ContractError> {
    let owner = deps.api.addr_validate(&msg.owner)?;
    OWNER.save(deps.storage, &owner)?;
    CONTRACT_INFO.save(
        deps.storage,
        &ContractInfo {
            contract: CONTRACT_NAME.to_owned(),
            version: CONTRACT_VERSION.to_owned(),
        },
    )?;
    Ok(Response::new()
        .add_attribute("action", "instantiate")
        .add_attribute("owner", owner))
}

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn execute(
    deps: DepsMut,
    env: Env,
    info: MessageInfo,
    msg: ExecuteMsg,
) -> Result<Response, ContractError> {
    match msg {
        ExecuteMsg::Sweep { denom, amount } => {
            let owner = OWNER.load(deps.storage)?;
            if info.sender != owner {
                return Err(ContractError::Unauthorized);
            }
            let balance = deps.querier.query_balance(env.contract.address, &denom)?;
            // Forward exactly the requested amount, or the whole balance when no amount is
            // given. An amount above the balance is refused rather than clamped: the caller
            // asked for a specific sum, and quietly sending less would leave it accounting
            // for money it did not receive.
            let send = match amount {
                None => balance.amount,
                Some(requested) if requested <= balance.amount => requested,
                Some(requested) => {
                    return Err(ContractError::InsufficientBalance {
                        denom,
                        requested: requested.to_string(),
                        balance: balance.amount.to_string(),
                    })
                }
            };
            let mut response = Response::new()
                .add_attribute("action", "sweep")
                .add_attribute("denom", denom.clone())
                .add_attribute("amount", send);
            // Only emit a send when there is something to forward (a zero-coin
            // bank send is rejected by the SDK).
            if !send.is_zero() {
                response = response.add_message(BankMsg::Send {
                    to_address: owner.to_string(),
                    amount: vec![cosmwasm_std::coin(send.u128(), &denom)],
                });
            }
            Ok(response)
        }
    }
}

#[cfg_attr(not(feature = "library"), entry_point)]
pub fn query(deps: Deps, _env: Env, msg: QueryMsg) -> StdResult<Binary> {
    match msg {
        QueryMsg::Owner {} => to_json_binary(&OwnerResponse {
            owner: OWNER.load(deps.storage)?.to_string(),
        }),
    }
}

#[cfg(test)]
#[allow(deprecated)] // mock_info keeps these tests terse
mod tests {
    use super::*;
    use cosmwasm_std::testing::{mock_dependencies, mock_env, mock_info, MockApi};
    use cosmwasm_std::{coins, from_json, CosmosMsg, Uint128};

    fn owner_addr() -> String {
        MockApi::default().addr_make("owner").to_string()
    }

    fn setup(deps: DepsMut) -> String {
        let owner = owner_addr();
        instantiate(
            deps,
            mock_env(),
            mock_info("deployer", &[]),
            InstantiateMsg {
                owner: owner.clone(),
            },
        )
        .unwrap();
        owner
    }

    #[test]
    fn sweep_forwards_full_balance_to_owner() {
        let mut deps = mock_dependencies();
        let owner = setup(deps.as_mut());
        let env = mock_env();
        deps.querier
            .bank
            .update_balance(env.contract.address.as_str(), coins(5_000, "uatom"));

        let res = execute(
            deps.as_mut(),
            env,
            mock_info(&owner, &[]),
            ExecuteMsg::Sweep {
                denom: "uatom".to_owned(),
                amount: None,
            },
        )
        .unwrap();
        match &res.messages[0].msg {
            CosmosMsg::Bank(BankMsg::Send { to_address, amount }) => {
                assert_eq!(to_address, &owner);
                assert_eq!(amount[0].amount, Uint128::new(5_000));
            }
            other => panic!("expected bank send, got {other:?}"),
        }
    }

    #[test]
    fn sweep_with_explicit_amount_forwards_only_that_and_leaves_the_rest() {
        let mut deps = mock_dependencies();
        let owner = setup(deps.as_mut());
        let env = mock_env();
        deps.querier
            .bank
            .update_balance(env.contract.address.as_str(), coins(5_000, "uatom"));

        let res = execute(
            deps.as_mut(),
            env,
            mock_info(&owner, &[]),
            ExecuteMsg::Sweep {
                denom: "uatom".to_owned(),
                amount: Some(Uint128::new(3_000)),
            },
        )
        .unwrap();
        match &res.messages[0].msg {
            CosmosMsg::Bank(BankMsg::Send { amount, .. }) => {
                assert_eq!(amount[0].amount, Uint128::new(3_000));
            }
            other => panic!("expected bank send, got {other:?}"),
        }
    }

    #[test]
    fn sweep_refuses_more_than_the_balance_rather_than_clamping() {
        let mut deps = mock_dependencies();
        let owner = setup(deps.as_mut());
        let env = mock_env();
        deps.querier
            .bank
            .update_balance(env.contract.address.as_str(), coins(5_000, "uatom"));

        let err = execute(
            deps.as_mut(),
            env,
            mock_info(&owner, &[]),
            ExecuteMsg::Sweep {
                denom: "uatom".to_owned(),
                amount: Some(Uint128::new(5_001)),
            },
        )
        .unwrap_err();
        assert_eq!(
            err,
            ContractError::InsufficientBalance {
                denom: "uatom".to_owned(),
                requested: "5001".to_owned(),
                balance: "5000".to_owned(),
            }
        );
    }

    #[test]
    fn sweep_with_zero_balance_emits_no_send() {
        let mut deps = mock_dependencies();
        let owner = setup(deps.as_mut());
        let res = execute(
            deps.as_mut(),
            mock_env(),
            mock_info(&owner, &[]),
            ExecuteMsg::Sweep {
                denom: "uatom".to_owned(),
                amount: None,
            },
        )
        .unwrap();
        assert!(res.messages.is_empty());
    }

    #[test]
    fn only_owner_can_sweep() {
        let mut deps = mock_dependencies();
        setup(deps.as_mut());
        let err = execute(
            deps.as_mut(),
            mock_env(),
            mock_info("intruder", &[]),
            ExecuteMsg::Sweep {
                denom: "uatom".to_owned(),
                amount: None,
            },
        )
        .unwrap_err();
        assert_eq!(err, ContractError::Unauthorized);
    }

    #[test]
    fn query_owner() {
        let mut deps = mock_dependencies();
        let owner = setup(deps.as_mut());
        let res: OwnerResponse =
            from_json(query(deps.as_ref(), mock_env(), QueryMsg::Owner {}).unwrap()).unwrap();
        assert_eq!(res.owner, owner);
    }
}

#[cfg(test)]
mod wire_format {
    use super::*;
    use cosmwasm_std::to_json_string;

    /// Pins the JSON encoding of this contract's messages.
    ///
    /// The main vATOM contract mirrors these types locally instead of depending on
    /// this crate, so nothing at compile time links the two representations — a
    /// stray (or missing) serde attribute on either side silently breaks the
    /// integration: without `rename_all` these would derive as `{"Sweep":...}` /
    /// `{"Owner":{}}` while the main contract sends `snake_case`, so `SetRewardsVault`
    /// could never bind a vault and `RestakeRewards` could never sweep one. The main
    /// contract pins its side with a matching test.
    #[test]
    fn wire_format_is_snake_case() {
        assert_eq!(
            to_json_string(&ExecuteMsg::Sweep {
                denom: "uatom".to_owned(),
                amount: Some(Uint128::new(7)),
            })
            .unwrap(),
            r#"{"sweep":{"denom":"uatom","amount":"7"}}"#
        );
        assert_eq!(
            to_json_string(&QueryMsg::Owner {}).unwrap(),
            r#"{"owner":{}}"#
        );
    }

    /// The exact bytes the main contract emits must deserialize here.
    #[test]
    fn accepts_the_main_contracts_encoding() {
        let sweep: ExecuteMsg =
            cosmwasm_std::from_json(br#"{"sweep":{"denom":"uatom","amount":"7"}}"#).unwrap();
        assert_eq!(
            sweep,
            ExecuteMsg::Sweep {
                denom: "uatom".to_owned(),
                amount: Some(Uint128::new(7))
            }
        );
        let owner: QueryMsg = cosmwasm_std::from_json(br#"{"owner":{}}"#).unwrap();
        assert_eq!(owner, QueryMsg::Owner {});
    }
}
