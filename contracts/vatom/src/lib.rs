//! vATOM — a free-to-use, Hub-local ATOM liquid staking contract.
//!
//! The contract runs directly on the Cosmos Hub and orchestrates Hub-local
//! modules (staking, distribution, bank, tokenfactory). Because it runs on the
//! Hub it never uses ICA/ICQ: it holds plain delegations and reads its own
//! per-validator delegation with native `StakingQuery::AllDelegations`. Staking
//! and distribution actions are emitted as typed
//! [`cosmwasm_std::StakingMsg`] / [`cosmwasm_std::DistributionMsg`]; only the
//! tokenfactory mint/burn/create-denom messages (no typed CosmWasm equivalent)
//! are emitted as [`cosmwasm_std::CosmosMsg::Any`] with protobuf-encoded payloads
//! against the constant type URLs in `consts`.
//!
//! Module layout. Only `error`, `msg` and `state` are public — the rest are
//! implementation detail and are named in plain code style, because linking to a
//! private item from public documentation produces a link that does not resolve for
//! anyone reading the published docs:
//! - `consts` — reply-id bases, limits, protobuf type URLs
//! - [`error`] — [`ContractError`]
//! - [`msg`] — instantiate / execute / query / migrate messages and responses
//! - [`state`] — storage types and keys
//! - `proto` — native staking/distribution wrappers and tokenfactory
//!   `CosmosMsg::Any` builders
//! - `math` — the arithmetic core: every value-moving formula as a pure function, the code
//!   the Lean proofs in `formal/` are about
//! - `helpers` — shared share-math, the reward-vesting basis, delegation
//!   fan-out, and id/version bookkeeping
//! - `contract` — entry points (instantiate / execute / query / reply / migrate)
//!   that dispatch to the handler modules below
//! - `stake` / `unbond` / `rewards` / `admin` — execute-message handlers
//!
//! A companion `rewards-vault` contract (workspace member) is the segregated
//! reward sink.

mod admin;
mod consts;
mod contract;
pub mod error;
mod helpers;
pub mod math;
pub mod msg;
mod proto;
mod rewards;
mod stake;
pub mod state;
mod unbond;


pub use error::ContractError;
pub use msg::{ExchangeRateResponse, ExecuteMsg, InstantiateMsg, MigrateMsg, QueryMsg};
pub use state::{
    Config, ContractVersion, State, UnbondBatch, UnbondBatchStatus, ValidatorConfig, Withdrawal,
};

#[cfg(not(feature = "library"))]
pub use contract::{execute, instantiate, migrate, query, reply};
