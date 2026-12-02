//! Emit JSON schemas for the contract's public messages.
//!
//! Integrators, indexers and front-ends generate clients from these. Run with
//! `cargo schema` (the alias in `.cargo/config.toml`) and commit the result whenever a
//! message changes, so that a breaking change to the interface shows up in the diff.
//!
//! This is an *example* rather than a bin so that `cosmwasm-schema` stays a
//! dev-dependency and can never be linked into the contract.
use std::env::current_dir;
use std::fs::create_dir_all;

use cosmwasm_schema::{export_schema, remove_schemas, schema_for};
use vatom::msg::{
    BatchesResponse, ExchangeRateResponse, ExecuteMsg, InstantiateMsg, MigrateMsg, QueryMsg,
    WithdrawalInfo, WithdrawalsResponse,
};
use vatom::state::{Config, State, UnbondBatch, Withdrawal};

fn main() {
    let mut out_dir = current_dir().unwrap();
    out_dir.push("schema");
    create_dir_all(&out_dir).unwrap();
    remove_schemas(&out_dir).unwrap();

    export_schema(&schema_for!(InstantiateMsg), &out_dir);
    export_schema(&schema_for!(ExecuteMsg), &out_dir);
    export_schema(&schema_for!(QueryMsg), &out_dir);
    export_schema(&schema_for!(MigrateMsg), &out_dir);
    // Query responses: `Config`/`State` are returned verbatim by their queries.
    export_schema(&schema_for!(Config), &out_dir);
    export_schema(&schema_for!(State), &out_dir);
    export_schema(&schema_for!(Withdrawal), &out_dir);
    export_schema(&schema_for!(UnbondBatch), &out_dir);
    export_schema(&schema_for!(ExchangeRateResponse), &out_dir);
    // Response types a client generates from. `WithdrawalInfo` is the response for both
    // withdrawal queries, not the bare `Withdrawal`.
    export_schema(&schema_for!(WithdrawalInfo), &out_dir);
    export_schema(&schema_for!(WithdrawalsResponse), &out_dir);
    export_schema(&schema_for!(BatchesResponse), &out_dir);
}
