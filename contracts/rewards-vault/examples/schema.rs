//! Emit JSON schemas for the vault's public messages.
//!
//! Run with `cargo schema` (the alias in `.cargo/config.toml`) and commit the result whenever a
//! message changes. An *example* rather than a bin so that `cosmwasm-schema` stays a
//! dev-dependency and can never be linked into the contract.
use std::env::current_dir;
use std::fs::create_dir_all;

use cosmwasm_schema::{export_schema, remove_schemas, schema_for};
use rewards_vault::{ExecuteMsg, InstantiateMsg, OwnerResponse, QueryMsg};

fn main() {
    let mut out_dir = current_dir().unwrap();
    out_dir.push("schema");
    create_dir_all(&out_dir).unwrap();
    remove_schemas(&out_dir).unwrap();

    export_schema(&schema_for!(InstantiateMsg), &out_dir);
    export_schema(&schema_for!(ExecuteMsg), &out_dir);
    export_schema(&schema_for!(QueryMsg), &out_dir);
    export_schema(&schema_for!(OwnerResponse), &out_dir);
}
