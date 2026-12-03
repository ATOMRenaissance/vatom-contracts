//! Storage types and keys.

use cosmwasm_std::{Addr, Decimal, Uint128};
use cw_storage_plus::{Item, Map};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct ValidatorConfig {
    pub address: String,
    pub weight_bps: u64,
    /// Receive this validator's weight share of **every** deposit and reward fold, rather than
    /// only when it is among the furthest below target. ("Every" deposit large enough for that
    /// share to be at least 1 uatom: below `10000 / weight_bps` uatom it floors to zero.) Lets
    /// the operator's own validator be guaranteed a part of each deposit while the rest of the
    /// set is filled by shortfall. It
    /// never overrides eligibility: a jailed or inactive validator is skipped all the same.
    /// At most `MAX_DELEGATIONS_PER_DEPOSIT - 1` validators may set it.
    #[serde(default)]
    pub always_include: bool,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct Config {
    pub admin: Addr,
    /// A key that can only ever make the contract do *less*.
    ///
    /// It may pause, lower the deposit cap, and remove validators — nothing else. It cannot
    /// unpause, raise the cap, add a validator, move funds, or change who the admin is, because
    /// there is no message that lets it. The separation exists so the reaction to a validator
    /// going bad can be immediate and held by a key that is worth much less to steal than the
    /// admin's.
    ///
    /// `#[serde(default)]` so a config written before this field existed still loads: an
    /// instance migrating from ≤0.18.0 simply has no guardian until the admin appoints one.
    #[serde(default)]
    pub guardian: Option<Addr>,
    /// New delegation is stopped pending an admin's review of the validator set.
    ///
    /// Set whenever a guardian removes validators, and cleared only by an admin declaring a
    /// validator set with `UpdateValidators`. It exists because removal alone is *not* purely
    /// subtractive: the survivors absorb the removed weight, so a guardian that removed all but
    /// one would send every later deposit and every compounded reward to that single validator —
    /// an increase in concentration, and exactly the decision the guardian is not supposed to
    /// make.
    ///
    /// Narrower than `paused` on purpose. It gates the two paths that create delegations,
    /// `Stake` and `RestakeRewards`, and nothing else — so a validator being removed does not
    /// freeze anyone's redemption or claim. A defensive action should not strand exits.
    #[serde(default)]
    pub deposits_halted: bool,
    pub atom_denom: String,
    pub receipt_subdenom: String,
    pub receipt_denom: String,
    pub unbonding_period_seconds: u64,
    /// How long an unbond batch accumulates requests before it can be processed.
    /// Bounded below (`>= ceil(unbonding_period / 7)`) so no more than 7 batches
    /// per validator can be unbonding at once — the Cosmos limit of 7 unbonding
    /// entries per (delegator, validator) pair.
    pub unbond_batch_seconds: u64,
    pub validators: Vec<ValidatorConfig>,
    pub protocol_fee_bps: u64,
    pub min_stake_amount: Uint128,
    pub min_redeem_amount: Uint128,
    pub max_validators: u32,
    pub paused: bool,
    /// Companion `rewards-vault` contract. Set post-instantiate via
    /// `SetRewardsVault`, which also points the contract's distribution
    /// withdraw-address here so staking rewards never land in this contract's bank
    /// — leaving its balance to hold only unbonded proceeds, which makes
    /// `FinalizeUnbondBatch`'s balance read an exact slashing measurement. Staking
    /// is gated until this is set.
    pub rewards_vault: Option<Addr>,
    /// Admission gate on **external deposits**, or `None` for no gate.
    ///
    /// A staged rollout needs a way to bound how much new money the contract takes on while it
    /// earns confidence, and without this the only lever is `SetPaused`, which is
    /// all-or-nothing. `Stake` is refused when it would take `total_pooled_atom` above this
    /// value. It measures the *pool* rather than cumulative inflow, so raising it is a real
    /// increase in exposure and redemptions free up room.
    ///
    /// **It is not a hard ceiling on managed exposure**, for two reasons. `RestakeRewards`
    /// increases the pool without consulting it — deliberately, because refusing to compound at
    /// the cap would strand rewards in the vault and stall the exchange rate for everyone,
    /// which is a worse failure than briefly exceeding a self-imposed limit. And the figure
    /// excludes `pending_claim_atom` and `claimable_reserve_atom`, so a full redemption frees
    /// the whole advertised headroom while that cohort's ATOM is still in the contract's care.
    ///
    /// Size it as "how much new deposit am I willing to admit", not "how much ATOM can this
    /// contract ever hold".
    ///
    /// `serde(default)` so a `Config` written before this field existed still
    /// deserializes, as uncapped — which is the pre-existing behavior.
    #[serde(default)]
    pub deposit_cap: Option<Uint128>,
}

/// Pool accounting. `total_pooled_atom` is the ATOM backing the vATOM supply (the
/// contract's plain delegations attributable to current holders). The two claim
/// counters track ATOM already owed to exited holders and are excluded from the
/// exchange rate. A `Redeem` reduces the pool and burns vATOM immediately; the
/// chain undelegation is deferred and batched (see [`UnbondBatch`]).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct State {
    /// ATOM backing the receipt supply. Increased by `Stake`/`RestakeRewards`,
    /// decreased by `Redeem` (at request time) and by `Reconcile` on slashing.
    pub total_pooled_atom: Uint128,
    pub total_receipt_supply: Uint128,
    /// ATOM owed to unbond requests that have not yet been settled — i.e. everything
    /// from the moment of `Redeem` until its batch is finalized. That spans **both**
    /// the still-open batch and the processed-but-unfinalized ones: it is incremented
    /// at `Redeem`, while the batch is still accepting requests, and moved into
    /// `claimable_reserve_atom` at finalize.
    pub pending_claim_atom: Uint128,
    /// Finalized claim funds sitting in the contract bank, reserved for `Claim`.
    /// Incremented (by the realized amount) at finalize, decremented at `Claim`.
    pub claimable_reserve_atom: Uint128,
    pub next_withdrawal_id: u64,
    /// The batch currently accepting unbond requests.
    pub current_unbond_batch_id: u64,
    pub next_unbond_batch_id: u64,
    /// Reward lump currently vesting into the exchange rate (xERC4626-style). The
    /// folded amount is already delegated and in `total_pooled_atom`, but the
    /// *rate* recognizes only the vested fraction: the rate basis is
    /// `total_pooled_atom − unvested(now)`, which rises from the pre-fold level to
    /// the full pooled value over `REWARD_VESTING_SECONDS`, so a reward fold can't
    /// jump the rate (defeating the JIT reward sandwich).
    pub vesting_rewards: Uint128,
    /// Block time at which the current `vesting_rewards` window started.
    pub vesting_started_at: u64,
    /// Unbonding period the chain most recently *demonstrated*, in seconds: the gap
    /// between processing a batch and the completion time the staking module
    /// returned for it. Written by the undelegation replies.
    ///
    /// `unbonding_period_seconds` is fixed at instantiate and only bounds the batch
    /// cadence, so nothing in the contract notices if the chain's real period
    /// changes under it — which would quietly weaken the 7-entries-per-validator
    /// invariant. This exposes the real value so a keeper can alert on divergence
    /// instead of the mismatch being invisible. Zero until the first batch is
    /// processed.
    pub last_observed_unbonding_seconds: u64,
}

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, JsonSchema)]
pub enum UnbondBatchStatus {
    /// Accepting unbond requests.
    Open,
    /// Closed and dispatched to the chain; claimable once `claimable_at` passes.
    Unbonding,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct UnbondBatch {
    pub id: u64,
    pub status: UnbondBatchStatus,
    /// Sum of ATOM owed to the requests in this batch, priced at each request's
    /// time. This is the *recorded obligation* and the fixed denominator for the
    /// finalize haircut (`slashing_effect = realized / total_atom`); it never moves
    /// after a request is recorded, so each withdrawal's recorded `atom_amount`
    /// stays consistent with it.
    pub total_atom: Uint128,
    /// The batch's *live slash-adjusted backing* while it is still bonded (the open
    /// batch's ATOM stays delegated until `ProcessUnbondBatch`). Tracked separately
    /// from `total_atom` so a slash landing in the pre-process window is shared
    /// between continuing holders (`total_pooled_atom`) and this exiting batch
    /// proportionally — `Reconcile` and `ProcessUnbondBatch` keep the invariant
    /// `total_pooled_atom + open_batch.backing == live_delegation` (modulo a slash
    /// not yet observed). It is what actually gets undelegated; the resulting
    /// `realized` then drives a `slashing_effect < 1` so claims are haircut. Equals
    /// `total_atom` absent any slash.
    pub backing: Uint128,
    pub request_count: u32,
    pub created_at: u64,
    /// Earliest chain completion time among this batch's unbonding entries — the
    /// first moment any of its ATOM can be sitting in the contract's bank. Set
    /// from `MsgUndelegateResponse` in `reply`, never predicted. This is what
    /// makes `FinalizeUnbondBatch`'s balance read attributable: another batch may
    /// only be ignored while *none* of its entries has completed.
    pub first_arrival_at: Option<u64>,
    /// Latest chain completion time among this batch's unbonding entries: the
    /// point at which *all* of its ATOM has arrived, so the batch can be
    /// finalized and claimed. Also set from `MsgUndelegateResponse` in `reply`
    /// (`None` until the undelegations have replied), so a mis-set
    /// `unbonding_period_seconds` cannot make a batch mature early.
    pub claimable_at: Option<u64>,
    /// True when at least one of this batch's entries had **no** chain-reported
    /// completion time, so its maturity above is a local forecast
    /// (`now + unbonding_period_seconds`) rather than a fact.
    ///
    /// Processing deliberately still succeeds in that case — refusing would strand
    /// redeemers whose `vATOM` is already burned, since only a processed batch can
    /// ever be finalized or claimed. What the flag buys is that the *unearned*
    /// confidence is not silently reused: a forecast batch is barred from the
    /// permissionless `FinalizeUnbondBatch` and must go through the governed
    /// `AdminFinalizeUnbondBatch`, where the credited amount is explicit and
    /// bounded. Expected to be `false` on any chain that reports
    /// `MsgUndelegateResponse` (verified on Gaia v27); a run of `true` means the
    /// chain changed and operators should investigate.
    pub forecast_maturity: bool,
    /// Set by `FinalizeUnbondBatch` to the fraction of `total_atom` actually
    /// received (1.0 when there was no slash during the unbonding window).
    pub slashing_effect: Option<Decimal>,
    /// Realized ATOM not yet claimed from this batch. Set at finalization to the
    /// batch's realized total; each claim subtracts its payout and the final claim
    /// sweeps whatever remains, so per-withdrawal flooring never strands rounding
    /// dust in `claimable_reserve_atom`.
    pub unclaimed_atom: Uint128,
    /// Number of claims settled against this batch. When it reaches `request_count`
    /// the batch is fully claimed and the last claim sweeps the dust.
    pub claimed_count: u32,
    /// Block height at which this batch was first seen to be matured.
    ///
    /// Settlement reads the contract's bank balance to measure what came back, and that
    /// read is only meaningful once the chain has actually delivered the ATOM. It has
    /// not, at the moment maturity first passes: the Cosmos SDK runs transactions
    /// *before* the staking module's end-of-block work, and that end-of-block work is
    /// what calls `CompleteUnbonding` to move a matured undelegation into the delegator's
    /// account. A finalize landing in the first block whose time reaches `claimable_at`
    /// therefore reads a bank that does not contain this batch yet, computes a realized
    /// amount of zero, and writes that haircut permanently. This was confirmed on a live
    /// chain, where an unslashed batch whose ATOM arrived two blocks later recorded
    /// `slashing_effect = 0`.
    ///
    /// So maturity is *observed* at one height and the balance may only be *read* at a
    /// strictly greater one. By then the observing block's end-of-block work has run and
    /// the ATOM is present. This is the same rule Drop enforces with
    /// `expected_release_time < ica_balance_local_time` — requiring the balance
    /// observation to postdate the release — and that Stride gets structurally by reading
    /// host state only through a light client, which can only ever see committed blocks.
    ///
    /// `serde(default)` so batches written before this field existed still deserialize, as
    /// `None`: they simply need one observation call before they can settle, which is the
    /// safe direction.
    #[serde(default)]
    pub arrival_observed_height: Option<u64>,
    /// Sum of the batch units held by this batch's requests (see `Withdrawal::units`).
    ///
    /// Units exist because one `slashing_effect` is applied to the whole batch, and the
    /// requests in it need not be equally impaired. A slash reconciled while the batch is open
    /// lowers `backing` for the requests already in it; a request arriving afterwards brings
    /// fresh, unslashed backing. Valuing both by face amount let the later request subsidize
    /// the earlier ones — 100 ATOM backed by 95 and a fresh 100 ATOM settled at 97.5 each,
    /// with the reserve still balancing exactly. So a request joins at the batch's current
    /// backing per unit, and payouts are `units × realized / total_units`.
    ///
    /// Equal to `total_atom` in a batch no slash has touched. `None` on batches written
    /// before v0.23.0, which means exactly that.
    #[serde(default)]
    pub total_units: Option<Uint128>,
}

impl UnbondBatch {
    /// Total units, reading a pre-v0.23.0 batch's absent figure as its face total.
    pub fn units(&self) -> Uint128 {
        self.total_units.unwrap_or(self.total_atom)
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct Withdrawal {
    pub id: u64,
    pub owner: Addr,
    pub receiver: Addr,
    pub atom_amount: Uint128,
    /// The unbond batch this request belongs to; its `claimable_at` gates the claim.
    pub batch_id: u64,
    pub requested_at: u64,
    pub claimed: bool,
    /// What `Claim` actually transferred, recorded at claim time.
    ///
    /// Without this, a claimed withdrawal's payout could only be *recomputed* from the batch's
    /// current `claimed_count` and `unclaimed_atom` — which move as siblings claim, so once the
    /// batch is exhausted the recomputation yields zero rather than the amount historically
    /// paid. A front end rendering that for a claimed row tells the user they received nothing.
    ///
    /// `serde(default)` for storage compatibility: withdrawals claimed before this field
    /// existed stay `None`, and the query reports the amount as unavailable rather than
    /// inventing one.
    #[serde(default)]
    pub paid_atom: Option<Uint128>,
    /// This request's share of its batch, in batch units (see `UnbondBatch::total_units`).
    /// Equals `atom_amount` unless the batch was already impaired by a slash when this request
    /// joined. `None` on withdrawals written before v0.23.0, which means exactly that.
    #[serde(default)]
    pub units: Option<Uint128>,
}

impl Withdrawal {
    /// Batch units, reading a pre-v0.23.0 withdrawal's absent figure as its face amount.
    pub fn units(&self) -> Uint128 {
        self.units.unwrap_or(self.atom_amount)
    }
}

/// cw2-compatible version record stored under the canonical `contract_info` key,
/// so external tooling that reads cw2 metadata keeps working without pulling in a
/// cw2 release pinned to a different cosmwasm-std major.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct ContractVersion {
    pub contract: String,
    pub version: String,
}

pub(crate) const CONTRACT_INFO: Item<ContractVersion> = Item::new("contract_info");
pub(crate) const CONFIG: Item<Config> = Item::new("config");
pub(crate) const STATE: Item<State> = Item::new("state");
pub(crate) const WITHDRAWALS: Map<u64, Withdrawal> = Map::new("withdrawals");
/// Secondary index `(claimant, request_id) -> ()` so a claimant's withdrawals can be
/// listed. Without it `Withdrawal { request_id }` is only answerable by someone who
/// already knows the id, which no front end does.
///
/// Both `owner` and `receiver` are indexed, because `Claim` accepts either, so both
/// need to be able to find it. Written at `Redeem`; entries are kept after claiming so
/// history stays queryable.
pub(crate) const WITHDRAWALS_BY_CLAIMANT: Map<(&Addr, u64), ()> =
    Map::new("withdrawals_by_claimant");
pub(crate) const UNBOND_BATCHES: Map<u64, UnbondBatch> = Map::new("unbond_batches");
/// Validators a processed batch undelegated from, and the chain completion time
/// of that entry: `(batch_id, validator) -> completion_seconds`. Written at
/// `ProcessUnbondBatch` with a `0` placeholder and overwritten by the
/// undelegation's reply with the real time; consumed at `FinalizeUnbondBatch` to
/// release that validator's `UNBONDING_ENTRIES` slot once the entry has
/// completed. The per-entry times are kept (rather than only the batch min/max)
/// as an audit trail for the finalize attribution.
pub(crate) const UNBOND_BATCH_VALIDATORS: Map<(u64, String), u64> =
    Map::new("unbond_batch_validators");
/// In-flight on-chain unbonding entries per validator. Incremented when a batch is
/// processed (one entry per validator it undelegates from) and decremented when
/// that batch is finalized. Guards the Cosmos 7-entries-per-(delegator,validator)
/// limit.
pub(crate) const UNBONDING_ENTRIES: Map<String, u32> = Map::new("unbonding_entries");
/// Processed-but-not-yet-finalized batches, keyed `(claimable_at, batch_id)` so the
/// earliest-maturing entry sorts first. Inserted (and re-keyed as the batch's
/// completion time is learned) by the undelegation replies, removed at finalize.
/// `FinalizeUnbondBatch` walks it to enforce the attribution rule: the balance
/// read may only be credited to this batch while no *other* in-flight batch has
/// had an entry complete (`MultipleMaturedBatches`).
pub(crate) const PROCESSED_UNFINALIZED: Map<(u64, u64), ()> = Map::new("unbond_matured_queue");

/// Certifies that every batch in `PROCESSED_UNFINALIZED` stores its first possible arrival in
/// the format 0.23.0 introduced (the processing time, not a forecast maturity).
///
/// Set at instantiate, and at a migration that finds the queue empty. Its absence means the
/// queue's provenance is unknown: an instance may have passed through 0.23–0.27 from a
/// pre-0.23 pool with processed batches still pending, and the stored version alone cannot show
/// that. `migrate` refuses while it is absent and the queue is not empty.
pub(crate) const PENDING_QUEUE_FORMAT_V023: Item<bool> = Item::new("pending_queue_format_v023");

/// Vaults this contract was bound to before the current one. A retired vault is still owned by
/// this contract, so it can still be swept; `SweepForeignRewards` uses that to clear non-ATOM
/// rewards left behind at a rotation, or credited to the old address afterwards.
pub(crate) const RETIRED_VAULTS: Map<&Addr, ()> = Map::new("retired_vaults");
