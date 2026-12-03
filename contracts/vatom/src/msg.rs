//! Public message and response types (instantiate / execute / query / migrate).

use cosmwasm_std::{Decimal, Uint128};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::state::{UnbondBatch, ValidatorConfig, Withdrawal};

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct InstantiateMsg {
    pub admin: Option<String>,
    pub atom_denom: String,
    /// Final segment of the receipt denom, which becomes
    /// `factory/<contract address>/<receipt_subdenom>`. This is the **base** unit —
    /// a micro unit, 10^-6 of one display token — so name it accordingly (`uvatom`,
    /// the way the Hub's own base unit is `uatom`). Permanent once instantiated.
    pub receipt_subdenom: String,
    /// Ticker the receipt is displayed under, e.g. `vATOM`. Also used as the name of
    /// the display denom unit, so it must not collide with the base denom.
    pub receipt_symbol: String,
    /// Human-readable token name, e.g. `Liquid Staked ATOM`.
    pub receipt_name: String,
    /// One-line description carried in the chain's bank metadata.
    pub receipt_description: String,
    pub unbonding_period_seconds: u64,
    /// Defaults to `unbonding_period_seconds / 6` (min 1) if omitted.
    pub unbond_batch_seconds: Option<u64>,
    pub validators: Vec<ValidatorConfig>,
    pub protocol_fee_bps: Option<u64>,
    pub min_stake_amount: Option<Uint128>,
    pub min_redeem_amount: Option<Uint128>,
    pub max_validators: Option<u32>,
    /// Ceiling on the pooled ATOM; omit for uncapped. Set this for a staged rollout.
    pub deposit_cap: Option<Uint128>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct MigrateMsg {}

/// One batch's governed settlement, for `AdminFinalizeUnbondBatches`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct BatchFinalization {
    pub batch_id: u64,
    /// Realized ATOM per batch unit, in `[0, 1]` — the batch is credited
    /// `total_units × slashing_effect`, capped at its backing. Batch units equal the
    /// recorded obligation in ATOM unless a slash was reconciled while the batch was
    /// still open (see `UnbondBatch::total_units`), so for an ordinary batch this is
    /// simply the fraction of the obligation that arrived.
    pub slashing_effect: Decimal,
    /// Only consulted for a batch whose maturity was **forecast** rather than
    /// chain-reported, and only when crediting less than its full backing. Such a
    /// batch cannot distinguish "slashed" from "has not arrived yet", so the default
    /// refuses. Setting it states on the record that the difference is a real loss.
    /// Claims settle permanently either way.
    #[serde(default)]
    pub accept_shortfall: bool,
}

/// `snake_case` is the CosmWasm wire convention every client, script and explorer
/// assumes (`{"stake":{}}`). Without it serde derives `PascalCase` variants, which is
/// what a caller would have to send instead — a gratuitous divergence.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum ExecuteMsg {
    /// Deposit ATOM, mint vATOM, and delegate it. Each deposit goes to at most
    /// `MAX_DELEGATIONS_PER_DEPOSIT` validators: any marked `always_include` take their weight
    /// share first, and the rest goes to the eligible validators furthest below their target
    /// weight, so the set converges on its weights across deposits. Rejected until the rewards
    /// vault is configured.
    Stake {
        /// Refuse unless at least this much vATOM would be minted to the sender.
        #[serde(default)]
        min_receipt_out: Option<Uint128>,
    },
    /// Burn vATOM and record the request into the open unbond batch (priced at the
    /// current exchange rate). The chain undelegation is deferred to
    /// `ProcessUnbondBatch`; the proceeds are claimed via `Claim` after maturity.
    Redeem {
        receiver: Option<String>,
        /// Refuse unless at least this much ATOM would be recorded for the request.
        #[serde(default)]
        min_atom_out: Option<Uint128>,
    },
    /// Withdraw accrued staking rewards (to the rewards vault) for the validator
    /// set, paginated. Each withdrawal is a `reply_on_error` submessage so one
    /// un-withdrawable validator can't abort the call.
    Compound {
        start_after: Option<u32>,
        limit: Option<u32>,
    },
    /// Sweep the rewards vault and delegate it the same way `Stake` does, increasing the
    /// pool without minting new vATOM. The folded lump is recognized into the rate
    /// linearly over `REWARD_VESTING_SECONDS`.
    RestakeRewards {},
    /// Send the orphaned vault balance — rewards earned by a cohort that has fully exited — to
    /// the community pool. Permissionless: the destination is fixed, so there is nothing to
    /// race for. See `State::orphaned_rewards`.
    SweepOrphanedRewards {},
    /// Send the vault's whole balance of one non-ATOM denom to the community pool.
    ///
    /// On the Hub, a delegation to a validator that validates consumer chains also earns their
    /// tokens (`ibc/…`), and every reward withdrawal pays them into the vault with the ATOM.
    /// Nothing else here can move them: every other vault path is ATOM-only. Permissionless,
    /// allowed while paused (so it can run before a vault rotation, which leaves them behind),
    /// and the destination is fixed. ATOM is refused: it belongs to holders.
    ///
    /// `vault` names a vault this contract was bound to before (a rotation leaves foreign denoms
    /// behind, and the old address can still be credited); omit it for the current vault.
    SweepForeignRewards {
        denom: String,
        #[serde(default)]
        vault: Option<String>,
    },
    /// Re-price the pool against the contract's live total delegation, lowering the
    /// pool (and the exchange rate) to reflect any slashing. Permissionless; a
    /// single native delegation query — only ever reduces backing toward truth.
    Reconcile {},
    /// Close the open unbond batch and dispatch its aggregated undelegation (one
    /// native `MsgUndelegate` per validator, split proportional to current
    /// delegation), then open a fresh batch. Callable by anyone once the batch is old
    /// enough — time-based only, there is no early "batch is full" path. The window is the
    /// larger of `unbond_batch_seconds` and `ceil(observed unbonding period / 7)`.
    ProcessUnbondBatch {},
    /// Finalize a matured batch so its claims can be paid pro-rata. Reads the
    /// contract's actual (post-maturity) ATOM balance to measure the realized
    /// amount — exact, because rewards are segregated to the vault. Permissionless
    /// when exactly one batch is matured-and-unfinalized; otherwise use
    /// `AdminFinalizeUnbondBatch`. Mandatory before any claim.
    FinalizeUnbondBatch {
        batch_id: u64,
    },
    /// Admin/governance settlement for **every** batch whose ATOM has arrived, in one
    /// call. This is the path when the permissionless `FinalizeUnbondBatch` cannot
    /// attribute the balance — more than one batch has arrived, or a batch's maturity
    /// was forecast rather than chain-reported.
    ///
    /// It must cover all arrived batches together because allocating a shortfall
    /// across commingled proceeds is a **global** decision: which batch bears which
    /// part of a loss cannot be expressed one batch at a time. Settling them
    /// individually is either unsafe (a batch credited out of a sibling's ATOM) or
    /// unsatisfiable (each blocked by the others' full backing), and there is no
    /// per-batch bound that is both. The contract therefore checks the *total*
    /// credited against the unreserved balance and leaves the allocation to the
    /// caller, who is the only party that can know it.
    ///
    /// Admin-only; a pause is **not** required, since this is reached by ordinary
    /// keeper lateness and demanding one would freeze the protocol over a missed cron.
    /// Each credit is still capped at what its batch undelegated.
    AdminFinalizeUnbondBatches {
        finalizations: Vec<BatchFinalization>,
    },
    /// Convenience form of `AdminFinalizeUnbondBatches` for one batch. It has the same
    /// requirement — it will refuse unless that batch is the *only* one whose ATOM has
    /// arrived — so it stays safe when several have.
    AdminFinalizeUnbondBatch {
        batch_id: u64,
        slashing_effect: Decimal,
        #[serde(default)]
        accept_shortfall: bool,
    },
    Claim {
        request_id: u64,
    },
    /// Configure the `rewards-vault` companion contract and point this contract's
    /// distribution withdraw-address at it. Admin-only; required before staking.
    /// `expected_code_id` is **mandatory**: the bound vault must run exactly that
    /// uploaded code id (verified against the chain) and be **immutable** (no wasm
    /// migrate admin), so its bytecode can never be swapped afterward. The cw2-name
    /// and `Owner {}` checks are defense in depth.
    SetRewardsVault {
        vault: String,
        expected_code_id: u64,
    },
    SetPaused {
        paused: bool,
    },
    /// Admin-only. Cap `total_pooled_atom`, or `None` to uncap. Lowering it below the
    /// current pool is allowed and simply blocks further deposits — it never forces a
    /// redemption.
    SetDepositCap {
        cap: Option<Uint128>,
    },
    /// Admin-only. Note `unbonding_period_seconds` is **not** updatable: it is
    /// fixed at instantiate and only bounds the batch cadence (maturity comes
    /// from the chain's own completion times), so leaving it mutable would be
    /// admin power with no upside.
    UpdateConfig {
        admin: Option<String>,
        /// Appoint the guardian — the key that may pause, lower the cap and remove validators,
        /// and nothing else. `None` leaves the current one in place.
        guardian: Option<String>,
        /// Remove the guardian entirely, leaving only the admin.
        ///
        /// Separate from `guardian` because that field's `None` must keep meaning "unchanged" for
        /// the callers that omit it. Pointing the guardian at the admin's own address is *not*
        /// retirement: it stops being equivalent the moment the admin role moves, and leaves a
        /// former admin holding pause and validator-removal authority.
        #[serde(default)]
        clear_guardian: bool,
        min_stake_amount: Option<Uint128>,
        min_redeem_amount: Option<Uint128>,
        unbond_batch_seconds: Option<u64>,
    },
    /// Admin-only. Every validator in the new set must be bonded on chain.
    UpdateValidators {
        validators: Vec<ValidatorConfig>,
    },

    /// Move an existing delegation from one validator to another. Admin-only.
    ///
    /// The reason this exists: removing a validator from the configured set governs only
    /// *future* delegations. Stake already sitting with a validator that has gone bad stays
    /// there and drains only through unbond processing — three weeks at best. On the Hub a
    /// redelegation is immediate and does not restart the unbonding clock, so this is the only
    /// fast exit the protocol can offer.
    ///
    /// `src` may be a validator that has already been removed from the set — that is the
    /// expected case. `dst` must be *in* the set, so this can never scatter stake somewhere the
    /// configured allocation would not have put it. `amount` of `None` moves everything.
    ///
    /// The chain imposes its own limits, and they are not checked here because the chain
    /// reports them precisely: at most 7 redelegation entries per (delegator, src, dst), and
    /// stake that has just arrived at a validator by redelegation cannot be redelegated onward
    /// for the unbonding period.
    AdminRedelegate {
        src_validator: String,
        dst_validator: String,
        amount: Option<Uint128>,
    },

    /// The narrow, immediate powers. See [`GuardianMsg`].
    Guardian(GuardianMsg),
}

/// What a guardian may do — and the list is the guarantee.
///
/// Every variant here can only *reduce* what the contract will do next: stop it, take on less,
/// or stake with fewer validators. There is deliberately no unpause, no cap raise, no validator
/// addition and no admin transfer, so a stolen guardian key cannot move a single token; the worst
/// it can do is stop the protocol until the admin restores it.
///
/// That asymmetry is the whole point, and it is the pattern liquid-staking protocols converge on:
/// Neutron's security subDAO can call `pause()` and nothing else, and only the main DAO can
/// unpause; Lido's GateSeal committee can halt withdrawals and hold no other power. Speed is
/// safe when the fast key can only subtract.
///
/// The admin may call these too — a guardian is a *restriction* of the admin, not a separate
/// authority.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum GuardianMsg {
    /// Freeze staking, redeeming and claiming. Unpausing is admin-only, on purpose: a defensive
    /// stop should not be reversible by whoever caused it.
    Pause {},
    /// Reduce the deposit cap, or introduce one where the pool was uncapped. Never raises it.
    /// Existing positions are untouched — a cap only refuses new deposits.
    LowerDepositCap { cap: Uint128 },
    /// Drop validators from the configured set, and **halt new delegation** until an admin calls
    /// `UpdateValidators`.
    ///
    /// The halt is the safety-critical half, not a detail. Survivors absorb the removed weight —
    /// re-normalized in proportion to what they held, never supplied by the caller — so reducing
    /// the set *concentrates* it, and reducing it to one validator would point every later
    /// deposit and every compounded reward at that one. Weights alone therefore could not keep
    /// concentration out of a guardian's hands; refusing to delegate anything until an admin
    /// declares an allocation does.
    ///
    /// While the halt stands, `Stake` and `RestakeRewards` are refused with `DepositsHalted`.
    /// `Redeem`, `Claim`, batch processing and finalization all continue — a bad validator must
    /// not freeze anyone's exit, which is why this is narrower than `Pause`. There is no guardian
    /// message that lifts it.
    ///
    /// At least one validator must remain, and naming one that is not in the set is an error
    /// rather than a silent no-op.
    ///
    /// This governs future delegations only. Use `AdminRedelegate` to move what is already
    /// staked.
    RemoveValidators { validators: Vec<String> },
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum QueryMsg {
    Config {},
    State {},
    ExchangeRate {},
    /// One withdrawal, enriched with everything needed to render its real status.
    Withdrawal {
        request_id: u64,
    },
    /// A claimant's withdrawals, newest ids last. `claimant` matches either the
    /// `owner` or the `receiver`, since `Claim` accepts either.
    Withdrawals {
        claimant: String,
        start_after: Option<u64>,
        limit: Option<u32>,
    },
    /// One unbond batch.
    Batch {
        batch_id: u64,
    },
    /// Batches by id.
    Batches {
        start_after: Option<u64>,
        limit: Option<u32>,
    },
    /// Batches that have been processed but not yet finalized — what a keeper needs to
    /// act on, and where a `forecast_maturity` batch shows up.
    PendingFinalization {},
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct ExchangeRateResponse {
    pub atom_per_vatom: Decimal,
}

/// A withdrawal plus the batch-derived facts a caller needs to display it honestly.
///
/// Every field here exists because the raw `Withdrawal` is misleading on its own:
/// `atom_amount` is the *recorded obligation*, not a promise, and a UI that renders it
/// as "you will receive X" is mis-selling. The real amount is only known once the batch
/// is finalized, and even then a claim can fail if it has not been.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct WithdrawalInfo {
    pub withdrawal: Withdrawal,
    /// `None` until the batch is processed: a fresh redemption has no maturity yet, so
    /// there is nothing to count down to. Once set it is the chain's own completion
    /// time, unless `forecast_maturity` is true.
    pub claimable_at: Option<u64>,
    /// The batch's maturity is a local forecast rather than chain-reported. Settlement
    /// then goes through the governed path, so treat any timing shown as provisional.
    pub forecast_maturity: bool,
    /// `None` until the batch is finalized; below 1 when the batch was slashed. It is
    /// realized ATOM per batch unit, so for a request that joined an already-slashed batch
    /// it is applied to `withdrawal.units`, not to `atom_amount` — use `payout_atom`.
    pub slashing_effect: Option<Decimal>,
    /// What `Claim` would pay right now, computed by the same code the contract pays
    /// from. `None` until the batch is finalized, because the haircut is unknowable
    /// before that.
    pub payout_atom: Option<Uint128>,
    /// Whether this withdrawal has reached the point in its lifecycle where it can be paid:
    /// processed, matured, finalized, unclaimed, and the contract not paused.
    ///
    /// Deliberately **not** "the caller can claim this". `Claim` additionally requires the
    /// sender to be the owner or the receiver, and a query has no sender, so this field cannot
    /// promise that `Claim` would succeed for an arbitrary caller holding a public request id.
    pub ready_to_claim: bool,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct WithdrawalsResponse {
    pub withdrawals: Vec<WithdrawalInfo>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, JsonSchema)]
pub struct BatchesResponse {
    pub batches: Vec<UnbondBatch>,
}
