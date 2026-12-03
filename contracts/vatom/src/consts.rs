//! Shared constants: reply-id bases, limits, and protobuf type URLs.

use cosmwasm_std::Uint128;

pub(crate) const CONTRACT_NAME: &str = "crates.io:vatom";
pub(crate) const CONTRACT_VERSION: &str = env!("CARGO_PKG_VERSION");
/// Oldest stored version `migrate` will upgrade in place.
///
/// 0.10.0 added the `WITHDRAWALS_BY_CLAIMANT` index, which is written at `Redeem`. An older
/// instance migrated in place would have an index covering only withdrawals created after the
/// upgrade, and a front end listing a user's redemptions would silently omit the older ones.
/// Rebuilding the index during `migrate` would mean an unbounded iteration over every withdrawal
/// ever made, so instances older than 0.10.0 have to be redeployed instead. (Versions before
/// that also changed batch storage in ways that do not deserialize.)
///
/// Later storage additions use `serde(default)` and stay compatible. A pool from before
/// `LOCKED_SUPPLY_SINCE` has its own, narrower restriction.
pub(crate) const MIN_COMPATIBLE_VERSION: (u64, u64, u64) = (0, 10, 0);

pub(crate) const BPS_DENOMINATOR: u64 = 10_000;

/// Receipt supply locked forever by the first deposit into an empty pool — 1 vATOM.
///
/// **This is the share-inflation defense** (Uniswap V2's `MINIMUM_LIQUIDITY`). Every mint
/// is floored against `pool / supply`, so an honest depositor can lose up to one share's
/// worth to rounding, and the whole attack is making one share worth a lot. With `S`
/// shares outstanding:
///
/// - **Donation** (raise the pool through the vault and the permissionless
///   `RestakeRewards`, which folds the vault's entire balance — the vault is an
///   ordinary account anyone can send to) lifts a share to `(P + D) / S`. Stealing `V`
///   therefore costs about `V · S` of capital.
/// - **Rounding** needs no donation at all. Stake an amount that mints one share short
///   of a whole, and the remainder stays in the pool; redeem back down; repeat. Each
///   cycle lifts the price by at most a factor of `1 + 1/S`.
///
/// At `S = 1` both are devastating: 83 rounding transactions made one share worth
/// 17.9 ATOM, after which a 35.9 ATOM deposit lost 8.97 ATOM. At `S ≥ 10^6`, doubling the
/// price by rounding takes ~700,000 cycles, and a donation large enough to matter is a
/// million-fold the theft — and is captured mostly by the locked shares, not the donor.
///
/// The first deposit into an empty pool is minted 1:1, but this much of it is added to
/// `total_receipt_supply` **without being minted to anyone**. Those units can never be
/// redeemed, so the recorded supply can never fall below this again, whoever exits.
/// `total_receipt_supply` therefore exceeds the bank supply of the receipt denom by
/// exactly this amount, for the life of the pool.
///
/// Two simpler designs fall short. Flooring only the first deposit does not hold: deposit the
/// minimum, redeem all but one share, and the supply is back to 1. Requiring "supply is zero or
/// at least 1 vATOM" on every `Stake` and `Redeem` closes that, but makes each exit depend on
/// everyone else's holdings: one uvatom of dust held anywhere would stop the last holder from
/// taking the supply to zero. Locking the supply once means no holder's redemption is ever
/// constrained by anyone else's, and the supply never reaches zero.
///
/// The cost is the first depositor's 1 ATOM, which stays delegated and backing the locked
/// shares forever. That is the operator's seed deposit by design.
///
/// Deliberately a constant, not a config field: it is the one parameter whose safe value
/// does not vary by deployment, and an operator who could set it could set it to 1.
pub(crate) const LOCKED_RECEIPT_SUPPLY: Uint128 = Uint128::new(1_000_000);

/// First version whose pools carry `LOCKED_RECEIPT_SUPPLY`. A pool that already has supply
/// outstanding under an older version was seeded without the lock, and nothing can add it
/// after the fact (the locked units must be paid for by a deposit), so `migrate` refuses to
/// upgrade such a pool in place. An *empty* older pool migrates fine: its next deposit locks.
pub(crate) const LOCKED_SUPPLY_SINCE: (u64, u64, u64) = (0, 23, 0);

/// Reply id for `ProcessUnbondBatch`'s undelegations (`reply_on_success`). The
/// reply carries `MsgUndelegateResponse.completion_time` — the chain's *own*
/// unbonding completion — which is what a batch's `first_arrival_at` /
/// `claimable_at` are built from, so maturity is never a local wall-clock
/// forecast. One shared id is enough: which batch and validator a reply belongs
/// to travels in the submessage `payload`, not in the id.
pub(crate) const REPLY_UNDELEGATE: u64 = 1_000_000;
/// Reply-id base for best-effort reward withdrawals in `Compound`
/// (`reply_on_error`): a failing validator (e.g. tombstoned/removed) is swallowed
/// in `reply` instead of aborting the whole call. Successful withdrawals fire no
/// reply.
pub(crate) const REPLY_COMPOUND_BASE: u64 = 2_000_000;

/// Default configured validator-set size, and the hard ceiling.
///
/// **Both are set from measurement.** The binding constraint is block gas, and the expensive
/// call is `ProcessUnbondBatch`, which emits one `MsgUndelegate` *plus one reply* for every
/// validator holding stake. (`Stake` and `RestakeRewards` reach at most
/// `MAX_DELEGATIONS_PER_DEPOSIT` validators, so they do not grow with the set.) Measured on
/// a purpose-built 64-validator test chain, against the Cosmos Hub's limit of **75,000,000 gas
/// per block**:
///
/// | validators | `ProcessUnbondBatch` used | wanted (1.4x) | share of a block |
/// |---|---|---|---|
/// | 64 | 22,224,830 | 31,108,051 | **41%** |
/// | 32 | 9,118,872 | 12,762,458 | 17% |
/// | 20 | 5,272,325 | 7,377,332 | 10% |
///
/// All three rows were measured, not extrapolated: the marginal cost per validator changes
/// with the set size, so a linear estimate from the 64 case overstates the smaller ones.
///
/// A ceiling of 64 would be unsafe: one routine transaction would occupy two fifths of a
/// block, and any gas-cost regression (a wasmvm change, a higher gas adjustment,
/// validator-set churn) could push it past the limit, at which point unbonding cannot be
/// processed at all and redemptions stall. 32 uses 17% of a block, a margin of about 6x; the
/// default of 20 uses 10%, about 10x.
///
/// **A caveat the ceiling does not cover:** `ProcessUnbondBatch` undelegates from every *live
/// delegation*, not from the configured set, and a validator removed by `UpdateValidators`
/// keeps its delegation until later batches drain it. So set churn temporarily raises the
/// count above `max_validators`, and the gas with it. It heals itself, because each batch
/// undelegates proportionally from all of them, but frequent churn should be avoided and the
/// live delegation count monitored.
pub(crate) const DEFAULT_MAX_VALIDATORS: u32 = 20;
pub(crate) const ABSOLUTE_MAX_VALIDATORS: u32 = 32;
/// At most this many validators receive any one deposit or reward fold.
///
/// Each deposit goes to the validators furthest below their target weight, so the set
/// converges on its weights across deposits rather than within each one. That keeps a
/// deposit's gas flat as the set grows: spreading every deposit across 32 validators would
/// cost each depositor 32 delegations, each of which also withdraws that validator's rewards.
pub(crate) const MAX_DELEGATIONS_PER_DEPOSIT: usize = 5;
/// The Hub's validator query, which Gaia v28+ allows contracts to make. Unlike
/// `StakingQuery::Validator` it reports bond status and the jailed flag.
pub(crate) const GRPC_QUERY_VALIDATOR: &str = "/cosmos.staking.v1beta1.Query/Validator";
/// `cosmos.staking.v1beta1.BondStatus::BOND_STATUS_BONDED`.
pub(crate) const BOND_STATUS_BONDED: i32 = 3;
/// Accrued ATOM below which `Compound` leaves a validator's rewards in place.
///
/// The Cosmos SDK pays a withdrawal in whole base units and sends the fractional remainder to the
/// community pool, so every withdrawal loses up to one uatom. Withdrawing a tiny accrual — which
/// anyone can trigger, since `Compound` is permissionless — mostly hands it to the pool. At 1,000
/// uatom the rounding is at most 0.1% of what is withdrawn. Rewards below it keep accruing and
/// are collected by a later call, or automatically when the delegation next changes.
pub(crate) const MIN_COMPOUND_REWARD: u128 = 1_000;

/// Sanity ceiling on the configurable unbonding period (~60 days) so a fat finger
/// cannot lock claims indefinitely.
pub(crate) const MAX_UNBONDING_PERIOD_SECONDS: u64 = 60 * 60 * 24 * 60;
/// Page size bounds for the list queries, so a caller cannot ask for an unbounded scan.
pub(crate) const DEFAULT_QUERY_LIMIT: u32 = 30;
pub(crate) const MAX_QUERY_LIMIT: u32 = 100;
pub(crate) const DEFAULT_COMPOUND_LIMIT: u32 = 30;
pub(crate) const MAX_COMPOUND_LIMIT: u32 = 64;
/// Cosmos SDK allows at most 7 unbonding entries per (delegator, validator) pair.
/// The contract is the sole delegator, so it tracks in-flight entries per validator
/// and refuses to process a batch that would exceed this.
pub(crate) const MAX_UNBONDING_ENTRIES_PER_VALIDATOR: u32 = 7;
/// Folded reward lump (`RestakeRewards`) is recognized into the exchange rate
/// *linearly* over this window rather than instantly, so the rate never jumps at a
/// fold — neutralizing the just-in-time reward sandwich (xERC4626 / Yearn
/// locked-profit pattern). This value is the sandwich-resistance ⟷
/// compounding-frequency knob: `RestakeRewards` is rejected until the window
/// elapses (rewards sit in the vault until then), while the window only needs to
/// exceed a flash/few-block round-trip to defeat the sandwich — so a shorter value
/// (minutes–hours) tightens compounding while keeping the protection. Slashing is
/// NOT vested — `Reconcile` lowers the rate immediately. A constant, so changing it takes a
/// code migration.
pub(crate) const REWARD_VESTING_SECONDS: u64 = 24 * 60 * 60;

// tokenfactory message type URLs. The Cosmos Hub x/tokenfactory module (live since
// Gaia v26) keeps the Osmosis-origin `osmosis.tokenfactory.v1beta1` proto package.
// A denom created via a CosmWasm contract makes the contract the denom admin, so
// mint/burn route through the contract. (Native staking and distribution actions
// use typed `StakingMsg`/`DistributionMsg`; only these have no typed equivalent.)
pub(crate) const TYPE_URL_CREATE_DENOM: &str = "/osmosis.tokenfactory.v1beta1.MsgCreateDenom";
pub(crate) const TYPE_URL_MINT: &str = "/osmosis.tokenfactory.v1beta1.MsgMint";
pub(crate) const TYPE_URL_BURN: &str = "/osmosis.tokenfactory.v1beta1.MsgBurn";

/// Bank display metadata for the receipt denom, set at instantiate.
///
/// Without it the denom ships with `symbol`, `display` and `name` all defaulting to
/// the full `factory/<contract>/<subdenom>` string, and every wallet and explorer
/// shows a holder raw integer micro-units against a 70-character identifier. The
/// denom admin is the *contract*, and tokenfactory only accepts this message from
/// the admin, so no human can correct it afterwards — a contract that does not emit
/// this at birth can only be fixed by a migration.
pub(crate) const TYPE_URL_SET_DENOM_METADATA: &str =
    "/osmosis.tokenfactory.v1beta1.MsgSetDenomMetadata";

/// Decimal places between the receipt's base unit and its display unit.
///
/// **Not a free parameter.** The receipt is minted in the same precision as the
/// ATOM backing it — `Stake` mints against `uatom` one-for-one at an exchange rate
/// of 1.0 — so the base unit is a *micro* unit and the display exponent must be the
/// 6 that `uatom` itself uses. Any other value would render every balance wrong by
/// a power of ten while leaving the contract's arithmetic untouched.
pub(crate) const RECEIPT_EXPONENT: u32 = 6;

/// Response type URL for a native `StakingMsg::Undelegate`. CosmWasm 2.0 surfaces
/// the SDK's protobuf message responses in `SubMsgResponse::msg_responses`, which
/// is how `ProcessUnbondBatch` learns the chain's real unbonding completion time
/// instead of predicting it. (Emitting the message stays typed; only the
/// *response* is decoded here.)
pub(crate) const TYPE_URL_UNDELEGATE_RESPONSE: &str =
    "/cosmos.staking.v1beta1.MsgUndelegateResponse";
