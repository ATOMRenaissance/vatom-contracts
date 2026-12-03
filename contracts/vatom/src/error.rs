//! Contract error type.

use cosmwasm_std::StdError;
use thiserror::Error;

#[derive(Error, Debug, PartialEq)]
pub enum ContractError {
    #[error("{0}")]
    Std(#[from] StdError),
    #[error("unauthorized")]
    Unauthorized,

    #[error("a deposit cap can only be lowered by a guardian: {requested} is not below {current}")]
    CapNotLowered { requested: String, current: String },

    #[error("a guardian may only remove validators, and {0} is not in the current set")]
    NotInValidatorSet(String),

    #[error(
        "new delegation is halted until an admin reviews the validator set a guardian reduced"
    )]
    DepositsHalted,

    #[error("redelegation destination {0} is not in the configured validator set")]
    RedelegateToUnconfigured(String),

    #[error("cannot redelegate to the same validator")]
    RedelegateToSelf,
    #[error("contract is paused")]
    Paused,
    #[error(
        "no configured validator is currently bonded and unjailed, so there is nowhere to delegate"
    )]
    NoEligibleValidator,
    #[error("zero amount")]
    ZeroAmount,
    #[error("no recognized backing for the outstanding supply; minting is refused in this state")]
    ZeroBacking,
    #[error("the pool holds {pooled} with no receipts outstanding, so it belongs to no one; minting 1:1 against it would hand it to this depositor. Refusing — this state should be unreachable and needs governance")]
    UnownedPool { pooled: String },
    #[error("no vATOM is outstanding, so a reward fold has no one to vest to; this balance belongs to holders who have exited and is disposed of to the community pool, either by SweepOrphanedRewards or automatically by the first stake of the next cohort")]
    NoSupplyToRestakeInto,
    #[error("a previous cohort is still winding down: {pending} of redemptions are unsettled. Deposits reopen once every former batch is finalized, so that its rewards cannot be inherited by this one")]
    CohortWindDownIncomplete { pending: String },
    #[error(
        "vATOM is outstanding, so the vault balance belongs to current holders; use RestakeRewards"
    )]
    SupplyOutstanding,
    #[error("a reward vesting window is still active; restake again once it has elapsed")]
    RewardVestingActive,
    #[error("stake amount is too small to mint any vATOM at the current exchange rate")]
    ZeroShares,
    #[error("the first deposit into an empty pool must exceed {minimum}, got {amount}; the first {minimum} of it is locked as receipt supply that is never minted to anyone, so the share price can never be inflated against a tiny supply")]
    FirstDepositTooSmall { amount: String, minimum: String },
    #[error("this message does not accept funds; only Stake and Redeem do")]
    NonPayable,
    #[error("slippage: this would produce {actual}, below the minimum of {minimum} you asked for")]
    SlippageExceeded { actual: String, minimum: String },
    #[error("this pool has {supply} of receipt supply outstanding but was created before v0.23.0, so it carries no locked supply and cannot be upgraded in place; deploy fresh and let holders move")]
    LivePoolWithoutLockedSupply { supply: String },
    #[error("{count} processed batches are not yet settled and their stored arrival times cannot be shown to use the 0.23.0 format; finalize them on the current code before upgrading")]
    LegacyBatchesUnsettled { count: usize },
    #[error("{0} is the pool's own denom; only other denoms can be swept to the community pool")]
    NotAForeignDenom(String),
    #[error("{0} is not a vault this contract was bound to before")]
    NotARetiredVault(String),
    #[error("expected exactly one coin with denom {0}")]
    InvalidFunds(String),
    #[error("validator weights must sum to 10000 basis points")]
    InvalidWeights,
    #[error("max_validators must be between 1 and {absolute}, got {max}")]
    InvalidMaxValidators { max: u32, absolute: u32 },
    #[error("{count} validators exceeds the configured max_validators of {max}")]
    TooManyValidators { count: usize, max: u32 },
    #[error("this set plus the validators still holding a live delegation would be {union}, above the hard ceiling of {absolute}; ProcessUnbondBatch iterates live delegations, so drain the outgoing validators before rotating further")]
    TooManyLiveValidators { union: usize, absolute: u32 },
    #[error("validator set is empty")]
    EmptyValidatorSet,
    #[error("protocol fee must be zero for this free-to-use contract")]
    NonZeroProtocolFee,
    #[error("invalid configuration: {0}")]
    InvalidConfig(String),
    #[error("insufficient pooled liquidity")]
    InsufficientLiquidity,
    #[error("insufficient vATOM sent")]
    InvalidReceiptFunds,
    #[error("withdrawal not found")]
    WithdrawalNotFound,
    #[error("withdrawal is not claimable yet")]
    WithdrawalNotMature,
    #[error("withdrawal already claimed")]
    WithdrawalClaimed,
    #[error("unbond batch not found")]
    UnbondBatchNotFound,
    #[error("unbond batch is empty")]
    UnbondBatchEmpty,
    #[error("unbond batch is not ready to process yet")]
    UnbondBatchNotReady,
    #[error("unbond batch has not been processed yet")]
    UnbondBatchNotProcessed,
    #[error("unbond batch slashing has already been finalized")]
    UnbondBatchAlreadyFinalized,
    #[error("unbond batch must be finalized before it can be claimed")]
    UnbondBatchNotFinalized,
    #[error("rewards vault is not configured; call SetRewardsVault before staking")]
    RewardsVaultNotSet,
    #[error(
        "the address is not an immutable rewards-vault (expected code id) owned by this contract"
    )]
    InvalidRewardsVault,
    #[error("another in-flight batch's unbonding has already completed, so the contract balance cannot be attributed to a single batch — use AdminFinalizeUnbondBatch")]
    MultipleMaturedBatches,
    #[error("batch {0} has a forecast (not chain-reported) maturity, so its balance cannot be attributed automatically — use AdminFinalizeUnbondBatch")]
    ForecastMaturityRequiresGovernance(u64),
    #[error("the requested credits total {requested} but only {available} is unreserved; a shortfall must be allocated across the batches, not absorbed by one")]
    AdminFinalizeExceedsAvailable {
        requested: String,
        available: String,
    },
    #[error("batch {batch_id} received {realized} of the {backing} it undelegated. A shortfall can be a slash during unbonding or a delivery that has not happened yet, and the balance cannot tell them apart, so it is settled only through AdminFinalizeUnbondBatch")]
    ShortfallRequiresGovernance {
        batch_id: u64,
        realized: String,
        backing: String,
    },
    #[error("batch {batch_id} has begun arriving but is not settleable until {ready_at}; its arrived amount is unknown until then, so no batch can be settled yet")]
    PartiallyArrivedBatchPending { batch_id: u64, ready_at: u64 },
    #[error("this call must settle every batch whose ATOM has arrived, together: expected batches [{expected}], got [{provided}]. Settling a subset would let one batch be credited out of another's proceeds")]
    FinalizationSetMismatch { expected: String, provided: String },
    #[error("batch {batch_id} has a forecast maturity and you are crediting {requested} of its {backing} backing; a forecast cannot distinguish a slash from ATOM that has not arrived yet. Re-run once it has landed, or set accept_shortfall to record the difference as a real loss — claims are then permanent")]
    ForecastBatchShortfallNotAccepted {
        batch_id: u64,
        requested: String,
        backing: String,
    },
    #[error("no batches supplied; an empty settlement is not a settlement")]
    NothingToFinalize,
    #[error("deposit would take the pool to {would_be}, above the {cap} cap")]
    DepositCapExceeded { would_be: String, cap: String },
    #[error("validator {0} is not in the chain's bonded validator set")]
    ValidatorNotBonded(String),
    #[error("validator {0} already has the maximum in-flight unbonding entries; process again after an earlier batch is finalized")]
    ValidatorUnbondingEntryLimit(String),
    #[error("slashing_effect must be in [0, 1]; a haircut never increases the payout")]
    InvalidSlashingEffect,
    #[error("cannot migrate from contract {0}")]
    CannotMigrate(String),
    #[error("stored version {version} is not three numeric components, so the downgrade and storage-compatibility checks cannot be evaluated; refusing to migrate rather than skipping them")]
    UnparseableVersion { version: String },
    #[error("cannot downgrade from version {from} to {to}")]
    CannotDowngrade { from: String, to: String },
    #[error("cannot migrate from version {from}; minimum supported is {min} (the plain-delegation rewrite is not storage-compatible with earlier LSM builds — deploy fresh)")]
    IncompatibleVersion { from: String, min: String },
    #[error("unexpected reply id {0}")]
    UnexpectedReply(u64),
    #[error("the contract holds {bank} but {reserve} is already reserved for finalized claims; it is insolvent against its own claim reserve, so settlement is refused rather than continuing against a normalized zero")]
    ClaimReserveInsolvent { bank: String, reserve: String },
    #[error("math overflow")]
    Overflow,
}
