//! Hub-local message layer. Native staking and distribution actions use typed
//! `StakingMsg`/`DistributionMsg`; only tokenfactory (mint/burn/create-denom) has
//! no typed CosmWasm equivalent and is emitted as `CosmosMsg::Any` with
//! protobuf-encoded payloads against the constant type URLs in [`crate::consts`].

use cosmwasm_std::{
    AnyMsg, Binary, Coin, CosmosMsg, DistributionMsg, MsgResponse, StakingMsg, StdError, Uint128,
};
use prost::Message;

use crate::consts::*;
use crate::error::ContractError;

fn any_msg(type_url: &str, msg: impl Message) -> Result<CosmosMsg, ContractError> {
    let mut value = Vec::with_capacity(msg.encoded_len());
    msg.encode(&mut value)
        .map_err(|_| StdError::generic_err("failed to encode protobuf"))?;
    Ok(CosmosMsg::Any(AnyMsg {
        type_url: type_url.to_owned(),
        value: Binary::from(value),
    }))
}

pub(crate) fn delegate_msg(validator: &str, amount: Coin) -> CosmosMsg {
    CosmosMsg::Staking(StakingMsg::Delegate {
        validator: validator.to_owned(),
        amount,
    })
}

pub(crate) fn undelegate_msg(validator: &str, amount: Coin) -> CosmosMsg {
    CosmosMsg::Staking(StakingMsg::Undelegate {
        validator: validator.to_owned(),
        amount,
    })
}

/// What the chain reported about an undelegation's completion, read out of the
/// submessage reply's `msg_responses`.
///
/// The cases are deliberately distinguished rather than collapsed into an error. If a
/// missing completion time were an error, any chain that stopped reporting one would revert
/// `ProcessUnbondBatch` forever, and because a redeemer's `vATOM` is burned at `Redeem` time
/// and only a processed batch can be finalized or claimed, that would strand their funds with
/// no admin route out.
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum UndelegateCompletion {
    /// The chain reported an explicit completion time, kept as two whole-second bounds
    /// because the two places it is used need opposite rounding.
    At {
        /// The instant rounded **down**: the earliest second in which this entry's ATOM can
        /// be in the bank. Used as an arrival lower bound (`first_arrival_at`), where
        /// rounding up would fail open — with completion at `T.2`, a block at `T.5` delivers
        /// it, and a following block still inside second `T` would read "not yet arrived".
        arrival: u64,
        /// The instant rounded **up**: no earlier second can count as fully matured. Used for
        /// `claimable_at`, where rounding down would fail open the other way.
        maturity: u64,
    },
    /// No usable completion time: no `MsgUndelegateResponse` came back, it would not decode,
    /// or it decoded to a timestamp that cannot be believed (absent, non-positive seconds, or
    /// nanos outside protobuf's range). Maturity has to be forecast, and the batch is flagged
    /// so only the governed finalize path will touch it.
    ///
    /// An absent or zero completion time lands here too. It must not be read
    /// as "the stake was released at once, so it is here now": that would
    /// record the current block as a *factual* arrival with
    /// `forecast_maturity` false, and the permissionless finalize would then
    /// read an empty bank one height later and settle the whole batch at a
    /// 100% haircut, irreversibly. An absent timestamp is not evidence of
    /// arrival.
    ///
    /// Nothing is lost by this. On cosmos-sdk v0.53 `Keeper.Undelegate`
    /// always creates a timed unbonding entry and the handler always returns
    /// its completion time, whatever the validator's bond status (verified
    /// on Gaia v27), so an immediate release does not occur on the target
    /// chain.
    Unreported,
}

/// Classify the completion time for a `StakingMsg::Undelegate` reply.
///
/// Never returns an error: every outcome is representable, and the caller decides
/// what each one means for the batch.
pub(crate) fn undelegate_completion(responses: &[MsgResponse]) -> UndelegateCompletion {
    let Some(raw) = responses
        .iter()
        .find(|response| response.type_url == TYPE_URL_UNDELEGATE_RESPONSE)
    else {
        return UndelegateCompletion::Unreported;
    };
    let Ok(decoded) = MsgUndelegateResponse::decode(raw.value.as_slice()) else {
        return UndelegateCompletion::Unreported;
    };
    match decoded.completion_time {
        // `nanos` must be in protobuf's documented range, or this is not a Timestamp we can
        // reason about — and the ceil below would be meaningless.
        Some(stamp) if stamp.seconds > 0 && (0..1_000_000_000).contains(&stamp.nanos) => {
            match u64::try_from(stamp.seconds) {
                Ok(seconds) => {
                    // Maturity rounds **up**. Truncating `12.745` to `12` records a maturity a
                    // fraction of a second *before* the staking module's real completion instant,
                    // and every downstream guard compares against this value. With truncation the
                    // chain can pass `block.time >= claimable_at` in a block whose end-of-block
                    // work will not yet release the entry, which defeats the arrival-observation
                    // rule in `unbond.rs` (that rule assumes observing maturity implies the
                    // delivery happens in *that* block's end-of-block work).
                    //
                    // The same instant is also an *arrival* lower bound, and for that the
                    // rounding must go the other way, so both are returned.
                    let maturity = if stamp.nanos > 0 {
                        seconds.saturating_add(1)
                    } else {
                        seconds
                    };
                    UndelegateCompletion::At {
                        arrival: seconds,
                        maturity,
                    }
                }
                Err(_) => UndelegateCompletion::Unreported,
            }
        }
        // Absent, zero, negative, or an out-of-range nanos component. Unknown, not immediate.
        _ => UndelegateCompletion::Unreported,
    }
}

/// Route the contract's staking-reward withdrawals to `withdraw_address` (the
/// rewards vault) so the contract's own bank only ever receives unbonded proceeds.
pub(crate) fn set_withdraw_address_msg(withdraw_address: &str) -> CosmosMsg {
    CosmosMsg::Distribution(DistributionMsg::SetWithdrawAddress {
        address: withdraw_address.to_owned(),
    })
}

/// Withdraw accrued staking rewards for one validator. With the withdraw-address
/// pointed at the vault, the rewards land there (segregated from claim funds).
pub(crate) fn withdraw_reward_msg(validator: &str) -> CosmosMsg {
    CosmosMsg::Distribution(DistributionMsg::WithdrawDelegatorReward {
        validator: validator.to_owned(),
    })
}

pub(crate) fn create_denom_msg(sender: &str, subdenom: &str) -> Result<CosmosMsg, ContractError> {
    any_msg(
        TYPE_URL_CREATE_DENOM,
        MsgCreateDenom {
            sender: sender.to_owned(),
            subdenom: subdenom.to_owned(),
        },
    )
}

/// Declare the receipt denom's display metadata, so wallets and explorers render
/// `12.5 vATOM` instead of `12500000 factory/cosmos1…/uvatom`.
///
/// Two denom units are required and their roles are not interchangeable: the `base`
/// unit is the string the chain actually moves (exponent 0), and the `display` unit
/// is what a human is shown (exponent 6). `display` must name one of the units in
/// the list, or the metadata is rejected.
pub(crate) fn set_denom_metadata_msg(
    sender: &str,
    base_denom: &str,
    symbol: &str,
    name: &str,
    description: &str,
) -> Result<CosmosMsg, ContractError> {
    any_msg(
        TYPE_URL_SET_DENOM_METADATA,
        MsgSetDenomMetadata {
            sender: sender.to_owned(),
            metadata: Some(Metadata {
                description: description.to_owned(),
                denom_units: vec![
                    DenomUnit {
                        denom: base_denom.to_owned(),
                        exponent: 0,
                        aliases: vec![],
                    },
                    DenomUnit {
                        denom: symbol.to_owned(),
                        exponent: RECEIPT_EXPONENT,
                        aliases: vec![],
                    },
                ],
                base: base_denom.to_owned(),
                display: symbol.to_owned(),
                name: name.to_owned(),
                symbol: symbol.to_owned(),
                uri: String::new(),
                uri_hash: String::new(),
            }),
        },
    )
}

pub(crate) fn mint_msg(
    sender: &str,
    denom: &str,
    amount: Uint128,
    mint_to_address: &str,
) -> Result<CosmosMsg, ContractError> {
    any_msg(
        TYPE_URL_MINT,
        MsgMint {
            sender: sender.to_owned(),
            amount: Some(ProtoCoin::from_coin(denom, amount)),
            mint_to_address: mint_to_address.to_owned(),
        },
    )
}

/// Burn receipt tokens the contract itself holds (a redeemer's `vATOM` arrives as
/// funds before the handler runs, so the contract is the holder).
///
/// `burn_from_address` is left **empty on purpose**, and this is load-bearing on
/// the Hub. x/tokenfactory's `Burn` handler reads:
///
/// ```text
/// if msg.BurnFromAddress == "" {
///     msg.BurnFromAddress = msg.Sender          // self-burn, always allowed
/// } else if !IsCapabilityEnabled(caps, EnableBurnFrom) {
///     return ErrCapabilityNotEnabled
/// }
/// ```
///
/// so naming the address explicitly takes the gated branch **even when it
/// equals the sender**, and Gaia does not enable `enable_burn_from`. Passing it
/// would make every `Redeem` fail on chain with "this capability is not enabled
/// on chain". Empty means the chain substitutes the sender — identical
/// semantics, no capability required. (`Mint` has no equivalent gate on
/// `mint_to_address`.)
pub(crate) fn burn_msg(
    sender: &str,
    denom: &str,
    amount: Uint128,
) -> Result<CosmosMsg, ContractError> {
    any_msg(
        TYPE_URL_BURN,
        MsgBurn {
            sender: sender.to_owned(),
            amount: Some(ProtoCoin::from_coin(denom, amount)),
            burn_from_address: String::new(),
        },
    )
}

/// `/cosmos.staking.v1beta1.MsgUndelegateResponse`. Only field 1 is modeled;
/// later SDK versions add `amount` (field 2), which prost skips as an unknown
/// field, and which this contract does not rely on (the finalize balance read is
/// the authority on how much actually arrived).
#[derive(Clone, PartialEq, Message)]
pub(crate) struct MsgUndelegateResponse {
    #[prost(message, optional, tag = "1")]
    pub completion_time: Option<ProtoTimestamp>,
}

/// `google.protobuf.Timestamp`.
#[derive(Clone, PartialEq, Message)]
pub(crate) struct ProtoTimestamp {
    #[prost(int64, tag = "1")]
    pub seconds: i64,
    #[prost(int32, tag = "2")]
    pub nanos: i32,
}

#[derive(Clone, PartialEq, Message)]
pub(crate) struct ProtoCoin {
    #[prost(string, tag = "1")]
    pub denom: String,
    #[prost(string, tag = "2")]
    pub amount: String,
}

impl ProtoCoin {
    pub(crate) fn from_coin(denom: &str, amount: Uint128) -> Self {
        Self {
            denom: denom.to_owned(),
            amount: amount.to_string(),
        }
    }
}

#[derive(Clone, PartialEq, Message)]
pub(crate) struct MsgCreateDenom {
    #[prost(string, tag = "1")]
    pub sender: String,
    #[prost(string, tag = "2")]
    pub subdenom: String,
}

/// `cosmos.bank.v1beta1.DenomUnit`.
#[derive(Clone, PartialEq, Message)]
pub(crate) struct DenomUnit {
    #[prost(string, tag = "1")]
    pub denom: String,
    #[prost(uint32, tag = "2")]
    pub exponent: u32,
    #[prost(string, repeated, tag = "3")]
    pub aliases: Vec<String>,
}

/// `cosmos.bank.v1beta1.Metadata`. All eight fields are modeled even though `uri`
/// and `uri_hash` are left empty: prost encodes empty strings as absent, so naming
/// them costs nothing on the wire and keeps the struct honest against the proto.
#[derive(Clone, PartialEq, Message)]
pub(crate) struct Metadata {
    #[prost(string, tag = "1")]
    pub description: String,
    #[prost(message, repeated, tag = "2")]
    pub denom_units: Vec<DenomUnit>,
    #[prost(string, tag = "3")]
    pub base: String,
    #[prost(string, tag = "4")]
    pub display: String,
    #[prost(string, tag = "5")]
    pub name: String,
    #[prost(string, tag = "6")]
    pub symbol: String,
    #[prost(string, tag = "7")]
    pub uri: String,
    #[prost(string, tag = "8")]
    pub uri_hash: String,
}

#[derive(Clone, PartialEq, Message)]
pub(crate) struct MsgSetDenomMetadata {
    #[prost(string, tag = "1")]
    pub sender: String,
    #[prost(message, optional, tag = "2")]
    pub metadata: Option<Metadata>,
}

#[derive(Clone, PartialEq, Message)]
pub(crate) struct MsgMint {
    #[prost(string, tag = "1")]
    pub sender: String,
    #[prost(message, optional, tag = "2")]
    pub amount: Option<ProtoCoin>,
    #[prost(string, tag = "3")]
    pub mint_to_address: String,
}

#[derive(Clone, PartialEq, Message)]
pub(crate) struct MsgBurn {
    #[prost(string, tag = "1")]
    pub sender: String,
    #[prost(message, optional, tag = "2")]
    pub amount: Option<ProtoCoin>,
    #[prost(string, tag = "3")]
    pub burn_from_address: String,
}

/// `cosmos.staking.v1beta1.QueryValidatorRequest`.
#[derive(Clone, PartialEq, Message)]
pub(crate) struct QueryValidatorRequest {
    #[prost(string, tag = "1")]
    pub validator_addr: String,
}

/// `cosmos.staking.v1beta1.QueryValidatorResponse`, decoding only what eligibility needs.
#[derive(Clone, PartialEq, Message)]
pub(crate) struct QueryValidatorResponse {
    #[prost(message, optional, tag = "1")]
    pub validator: Option<ValidatorStatus>,
}

/// The fields of `cosmos.staking.v1beta1.Validator` that decide whether it can take stake.
/// prost skips the rest of the message.
#[derive(Clone, PartialEq, Message)]
pub(crate) struct ValidatorStatus {
    #[prost(string, tag = "1")]
    pub operator_address: String,
    #[prost(bool, tag = "3")]
    pub jailed: bool,
    #[prost(int32, tag = "4")]
    pub status: i32,
}
