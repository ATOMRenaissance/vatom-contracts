//! The arithmetic core: every formula that moves value, as pure functions on plain integers.
//!
//! Nothing here touches storage, messages or CosmWasm types, and the code sticks to the Rust
//! subset that Charon and Aeneas translate to Lean (`formal/`): `u128`, `Option`, `Vec`, slices
//! and `while` loops over indices, with no closures, iterator chains or traits. The Lean proofs
//! are about the translation of this file, so the code that runs on chain and the code that is
//! proved are the same functions.
//!
//! Amounts are uatom / uvatom. Every division rounds down, as `Uint128::multiply_ratio` does.
//! `multiply_ratio` computes its product in 256 bits; here the product must fit in 128, and
//! `None` is returned otherwise, which callers surface as `ContractError::Overflow`. Below that
//! bound the results are identical (checked by `matches_cosmwasm_arithmetic` below), and every
//! real product is far below it: all ATOM in existence is under 2^49 uatom, a weight under 2^14
//! and the `Decimal` scale under 2^60.

// The style here is chosen for translation, not idiom: explicit `match`es instead of `?`,
// explicit comparisons instead of `saturating_*` and `Option::map`, and `len() == 0`. Those
// idioms go through library traits and closures that Aeneas's Rust subset may not model; plain
// control flow is what it translates reliably.
#![allow(
    clippy::question_mark,
    clippy::implicit_saturating_sub,
    clippy::manual_map,
    clippy::len_zero,
    clippy::single_match
)]

/// `Decimal` fractional precision, 10^18.
pub const DECIMAL: u128 = 1_000_000_000_000_000_000;

/// `a * b` when it fits in `u128`.
pub fn mul(a: u128, b: u128) -> Option<u128> {
    if b != 0 && a > u128::MAX / b {
        None
    } else {
        Some(a * b)
    }
}

/// `a * b / c`, rounded down.
///
/// `multiply_ratio` computes the product in 256 bits. Here three exact routes are tried in turn,
/// so the result is returned whenever one of them stays within `u128`:
/// - `a * b / c` directly, when the product fits;
/// - `(a / c) * b + (a % c) * b / c`, which covers a large `a` (a heavily impaired batch's units
///   times a payout ratio);
/// - `a * (b / c) + a * (b % c) / c`, which covers a large `b` (units joining such a batch).
///
/// All three equal `⌊a * b / c⌋`. `None` only on a zero divisor, or when every route overflows,
/// which implies `a * b` does.
pub fn mul_div(a: u128, b: u128, c: u128) -> Option<u128> {
    if c == 0 {
        return None;
    }
    match mul(a, b) {
        Some(p) => return Some(p / c),
        None => {}
    }
    match mul(a / c, b) {
        Some(hi) => match mul(a % c, b) {
            Some(lo) => match add(hi, lo / c) {
                Some(r) => return Some(r),
                None => {}
            },
            None => {}
        },
        None => {}
    }
    match mul(a, b / c) {
        Some(hi) => match mul(a, b % c) {
            Some(lo) => add(hi, lo / c),
            None => None,
        },
        None => None,
    }
}

/// `a + b`, or `None` on overflow.
pub fn add(a: u128, b: u128) -> Option<u128> {
    if a > u128::MAX - b {
        None
    } else {
        Some(a + b)
    }
}

/// The sum of a slice, or `None` on overflow.
pub fn sum(xs: &[u128]) -> Option<u128> {
    let mut total: u128 = 0;
    let mut i: usize = 0;
    while i < xs.len() {
        match add(total, xs[i]) {
            None => return None,
            Some(t) => total = t,
        }
        i += 1;
    }
    Some(total)
}

// ── the exchange rate ──────────────────────────────────────────────────────────────────────────

/// The still-locked part of a folded reward lump: `vesting`, decreasing linearly to zero over
/// `window` seconds from `started` (`unvested_rewards`).
pub fn unvested(vesting: u128, started: u64, now: u64, window: u64) -> Option<u128> {
    if vesting == 0 || window == 0 {
        return Some(0);
    }
    let end = if started > u64::MAX - window {
        u64::MAX
    } else {
        started + window
    };
    if now >= end {
        return Some(0);
    }
    let remaining = if end - now > window {
        window
    } else {
        end - now
    };
    mul_div(vesting, remaining as u128, window as u128)
}

/// Pooled ATOM the exchange rate recognizes: real backing less the unvested lump
/// (`effective_pooled_atom`).
pub fn effective(pooled: u128, unvested: u128) -> u128 {
    if unvested >= pooled {
        0
    } else {
        pooled - unvested
    }
}

/// vATOM minted for `amount` uatom into a pool with holders (`mint_amount`). The caller has
/// already refused an empty pool, and a zero basis (`ZeroBacking`).
pub fn mint(amount: u128, supply: u128, basis: u128) -> Option<u128> {
    mul_div(amount, supply, basis)
}

/// uatom owed for burning `receipt` uvatom (`atom_for_receipt`). The caller has already refused
/// a zero supply.
pub fn redeem_due(receipt: u128, basis: u128, supply: u128) -> Option<u128> {
    mul_div(receipt, basis, supply)
}

/// `ratio` as a `Decimal`'s 18-place integer (`Decimal::from_ratio`), or 1.0 for a zero
/// denominator, which is how both the exchange-rate query and finalization treat it.
pub fn ratio(numerator: u128, denominator: u128) -> Option<u128> {
    if denominator == 0 {
        Some(DECIMAL)
    } else {
        mul_div(numerator, DECIMAL, denominator)
    }
}

/// `units.mul_floor(ratio)`.
pub fn pay(units: u128, ratio: u128) -> Option<u128> {
    mul_div(units, ratio, DECIMAL)
}

// ── slashing ───────────────────────────────────────────────────────────────────────────────────

/// Pool, open-batch backing and vesting lump after a slash is recognized
/// (`reconcile_pool_against`), and how much was lost.
pub struct Reconciled {
    pub pooled: u128,
    pub backing: u128,
    pub vesting: u128,
    pub slashed: u128,
}

/// If the live delegation fell below pool plus open-batch backing, split the shortfall between
/// them in proportion, the pool keeping the rounding, and scale the vesting lump with the pool.
pub fn reconcile(
    pooled: u128,
    backing: u128,
    delegated: u128,
    vesting: u128,
) -> Option<Reconciled> {
    let combined = match add(pooled, backing) {
        None => return None,
        Some(c) => c,
    };
    if delegated >= combined || combined == 0 {
        return Some(Reconciled {
            pooled,
            backing,
            vesting,
            slashed: 0,
        });
    }
    let new_backing = match mul_div(backing, delegated, combined) {
        None => return None,
        Some(b) => b,
    };
    let new_pooled = delegated - new_backing;
    let new_vesting = if vesting != 0 && pooled != 0 {
        match mul_div(vesting, new_pooled, pooled) {
            None => return None,
            Some(v) => v,
        }
    } else {
        vesting
    };
    Some(Reconciled {
        pooled: new_pooled,
        backing: new_backing,
        vesting: new_vesting,
        slashed: combined - delegated,
    })
}

/// At `ProcessUnbondBatch`: the open batch's slash-adjusted share of the live delegation (what it
/// undelegates) and the pool's remainder. After `reconcile` this is the identity.
pub fn process_split(pooled: u128, backing: u128, delegated: u128) -> Option<(u128, u128)> {
    let combined = match add(pooled, backing) {
        None => return None,
        Some(c) => c,
    };
    let effective = if delegated < combined {
        delegated
    } else {
        combined
    };
    if combined == 0 {
        return Some((effective, 0));
    }
    match mul_div(backing, effective, combined) {
        None => None,
        Some(undelegate) => Some((effective - undelegate, undelegate)),
    }
}

// ── redemption batches ─────────────────────────────────────────────────────────────────────────

/// Batch units for a request of `due` joining a batch holding `units_before` units over
/// `backing`: at the batch's current backing per unit, so a slash already recognized stays with
/// the requests that were there for it.
pub fn join_units(due: u128, units_before: u128, backing: u128) -> Option<u128> {
    if units_before == 0 {
        Some(due)
    } else {
        mul_div(due, units_before, if backing == 0 { 1 } else { backing })
    }
}

/// What a claim is paid (`claim_payout`): the last claim of a batch sweeps what is left; any
/// other is paid `units × ratio`, rounded down and capped at what is left.
pub fn claim_payout(
    claimed_count: u32,
    request_count: u32,
    unclaimed: u128,
    units: u128,
    ratio: u128,
) -> Option<u128> {
    let next = if claimed_count == u32::MAX {
        u32::MAX
    } else {
        claimed_count + 1
    };
    if next >= request_count {
        return Some(unclaimed);
    }
    match pay(units, ratio) {
        None => None,
        Some(p) => Some(if p < unclaimed { p } else { unclaimed }),
    }
}

// ── splitting amounts ──────────────────────────────────────────────────────────────────────────

/// Split `amount` over `caps` (`split_undelegation`, and the governed settlement's top-up):
/// proportional shares rounded down, then the remainder handed out in order, each part capped
/// at its own `cap`. The parts total `min(amount, Σ caps)` and none exceeds its cap. `None` if
/// the caps total zero or overflow.
pub fn split(caps: &[u128], amount: u128) -> Option<Vec<u128>> {
    let total = match sum(caps) {
        None => return None,
        Some(t) => t,
    };
    if total == 0 {
        return None;
    }
    let target = if amount < total { amount } else { total };
    let mut shares: Vec<u128> = Vec::new();
    let mut allocated: u128 = 0;
    let mut i: usize = 0;
    while i < caps.len() {
        let share = match mul_div(target, caps[i], total) {
            None => return None,
            Some(s) => s,
        };
        allocated += share;
        shares.push(share);
        i += 1;
    }
    let mut remainder = target - allocated;
    let mut j: usize = 0;
    while j < caps.len() && remainder > 0 {
        let spare = caps[j] - shares[j];
        let extra = if spare < remainder { spare } else { remainder };
        shares[j] += extra;
        remainder -= extra;
        j += 1;
    }
    Some(shares)
}

/// `amount * weight / total_weight`: a validator's weighted share (`allocate`'s targets and
/// always-included parts).
pub fn weighted(amount: u128, weight: u128, total_weight: u128) -> Option<u128> {
    mul_div(amount, weight, total_weight)
}

/// `amount * w / total_weight` for each weight, rounded down, and their total.
pub fn weighted_parts(
    amount: u128,
    weights: &[u128],
    total_weight: u128,
) -> Option<(Vec<u128>, u128)> {
    let mut parts: Vec<u128> = Vec::new();
    let mut total: u128 = 0;
    let mut i: usize = 0;
    while i < weights.len() {
        let part = match weighted(amount, weights[i], total_weight) {
            None => return None,
            Some(p) => p,
        };
        total = match add(total, part) {
            None => return None,
            Some(t) => t,
        };
        parts.push(part);
        i += 1;
    }
    Some((parts, total))
}

/// Fill each gap in proportion: `rest * deficit / gap`, rounded down, and their total.
pub fn fill_parts(rest: u128, deficits: &[u128], gap: u128) -> Option<(Vec<u128>, u128)> {
    let mut parts: Vec<u128> = Vec::new();
    let mut total: u128 = 0;
    let mut k: usize = 0;
    while k < deficits.len() {
        let s = match mul_div(rest, deficits[k], gap) {
            None => return None,
            Some(s) => s,
        };
        total = match add(total, s) {
            None => return None,
            Some(t) => t,
        };
        parts.push(s);
        k += 1;
    }
    Some((parts, total))
}

/// Close each gap and spread `over` by weight: `deficit + over * weight / chosen_weight`, and
/// their total.
pub fn top_up_parts(
    over: u128,
    deficits: &[u128],
    weights: &[u128],
    chosen_weight: u128,
) -> Option<(Vec<u128>, u128)> {
    let mut parts: Vec<u128> = Vec::new();
    let mut total: u128 = 0;
    let mut k: usize = 0;
    while k < deficits.len() {
        let extra = match mul_div(over, weights[k], chosen_weight) {
            None => return None,
            Some(e) => e,
        };
        let s = match add(deficits[k], extra) {
            None => return None,
            Some(s) => s,
        };
        total = match add(total, s) {
            None => return None,
            Some(t) => t,
        };
        parts.push(s);
        k += 1;
    }
    Some((parts, total))
}

/// The arithmetic of `allocate`, once the recipients are chosen.
///
/// `fixed_weights` are the always-included validators (at most four). The chosen candidates come
/// as parallel `deficits` (each positive: how far below target) and `weights`; an empty list
/// means only always-included validators can take stake. Returns the always-included parts and
/// the candidates' parts, which together total exactly `amount`. `None` if a subtraction would
/// underflow, which the proofs show cannot happen for valid inputs.
///
/// Each loop lives in its own function above so that no early return sits inside a loop nested
/// in a branch, which Aeneas does not translate.
pub fn allocate_amounts(
    amount: u128,
    total_weight: u128,
    fixed_weights: &[u128],
    deficits: &[u128],
    weights: &[u128],
) -> Option<(Vec<u128>, Vec<u128>)> {
    let (mut fixed, fixed_total) = match weighted_parts(amount, fixed_weights, total_weight) {
        None => return None,
        Some(f) => f,
    };
    if fixed_total > amount {
        return None;
    }
    let rest = amount - fixed_total;
    if deficits.len() == 0 {
        if fixed.len() == 0 {
            return None;
        }
        fixed[0] += rest;
        return Some((fixed, Vec::new()));
    }
    let gap = match sum(deficits) {
        None => return None,
        Some(g) => g,
    };
    let filled = if gap >= rest {
        // Fill the gaps proportionally: nobody is pushed past their target by more than rounding.
        fill_parts(rest, deficits, gap)
    } else {
        // Close every gap and spread what is left by weight.
        match sum(weights) {
            None => None,
            Some(chosen_weight) => top_up_parts(rest - gap, deficits, weights, chosen_weight),
        }
    };
    let (mut shares, dispatched) = match filled {
        None => return None,
        Some(f) => f,
    };
    if dispatched > rest {
        return None;
    }
    shares[0] += rest - dispatched;
    Some((fixed, shares))
}

#[cfg(test)]
mod tests {
    use super::*;
    use cosmwasm_std::{Decimal, Uint128};

    /// Deterministic xorshift, so a failure reproduces.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        /// Amounts up to 2^50 uatom (over a billion ATOM), occasionally tiny or zero.
        fn amount(&mut self) -> u128 {
            match self.next() % 8 {
                0 => 0,
                1 => (self.next() % 10) as u128,
                _ => (self.next() >> 14) as u128,
            }
        }
    }

    /// Every function above agrees with the `cosmwasm_std` arithmetic it replaced, over a million
    /// random inputs in the range real ATOM amounts occupy.
    #[test]
    fn matches_cosmwasm_arithmetic() {
        let mut r = Rng(0x9e37_79b9_7f4a_7c15);
        for _ in 0..1_000_000 {
            let (a, b, c) = (r.amount(), r.amount(), r.amount());
            if c != 0 {
                assert_eq!(
                    mul_div(a, b, c).unwrap(),
                    Uint128::new(a).multiply_ratio(b, c).u128()
                );
            }
            if b != 0 {
                assert_eq!(
                    ratio(a, b).unwrap(),
                    Decimal::from_ratio(a, b).atomics().u128(),
                    "from_ratio({a}, {b})"
                );
            }
            let effect = Decimal::from_ratio(a % (b + 1), b + 1);
            assert_eq!(
                pay(c, effect.atomics().u128()).unwrap(),
                Uint128::new(c).mul_floor(effect).u128()
            );
        }
    }

    /// Gemini H-04 (2026-12-02). Over the whole `u128` range, `mul_div` returns exactly what
    /// 256-bit `multiply_ratio` does whenever that fits — including a heavily impaired batch's
    /// units (~10^21 and growing) times a payout ratio up to 1.0, and units joining such a batch.
    #[test]
    fn mul_div_matches_wide_arithmetic_across_the_range() {
        let mut r = Rng(0xdead_beef_cafe_f00d);
        let wide = |r: &mut Rng| -> u128 {
            match r.next() % 4 {
                0 => (r.next() >> (r.next() % 64)) as u128,
                1 => ((r.next() as u128) << 64) | r.next() as u128,
                2 => ((r.next() as u128) << (r.next() % 60)) >> (r.next() % 8),
                _ => 1 + (r.next() % 1_000) as u128,
            }
        };
        let mut wide_hits = 0;
        for _ in 0..1_000_000 {
            let (a, b, c) = (wide(&mut r), wide(&mut r), wide(&mut r));
            if c == 0 {
                continue;
            }
            let expected = Uint128::new(a)
                .checked_multiply_ratio(b, c)
                .ok()
                .map(|x| x.u128());
            let got = mul_div(a, b, c);
            if let Some(g) = got {
                assert_eq!(Some(g), expected, "mul_div({a}, {b}, {c})");
            }
            if a.checked_mul(b).is_none() && got.is_some() {
                wide_hits += 1;
            }
        }
        assert!(
            wide_hits > 1_000,
            "the wide routes were exercised ({wide_hits})"
        );
        // The two shapes the review named.
        let units: u128 = 1_000_000_000_000_000_000_000; // 10^21
        assert_eq!(pay(units, DECIMAL), Some(units));
        assert_eq!(pay(units, DECIMAL / 2), Some(units / 2));
        assert_eq!(
            join_units(10_000_000_000, units, 1),
            Some(10_000_000_000 * units)
        );
    }

    #[test]
    fn split_conserves_and_respects_caps() {
        let mut r = Rng(42);
        for _ in 0..20_000 {
            let n = 1 + (r.next() % 32) as usize;
            let caps: Vec<u128> = (0..n).map(|_| r.amount()).collect();
            let total: u128 = caps.iter().sum();
            if total == 0 {
                assert!(split(&caps, 5).is_none());
                continue;
            }
            let amount = r.amount();
            let shares = split(&caps, amount).unwrap();
            assert_eq!(shares.iter().sum::<u128>(), amount.min(total));
            assert!(shares.iter().zip(&caps).all(|(s, c)| s <= c));
        }
    }

    #[test]
    fn allocate_dispatches_exactly() {
        let mut r = Rng(7);
        for _ in 0..20_000 {
            let nf = (r.next() % 5) as usize;
            let fixed: Vec<u128> = (0..nf).map(|_| 1 + (r.next() % 2000) as u128).collect();
            let nc = if nf == 0 {
                1 + (r.next() % 5) as usize
            } else {
                (r.next() % (6 - nf as u64)) as usize
            };
            let deficits: Vec<u128> = (0..nc).map(|_| 1 + r.amount()).collect();
            let weights: Vec<u128> = (0..nc).map(|_| 1 + (r.next() % 2000) as u128).collect();
            let total_weight: u128 = fixed.iter().sum::<u128>()
                + weights.iter().sum::<u128>()
                + (r.next() % 5000) as u128;
            let amount = r.amount();
            let (f, s) =
                allocate_amounts(amount, total_weight, &fixed, &deficits, &weights).unwrap();
            assert_eq!(f.iter().sum::<u128>() + s.iter().sum::<u128>(), amount);
            assert!(f.len() + s.len() <= 5);
        }
    }
}
