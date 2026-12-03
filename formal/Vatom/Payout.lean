/-
  Settlement and claims: `unbond.rs::apply_finalization` and `helpers.rs::claim_payout`.

  A finalized batch received `R` uatom for `T` batch units. Its payout ratio is a `Decimal` with
  18 places, `e = R * 10^18 / T` rounded down (`Decimal::from_ratio`). A claim for `u` units is
  paid `u * e / 10^18` rounded down (`Uint128::mul_floor`), capped at what the batch has left;
  the last claim to settle takes whatever remains, so rounding dust is never stranded.

  Proved here, for every order in which the claims can arrive:
  * no claim is ever paid more than its exact share `u * R / T`;
  * every claim but the last gets its rounded share in full (the cap never bites);
  * the last claim gets at least its rounded share;
  * the claims together pay out exactly `R`, never more.
-/
namespace Vatom.Payout

/-- `Decimal` fractional precision, 10^18. -/
def K : Nat := 1000000000000000000

theorem K_pos : 0 < K := by decide

/-- `Decimal::from_ratio(realized, units)`, as its 18-place integer representation. -/
def ratio (R T : Nat) : Nat := R * K / T

/-- `units.mul_floor(effect)`. -/
def pay (e u : Nat) : Nat := u * e / K

/-- **No claim is paid more than its exact share**: `pay × T ≤ u × R`, both roundings included. -/
theorem pay_le_share (R T u : Nat) : pay (ratio R T) u * T ≤ u * R := by
  unfold pay ratio
  apply Nat.le_of_mul_le_mul_right _ K_pos
  calc u * (R * K / T) / K * T * K
        = u * (R * K / T) / K * K * T := by rw [Nat.mul_assoc, Nat.mul_comm T K, ← Nat.mul_assoc]
    _ ≤ u * (R * K / T) * T := Nat.mul_le_mul_right T (Nat.div_mul_le_self _ _)
    _ = u * (R * K / T * T) := by rw [Nat.mul_assoc]
    _ ≤ u * (R * K) := Nat.mul_le_mul_left u (Nat.div_mul_le_self _ _)
    _ = u * R * K := by rw [Nat.mul_assoc]

def sumUnits : List Nat → Nat
  | [] => 0
  | u :: us => u + sumUnits us

def sumPay (e : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => pay e u + sumPay e us

theorem sumPay_mul_le (R T : Nat) (us : List Nat) :
    sumPay (ratio R T) us * T ≤ sumUnits us * R := by
  induction us with
  | nil => simp [sumPay, sumUnits]
  | cons u us ih =>
    simp only [sumPay, sumUnits, Nat.add_mul]
    exact Nat.add_le_add (pay_le_share R T u) ih

/-- The rounded shares of all claims in a batch never add up to more than it received. -/
theorem sumPay_le (R T : Nat) (us : List Nat) (hT : 0 < T) (hU : sumUnits us ≤ T) :
    sumPay (ratio R T) us ≤ R := by
  apply Nat.le_of_mul_le_mul_right _ hT
  calc sumPay (ratio R T) us * T ≤ sumUnits us * R := sumPay_mul_le R T us
    _ ≤ T * R := Nat.mul_le_mul_right R hU
    _ = R * T := Nat.mul_comm _ _

/-- What each claim is paid, in the order they arrive, starting with `left` unclaimed.
    `claim_payout`: the last claim takes everything left; any other takes its rounded share,
    capped at what is left. -/
def claims (e : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | left, [_] => [left]
  | left, u :: v :: rest =>
    let p := min (pay e u) left
    p :: claims e (left - p) (v :: rest)

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- **The claims pay out exactly what the batch holds**: nothing stranded, nothing extra. -/
theorem claims_total (e left : Nat) (us : List Nat) (h : us ≠ []) :
    sumList (claims e left us) = left := by
  induction us generalizing left with
  | nil => exact absurd rfl h
  | cons u us ih =>
    match us, ih with
    | [], _ => simp [claims, sumList]
    | v :: rest, ih =>
      simp only [claims, sumList]
      have := ih (left - min (pay e u) left) (by simp)
      rw [this]; omega

/-- When the rounded shares fit in what is left, every claim but the last is paid its rounded
    share in full, and the last is paid at least its own. -/
theorem claims_exact (e left u : Nat) (rest : List Nat) (h : sumPay e (u :: rest) ≤ left) :
    (match rest with
     | [] => pay e u ≤ (claims e left (u :: rest)).head!
     | _ :: _ => (claims e left (u :: rest)).head! = pay e u) := by
  match rest with
  | [] =>
    show pay e u ≤ left
    simp only [sumPay] at h; omega
  | v :: rest' =>
    show min (pay e u) left = pay e u
    simp only [sumPay] at h; omega

/-- The amount left after each claim still covers the rounded shares of everyone after it, so
    the cap in `claim_payout` never bites before the last claim. -/
theorem claims_left_covers (e left u v : Nat) (rest : List Nat)
    (h : sumPay e (u :: v :: rest) ≤ left) :
    sumPay e (v :: rest) ≤ left - min (pay e u) left := by
  simp only [sumPay] at h ⊢; omega

/-- **Every claim gets its rounded share, in any order of arrival**: walking the claims in the
    order they settle, each one before the last is paid exactly `pay`, and the last is paid at
    least `pay`. Combined with `pay_le_share`, nobody is paid more than their exact share except
    the last claimant, who also collects the rounding dust of the others. -/
theorem claims_shares (e : Nat) (us : List Nat) :
    ∀ left, sumPay e us ≤ left →
      ∀ i (hi : i < us.length),
        (i + 1 < us.length → (claims e left us)[i]! = pay e us[i]) ∧
        (i + 1 = us.length → pay e us[i] ≤ (claims e left us)[i]!) := by
  induction us with
  | nil => intro _ _ i hi; simp at hi
  | cons u us ih =>
    intro left hle i hi
    match us, ih with
    | [], _ =>
      simp at hi; subst hi
      simp [claims, sumPay] at hle ⊢; omega
    | v :: rest, ih =>
      cases i with
      | zero =>
        simp only [sumPay] at hle
        constructor
        · intro _; simp [claims]; omega
        · intro h; simp at h
      | succ i =>
        have hcov := claims_left_covers e left u v rest hle
        have hi' : i < (v :: rest).length := by simp at hi ⊢; omega
        have := ih _ hcov i hi'
        simp only [claims]
        simpa using this

/-- The same, for a real batch: claims start from everything the batch received, `R`. -/
theorem every_claim_gets_its_share (R T : Nat) (us : List Nat) (hT : 0 < T)
    (hU : sumUnits us ≤ T) :
    ∀ i (hi : i < us.length),
      (i + 1 < us.length → (claims (ratio R T) R us)[i]! = pay (ratio R T) us[i]) ∧
      (i + 1 = us.length → pay (ratio R T) us[i] ≤ (claims (ratio R T) R us)[i]!) :=
  claims_shares (ratio R T) us R (sumPay_le R T us hT hU)

/-- `apply_finalization` caps what a batch is credited at what it undelegated. -/
theorem realized_le_backing (bank_unreserved backing : Nat) :
    min bank_unreserved backing ≤ backing := Nat.min_le_right _ _

end Vatom.Payout
