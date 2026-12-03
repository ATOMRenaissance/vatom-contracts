/-
  Recognizing a slash: `helpers.rs::reconcile_pool_against`.

  The contract's live delegation `D` backs two things: the pool (`total_pooled_atom`, `P`) and the
  open unbond batch (`backing`, `B`). When a slash leaves `D < P + B`, the loss is split in
  proportion to the two:

      B' = B * D / (P + B)          (rounded down)
      P' = D - B'

  so the pool absorbs the rounding. This file proves that the books then balance exactly, that
  neither side ends up with more than it had, and that each side bears at least (the batch) or at
  most (the pool, by under one uatom) its proportional share of the loss.
-/
namespace Vatom.Slash

/-- The open batch's backing after a slash. -/
def backing' (P B D : Nat) : Nat := B * D / (P + B)

/-- The pool after a slash. -/
def pooled' (P B D : Nat) : Nat := D - backing' P B D

theorem backing'_le_delegated (P B D : Nat) : backing' P B D ≤ D :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm B D, Nat.mul_comm (P + B) D]; exact Nat.mul_le_mul_left D (Nat.le_add_left B P))

/-- **The books balance exactly afterwards**: pool plus batch backing equals the live
    delegation, so a second reconcile finds nothing to do. -/
theorem balances (P B D : Nat) : pooled' P B D + backing' P B D = D := by
  have := backing'_le_delegated P B D
  unfold pooled'; omega

/-- The exiting batch never gains from a slash. -/
theorem backing_le (P B D : Nat) (hD : D ≤ P + B) : backing' P B D ≤ B :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm (P + B) B]; exact Nat.mul_le_mul_left B hD)

/-- The pool never gains from a slash. -/
theorem pooled_le (P B D : Nat) (hD : D < P + B) : pooled' P B D ≤ P := by
  unfold pooled'
  by_cases hDP : D ≤ P
  · omega
  · -- The batch's new backing covers at least `D - P`, so the pool keeps at most `P`.
    have hx : D - P ≤ backing' P B D := by
      unfold backing'
      have hC : 0 < P + B := by omega
      rw [Nat.le_div_iff_mul_le hC]
      -- (D - P)(P + B) ≤ B * D, since D - P ≤ B and D = P + (D - P).
      have hxB : D - P ≤ B := by omega
      have hDeq : D = P + (D - P) := by omega
      calc (D - P) * (P + B) = (D - P) * P + (D - P) * B := Nat.mul_add _ _ _
        _ ≤ B * P + B * (D - P) := by
            apply Nat.add_le_add (Nat.mul_le_mul_right P hxB)
            rw [Nat.mul_comm]; exact Nat.le_refl _
        _ = B * D := by rw [← Nat.mul_add, ← hDeq]
    omega

/-- **The exiting batch bears at least its proportional share of the loss**:
    `B' / D ≤ B / (P + B)`, cross-multiplied. -/
theorem batch_share (P B D : Nat) : backing' P B D * (P + B) ≤ B * D :=
  Nat.div_mul_le_self _ _

/-- **Continuing holders bear at most their proportional share**: `P' / D ≥ P / (P + B)`,
    cross-multiplied. Together with `batch_share`, neither side can push its loss onto the
    other; the only discretion is which side keeps the rounding, and it is the pool. -/
theorem pool_share (P B D : Nat) : P * D ≤ pooled' P B D * (P + B) := by
  unfold pooled'
  have hb := batch_share P B D
  have hle := backing'_le_delegated P B D
  rw [Nat.sub_mul]
  -- P * D = D * (P + B) - B * D ≤ D * (P + B) - B' * (P + B)
  have : P * D = D * (P + B) - B * D := by
    rw [Nat.mul_add, Nat.mul_comm D P, Nat.mul_comm D B]; omega
  rw [this]
  exact Nat.sub_le_sub_left hb _

/-- The vesting lump is scaled with the pool (`vesting_rewards * P' / P`), so it can never
    exceed the new pool: the invariant `unvested ≤ pooled` of `Shares.lean` survives a slash. -/
theorem vesting_scaled_le (V P P' : Nat) (hV : V ≤ P) : V * P' / P ≤ P' := by
  rcases Nat.eq_zero_or_pos P with h | h
  · subst h; simp
  · apply Nat.div_le_of_le_mul
    calc V * P' ≤ P * P' := Nat.mul_le_mul_right P' hV
      _ = P * P' := rfl

end Vatom.Slash
