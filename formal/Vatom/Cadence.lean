/-
  The 7-entry bound: `unbond.rs::effective_batch_seconds` and `helpers.rs::validate_batch_window`.

  The Cosmos SDK allows at most 7 unbonding entries per (delegator, validator). The contract is the
  only delegator, and each processed batch creates at most one entry per validator, so it suffices
  that no 8 batches are ever unbonding at once.

  Batch `k` is processed at time `t k`; the next can only be processed `w` seconds later
  (`created_at + effective_batch_seconds`). Its entries complete one unbonding period `P` after it
  was processed. The window is

      w = max(unbond_batch_seconds, ceil(last_observed_unbonding_seconds / 7))

  where `unbond_batch_seconds ≥ ceil(unbonding_period_seconds / 7)` is enforced at instantiate.

  Scope. This is about the chain's entries, which expire `P` after processing. The
  contract's own counter, `UNBONDING_ENTRIES`, is released only when a batch is *finalized*, so a
  batch settled late (for example one waiting on governance with `ShortfallRequiresGovernance`)
  keeps its slots past expiry. That direction fails closed: `ProcessUnbondBatch` refuses with
  `ValidatorUnbondingEntryLimit` until settlement catches up, it never overruns the chain's limit.
  And a chain that lengthens `P` is caught one batch later, through
  `last_observed_unbonding_seconds`, not retroactively.
-/
namespace Vatom.Cadence

/-- `u64::div_ceil(7)`. -/
def ceil7 (p : Nat) : Nat := (p + 6) / 7

theorem ceil7_spec (p : Nat) : p ≤ 7 * ceil7 p := by
  unfold ceil7; omega

/-- `effective_batch_seconds`. -/
def window (configured observed : Nat) : Nat := max configured (ceil7 observed)

/-- The window spans a seventh of the real period whenever either the configuration was validated
    against a period at least as long (`validate_batch_window`), or the chain has demonstrated it
    (`last_observed_unbonding_seconds`). The second is what makes the bound survive a chain that
    lengthens its unbonding period after deployment: one batch later, the window adapts. -/
theorem window_covers (configured configuredPeriod observed P : Nat)
    (hcfg : ceil7 configuredPeriod ≤ configured)
    (hP : P ≤ configuredPeriod ∨ P ≤ observed) :
    P ≤ 7 * window configured observed := by
  unfold window
  have h1 := ceil7_spec configuredPeriod
  have h2 := ceil7_spec observed
  rcases hP with hP | hP <;> omega

/-- Processing times that respect the window. -/
def Spaced (t : Nat → Nat) (w : Nat) : Prop := ∀ k, t k + w ≤ t (k + 1)

theorem spaced_add (t : Nat → Nat) (w : Nat) (h : Spaced t w) (k n : Nat) :
    t k + n * w ≤ t (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h (k + n)
    rw [Nat.succ_mul, ← Nat.add_assoc k n 1]
    omega

theorem spaced_mono (t : Nat → Nat) (w : Nat) (h : Spaced t w) {a b : Nat} (hab : a ≤ b) :
    t a ≤ t b := by
  have := spaced_add t w h a (b - a)
  rw [Nat.add_sub_cancel' hab] at this
  omega

/-- Batch `k` still has entries unbonding at time `x`. -/
def Unbonding (t : Nat → Nat) (P k x : Nat) : Prop := t k ≤ x ∧ x < t k + P

/-- Two batches processed seven or more batches apart are never unbonding at the same time. -/
theorem apart (t : Nat → Nat) (w P : Nat) (h : Spaced t w) (hP : P ≤ 7 * w) {i j x : Nat}
    (hij : i + 7 ≤ j) (hi : Unbonding t P i x) (hj : Unbonding t P j x) : False := by
  have h7 := spaced_add t w h i 7
  have hm := spaced_mono t w h hij
  obtain ⟨_, hix⟩ := hi
  obtain ⟨hjx, _⟩ := hj
  rw [Nat.mul_comm] at hP
  omega

/-- **No 8 batches are ever unbonding at once**, so no validator ever has more than 7 unbonding
    entries from this contract, and `ProcessUnbondBatch` never hits the chain's limit. -/
theorem never_eight (t : Nat → Nat) (w P : Nat) (h : Spaced t w) (hP : P ≤ 7 * w) (x : Nat)
    (i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : Nat)
    (h₀ : i₀ < i₁) (h₁ : i₁ < i₂) (h₂ : i₂ < i₃) (h₃ : i₃ < i₄) (h₄ : i₄ < i₅) (h₅ : i₅ < i₆)
    (h₆ : i₆ < i₇) (u₀ : Unbonding t P i₀ x) (u₇ : Unbonding t P i₇ x) : False :=
  apart t w P h hP (by omega) u₀ u₇

end Vatom.Cadence
