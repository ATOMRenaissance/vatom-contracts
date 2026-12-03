/-
  Bridges from the extracted code (`Funs.lean`, `Spec.lean`) to the hand-written model
  (`formal/Vatom`). Each theorem shows a function in `math.rs` computes exactly the model's
  function, then carries a model theorem over to the code.

  What does not bridge: the model's *sequence* theorems (`Vatom.run_rate`, `Vatom.run_locked`,
  `Vatom.Contract.conservation`, the 7-entry cadence) are about how the handlers update state, and
  the handlers are not extracted. Those remain model-level.
-/
import VatomMath.Spec
import Vatom
open Aeneas Aeneas.Std Result

namespace vatom.math

theorem decimal_eq_K : DECIMAL.val = Vatom.Payout.K := by simp [DECIMAL, Vatom.Payout.K]

/-- The code's payout for `u` units of a batch that received `R` for `T` units is the model's
    `Payout.pay (Payout.ratio R T) u`, both roundings included. A batch never receives more than
    its units (`realized ≤ backing ≤ units`), so the ratio is at most 1.0 and `pay` cannot
    overflow (`pay_live`). -/
theorem payout_matches_model (R T u : Std.U128) (hT : T.val ≠ 0) (hR : R.val < B64)
    (hRT : R.val ≤ T.val) :
    (do let e ← ratio R T
        match e with
        | none => ok none
        | some e => pay u e) ⦃ o => ∃ x : Std.U128, o = some x ∧
          x.val = Vatom.Payout.pay (Vatom.Payout.ratio R.val T.val) u.val ∧
          x.val * T.val ≤ u.val * R.val ⦄ := by
  have hK := decimal_eq_K
  have hfit : R.val * DECIMAL.val ≤ Std.U128.max := by
    apply mul_fits _ _ hR; rw [hK]; unfold B64 Vatom.Payout.K; norm_num
  step with ratio_spec as ⟨ e, he ⟩
  rcases e with _ | ev
  · exfalso; simp only at he; omega
  · simp only at he
    have hev : ev.val = R.val * DECIMAL.val / T.val := by
      rcases he with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hT
      · exact h
    have hle : ev.val ≤ DECIMAL.val := by
      rw [hev]; apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right _ hRT
    simp only
    step with pay_live u ev hle as ⟨ o, x, hox, hx ⟩
    subst hox
    have hm : x.val = Vatom.Payout.pay (Vatom.Payout.ratio R.val T.val) u.val := by
      rw [hx, hev, hK]; rfl
    -- The model's `pay_le_share`, for the code: no payout exceeds its exact share.
    exact ⟨x, rfl, hm, by rw [hm]; exact Vatom.Payout.pay_le_share _ _ _⟩

/-- `claim_payout` is one step of the model's claim sequence `Payout.claims`: the last claim takes
    what is left, any other its rounded share capped at what is left. So the model's batch-level
    theorems (`claims_total`: a batch pays out exactly what it received; `claims_shares`: in any
    order every claim gets its rounded share) describe the sequence of code payouts. -/
theorem claim_payout_is_a_claims_step (claimed request : Std.U32) (left units r : Std.U128)
    (hr : r.val ≤ DECIMAL.val) :
    claim_payout claimed request left units r ⦃ o => ∃ x : Std.U128, o = some x ∧
      (request.val ≤ claimed.val + 1 → x.val = left.val) ∧
      (claimed.val + 1 < request.val →
        x.val = min (Vatom.Payout.pay r.val units.val) left.val) ⦄ := by
  have hK := decimal_eq_K
  have hm32 : Std.U32.max = Std.U32.rMax := by rw [Std.U32.max_eq]; rfl
  unfold claim_payout
  split
  · rename_i hmax
    have hc : claimed.val = Std.U32.rMax := by scalar_tac
    simp only [bind_tc_ok, bind_ok]
    split
    · simp only [WP.spec_ok]
      exact ⟨left, rfl, fun _ => rfl, fun h => absurd h (by scalar_tac)⟩
    · exfalso; scalar_tac
  · step as ⟨ nx, hnx ⟩
    split
    · simp only [WP.spec_ok]
      exact ⟨left, rfl, fun _ => rfl, fun h => absurd h (by scalar_tac)⟩
    · step with pay_live units r hr as ⟨ o, pv, hopv, hpv ⟩
      subst hopv
      have hmodel : Vatom.Payout.pay r.val units.val = pv.val := by rw [hpv, hK]; rfl
      simp only
      split
      · have hlt : pv.val ≤ left.val := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨pv, rfl, fun h => absurd h (by scalar_tac), fun _ => by
          rw [hmodel, Nat.min_eq_left hlt]⟩
      · have hge : left.val ≤ pv.val := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨left, rfl, fun _ => rfl, fun _ => by rw [hmodel, Nat.min_eq_right hge]⟩

/-- `mint` is `Shares.lean`'s mint, so the model's `stake_rate_nondecreasing` holds of the code: a
    deposit never lowers the exchange rate for existing holders. -/
theorem mint_matches_model (a S E : Std.U128) (hE : E.val ≠ 0) (ha : a.val < B64) (hS : S.val < B64) :
    mint a S E ⦃ r => ∃ x : Std.U128, r = some x ∧ x.val = a.val * S.val / E.val ∧
      E.val * (S.val + x.val) ≤ (E.val + a.val) * S.val ⦄ := by
  step with mint_spec as ⟨ o, ho ⟩
  rcases o with _ | x
  · exfalso; simp only at ho
    have := mul_fits a.val S.val ha hS
    rcases ho with h | h <;> omega
  · simp only at ho
    obtain ⟨hx, _⟩ := ho
    exact ⟨x, rfl, hx, by rw [hx]; exact Vatom.stake_rate_nondecreasing _ _ _⟩

/-- `reconcile` is `Slash.lean`'s split, so the model's fairness theorems hold of the code: after a
    slash the books equal the live delegation; neither the pool nor the exiting batch gains; the
    batch bears at least, and the pool at most, its proportional share of the loss. -/
theorem reconcile_matches_model (P B D V : Std.U128)
    (hP : P.val < B64) (hB : B.val < B64) (hD : D.val < B64) (hV : V.val < B64)
    (hslash : D.val < P.val + B.val) :
    reconcile P B D V ⦃ r => ∃ R : Reconciled, r = some R ∧
      R.backing.val = Vatom.Slash.backing' P.val B.val D.val ∧
      R.pooled.val = Vatom.Slash.pooled' P.val B.val D.val ∧
      R.pooled.val + R.backing.val = D.val ∧
      R.pooled.val ≤ P.val ∧ R.backing.val ≤ B.val ∧
      R.backing.val * (P.val + B.val) ≤ B.val * D.val ∧
      P.val * D.val ≤ R.pooled.val * (P.val + B.val) ⦄ := by
  step with reconcile_spec as ⟨ o, ho ⟩
  rcases o with _ | R
  · exfalso; simp only at ho; omega
  · simp only at ho
    obtain ⟨_, hs⟩ := ho
    obtain ⟨hb, hsum, _, _⟩ := hs hslash
    have hbm : R.backing.val = Vatom.Slash.backing' P.val B.val D.val := by
      rw [hb]; rfl
    have hpm : R.pooled.val = Vatom.Slash.pooled' P.val B.val D.val := by
      unfold Vatom.Slash.pooled'; rw [← hbm]; omega
    refine ⟨R, rfl, hbm, hpm, hsum, ?_, ?_, ?_, ?_⟩
    · rw [hpm]; exact Vatom.Slash.pooled_le _ _ _ hslash
    · rw [hbm]; exact Vatom.Slash.backing_le _ _ _ (le_of_lt hslash)
    · rw [hbm]; exact Vatom.Slash.batch_share _ _ _
    · rw [hpm]; exact Vatom.Slash.pool_share _ _ _

end vatom.math
