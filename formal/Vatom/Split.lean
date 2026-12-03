/-
  Splitting a batch's undelegation across validators: `unbond.rs::split_undelegation`.

  Given the live delegations `d₁ … dₙ` (total `D`) and an amount `A`, the contract undelegates
  `A' = min A D`. Each validator first gets its proportional share `A' * dᵢ / D`, rounded down; the
  rounding remainder is then handed out in order, each validator taking at most its spare room
  `dᵢ - shareᵢ`.

  Proved: no validator is asked for more than it holds (which would make the chain reject the
  whole batch), and the parts add up to exactly `A'` (no silent under-undelegation, which would
  later look like a slash).
-/
import Vatom.Common

namespace Vatom.Split

/-- The remainder pass: walk `(delegation, share)` pairs, topping each share up by at most its
    spare room until `rem` is used up. -/
def finish : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | r, (d, s) :: ps =>
    let a := min (d - s) r
    (s + a) :: finish (r - a) ps

/-- Every output is at most the delegation it is drawn from. -/
def Bounded : List Nat → List (Nat × Nat) → Prop
  | [], [] => True
  | x :: xs, (d, _) :: ps => x ≤ d ∧ Bounded xs ps
  | _, _ => False

def spare : List (Nat × Nat) → Nat
  | [] => 0
  | (d, s) :: ps => (d - s) + spare ps

def shareSum : List (Nat × Nat) → Nat
  | [] => 0
  | (_, s) :: ps => s + shareSum ps

theorem finish_bounded (r : Nat) (ps : List (Nat × Nat)) (h : ∀ p ∈ ps, p.2 ≤ p.1) :
    Bounded (finish r ps) ps := by
  induction ps generalizing r with
  | nil => simp [finish, Bounded]
  | cons p ps ih =>
    obtain ⟨d, s⟩ := p
    have hs : s ≤ d := h (d, s) (by simp)
    exact ⟨by omega, ih _ (fun q hq => h q (by simp [hq]))⟩

theorem finish_sum (r : Nat) (ps : List (Nat × Nat)) :
    sumList (finish r ps) = shareSum ps + min r (spare ps) := by
  induction ps generalizing r with
  | nil => simp [finish, sumList, shareSum, spare]
  | cons p ps ih =>
    obtain ⟨d, s⟩ := p
    simp only [finish, sumList, shareSum, spare, ih]
    omega

/-- `split_undelegation`, as the list of amounts in delegation order. -/
def split (ds : List Nat) (amount : Nat) : List Nat :=
  let D := sumList ds
  let A := min amount D
  finish (A - sumList (parts A D ds)) (ds.zip (parts A D ds))

theorem share_le (A D d : Nat) (hA : A ≤ D) : A * d / D ≤ d :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm D d, Nat.mul_comm A d]; exact Nat.mul_le_mul_left d hA)

theorem zip_parts_le (A D : Nat) (ds : List Nat) (hA : A ≤ D) :
    ∀ p ∈ ds.zip (parts A D ds), p.2 ≤ p.1 := by
  induction ds with
  | nil => simp [parts]
  | cons d ds ih =>
    intro p hp
    simp only [parts, List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact share_le A D d hA
    · exact ih p (by simpa [parts] using hp)

theorem spare_zip (A D : Nat) (ds : List Nat) (hA : A ≤ D) :
    spare (ds.zip (parts A D ds)) + sumList (parts A D ds) = sumList ds := by
  induction ds with
  | nil => simp [parts, spare, sumList]
  | cons d ds ih =>
    simp only [parts, List.map_cons, List.zip_cons_cons, spare, sumList] at ih ⊢
    have := share_le A D d hA
    omega

theorem shareSum_zip (A D : Nat) (ds : List Nat) :
    shareSum (ds.zip (parts A D ds)) = sumList (parts A D ds) := by
  induction ds with
  | nil => simp [parts, shareSum, sumList]
  | cons d ds ih => simp only [parts, List.map_cons, List.zip_cons_cons, shareSum, sumList] at ih ⊢; omega

/-- **No validator is asked to undelegate more than it holds.** -/
theorem split_bounded (ds : List Nat) (amount : Nat) :
    Bounded (split ds amount) (ds.zip (parts (min amount (sumList ds)) (sumList ds) ds)) :=
  finish_bounded _ _ (zip_parts_le _ _ ds (Nat.min_le_right _ _))

/-- **The parts add up to exactly `min amount total`.** -/
theorem split_sum (ds : List Nat) (amount : Nat) (hD : 0 < sumList ds) :
    sumList (split ds amount) = min amount (sumList ds) := by
  simp only [split]
  generalize hA : min amount (sumList ds) = A
  have hAD : A ≤ sumList ds := hA ▸ Nat.min_le_right _ _
  rw [finish_sum, shareSum_zip]
  have hsp := spare_zip A (sumList ds) ds hAD
  have hle := sum_parts_le A (sumList ds) ds hD (Nat.le_refl _)
  omega

end Vatom.Split
