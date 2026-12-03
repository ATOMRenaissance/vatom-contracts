/-
  Spreading a deposit across validators: `helpers.rs::allocate`.

  Model of the arithmetic, for a deposit of `amount` over eligible validators of total weight `W`:

  * each `always_include` validator (weights `fixedW`, at most 4 of them) takes
    `amount * w / W`, rounded down, off the top;
  * the rest, `a`, goes to at most `5 - |fixedW|` candidates `(deficit, weight)`: validators below
    target with their positive shortfall, or, when everyone is on target, the first few at their
    configured (positive) weight;
  * if the candidates' shortfalls cover `a`, each gets `a * deficit / gap`; otherwise each gets its
    shortfall plus `(a - gap) * weight / chosenWeight`;
  * the rounding remainder goes to the first candidate.

  Every subtraction above is a `checked_sub` in the contract, so an underflow would revert `Stake`
  and `RestakeRewards`. Proved: none can happen, the deposit is dispatched exactly, and at most five
  validators receive anything.
-/
import Vatom.Common

namespace Vatom.Allocate

/-- `shares[0] += x`. -/
def bumpHead (x : Nat) : List Nat → List Nat
  | [] => []
  | s :: ss => (s + x) :: ss

theorem sum_bumpHead (x : Nat) (l : List Nat) (h : l ≠ []) :
    sumList (bumpHead x l) = sumList l + x := by
  cases l with
  | nil => exact absurd rfl h
  | cons s ss => simp only [bumpHead, sumList]; omega

theorem length_bumpHead (x : Nat) (l : List Nat) : (bumpHead x l).length = l.length := by
  cases l <;> simp [bumpHead]

def deficits (cs : List (Nat × Nat)) : List Nat := cs.map (·.1)
def weights (cs : List (Nat × Nat)) : List Nat := cs.map (·.2)

/-- Shortfall plus a weighted part of what is left over. -/
def topUp (rest cw : Nat) (cs : List (Nat × Nat)) : List Nat :=
  cs.map (fun c => c.1 + rest * c.2 / cw)

theorem sum_topUp (rest cw : Nat) (cs : List (Nat × Nat)) :
    sumList (topUp rest cw cs) = sumList (deficits cs) + sumList (parts rest cw (weights cs)) := by
  induction cs with
  | nil => simp [topUp, deficits, weights, parts, sumList]
  | cons c cs ih =>
    simp only [topUp, deficits, weights, parts, List.map_cons, sumList] at ih ⊢
    omega

/-- The candidates' shares of `a`, before the remainder. -/
def shares (a : Nat) (cs : List (Nat × Nat)) : List Nat :=
  if a ≤ sumList (deficits cs) then parts a (sumList (deficits cs)) (deficits cs)
  else topUp (a - sumList (deficits cs)) (sumList (weights cs)) cs

theorem shares_length (a : Nat) (cs : List (Nat × Nat)) : (shares a cs).length = cs.length := by
  unfold shares; split <;> simp [parts, topUp, deficits]

/-- `allocate`, as the amounts per recipient; `none` where a `checked_sub` would fail. -/
def allocate (amount W : Nat) (fixedW : List Nat) (cands : List (Nat × Nat)) :
    Option (List Nat) :=
  allocateFrom (parts amount W fixedW) amount (cands.take (5 - fixedW.length))
where
  /-- With the always-included parts `fixed` computed and the candidates cut to the free slots. -/
  allocateFrom (fixed : List Nat) (amount : Nat) (cs : List (Nat × Nat)) : Option (List Nat) :=
    if amount < sumList fixed then none
    else if cs = [] then
      -- Only always-included validators can take stake: the rest goes to the first of them.
      if fixed = [] then none else some (bumpHead (amount - sumList fixed) fixed)
    else if amount - sumList fixed < sumList (shares (amount - sumList fixed) cs) then none
    else some (fixed ++ bumpHead (amount - sumList fixed - sumList (shares (amount - sumList fixed) cs))
      (shares (amount - sumList fixed) cs))

theorem sum_pos_of_all_pos (l : List Nat) (hne : l ≠ []) (h : ∀ x ∈ l, 0 < x) : 0 < sumList l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs => simp only [sumList]; have := h x (by simp); omega

theorem shares_le (a : Nat) (cs : List (Nat × Nat)) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.1 ∧ 0 < c.2) : sumList (shares a cs) ≤ a := by
  have hd : ∀ x ∈ deficits cs, 0 < x := by
    intro x hx; simp only [deficits, List.mem_map] at hx; obtain ⟨c, hc, rfl⟩ := hx; exact (hpos c hc).1
  have hw : ∀ x ∈ weights cs, 0 < x := by
    intro x hx; simp only [weights, List.mem_map] at hx; obtain ⟨c, hc, rfl⟩ := hx; exact (hpos c hc).2
  have hdne : deficits cs ≠ [] := by simpa [deficits] using hne
  have hwne : weights cs ≠ [] := by simpa [weights] using hne
  unfold shares
  split
  · exact sum_parts_le a _ _ (sum_pos_of_all_pos _ hdne hd) (Nat.le_refl _)
  · rename_i hgt
    rw [sum_topUp]
    have := sum_parts_le (a - sumList (deficits cs)) (sumList (weights cs)) (weights cs)
      (sum_pos_of_all_pos _ hwne hw) (Nat.le_refl _)
    omega

theorem take_mem {α} (n : Nat) (l : List α) (x : α) (h : x ∈ l.take n) : x ∈ l :=
  List.mem_of_mem_take h

/-- **`allocate` never underflows, dispatches exactly the deposit, and reaches at most five
    validators.** Hypotheses are what the contract guarantees before calling it: the
    always-included weights are among the eligible weights (`validate_validators` caps them at 4),
    every candidate has positive shortfall and weight, and there is someone to receive the
    deposit (`NoEligibleValidator` otherwise). -/
theorem allocate_exact (amount W : Nat) (fixedW : List Nat) (cands : List (Nat × Nat))
    (hW : 0 < W) (hfw : sumList fixedW ≤ W) (h4 : fixedW.length ≤ 4)
    (hpos : ∀ c ∈ cands, 0 < c.1 ∧ 0 < c.2) (hsome : cands = [] → fixedW ≠ []) :
    ∃ l, allocate amount W fixedW cands = some l ∧ sumList l = amount ∧ l.length ≤ 5 := by
  have hft := sum_parts_le amount W fixedW hW hfw
  simp only [allocate, allocate.allocateFrom]
  rw [if_neg (by omega)]
  split
  · rename_i hcs
    have hc : cands = [] := by
      rcases cands with _ | ⟨c, cs⟩
      · rfl
      · simp at hcs; omega
    have hfne : parts amount W fixedW ≠ [] := by simpa [parts] using hsome hc
    rw [if_neg hfne]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [sum_bumpHead _ _ hfne]; omega
    · rw [length_bumpHead, parts_length]; omega
  · rename_i hcs
    have hpos' : ∀ c ∈ cands.take (5 - fixedW.length), 0 < c.1 ∧ 0 < c.2 :=
      fun c hc => hpos c (take_mem _ _ _ hc)
    have hsh := shares_le (amount - sumList (parts amount W fixedW)) _ hcs hpos'
    rw [if_neg (by omega)]
    refine ⟨_, rfl, ?_, ?_⟩
    · have hshne : shares (amount - sumList (parts amount W fixedW)) (cands.take (5 - fixedW.length)) ≠ [] := by
        intro e; have := congrArg List.length e
        rw [shares_length] at this; simp at this; exact hcs (by simpa using this)
      rw [sumList_append, sum_bumpHead _ _ hshne]; omega
    · rw [List.length_append, length_bumpHead, shares_length, parts_length, List.length_take]
      omega

end Vatom.Allocate
