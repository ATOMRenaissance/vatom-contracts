/-
  Solvency of the claim reserve: `unbond.rs` (finalize, governed settlement, claim) and the
  balance-neutral paths in `stake.rs` and `rewards.rs`.

  The contract's own ATOM balance is `bank`. Every finalized batch has `unclaimed_atom` left to
  pay; their sum is `claimable_reserve_atom`. The contract moves ATOM in these ways only:

  * an undelegation completes, or someone sends ATOM to the contract: `bank` grows;
  * a batch is settled, crediting at most the unreserved balance `bank - reserve`
    (permissionless: `min(bank - reserve, backing)`; governed: the credited total is checked
    against the same balance);
  * a claim pays at most what its batch has left;
  * `Stake`, `RestakeRewards` and the vault sweeps pass ATOM through `bank` and out again within
    one transaction, leaving it unchanged.

  Proved: across any sequence of these, the reserve never exceeds the balance, so the bank
  transfer behind every claim is always covered.
-/
import Vatom.Common

namespace Vatom.Solvency

structure Ledger where
  bank : Nat
  /-- `unclaimed_atom` of each finalized batch. -/
  unclaimed : List Nat

def Ledger.reserve (l : Ledger) : Nat := sumList l.unclaimed

inductive Op where
  | arrive (x : Nat)
  /-- Settle one or more batches, crediting each `credits[i]`. -/
  | settle (credits : List Nat)
  /-- Pay `c` from batch `i`. -/
  | claim (i c : Nat)

def step (l : Ledger) : Op → Option Ledger
  | .arrive x => some { l with bank := l.bank + x }
  | .settle cs =>
    if sumList cs ≤ l.bank - l.reserve then some { l with unclaimed := l.unclaimed ++ cs } else none
  | .claim i c =>
    match l.unclaimed[i]? with
    | none => none
    | some u => if c ≤ u then some { bank := l.bank - c, unclaimed := l.unclaimed.set i (u - c) } else none

def run (l : Ledger) : List Op → Option Ledger
  | [] => some l
  | op :: ops => (step l op).bind (fun l' => run l' ops)

def Solvent (l : Ledger) : Prop := l.reserve ≤ l.bank

theorem sumList_set (xs : List Nat) (i v u : Nat) (h : xs[i]? = some u) :
    sumList (xs.set i v) + u = sumList xs + v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; simp only [List.set_cons_zero, sumList]; omega
    | succ i =>
      simp at h
      simp only [List.set_cons_succ, sumList]
      have := ih i h; omega

theorem le_sumList_of_get (xs : List Nat) (i u : Nat) (h : xs[i]? = some u) : u ≤ sumList xs := by
  have := sumList_set xs i 0 u h
  omega

/-- A claim never pays more than the contract holds. -/
theorem claim_covered (l : Ledger) (hs : Solvent l) (i c u : Nat) (hu : l.unclaimed[i]? = some u)
    (hc : c ≤ u) : c ≤ l.bank := by
  have := le_sumList_of_get _ _ _ hu
  unfold Solvent Ledger.reserve at hs
  omega

theorem step_solvent {l l' : Ledger} {op : Op} (hs : Solvent l) (h : step l op = some l') :
    Solvent l' := by
  unfold Solvent Ledger.reserve at *
  cases op with
  | arrive x =>
    simp only [step, Option.some.injEq] at h; subst h; simp; omega
  | settle cs =>
    simp only [step] at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq] at h; subst h
      simp only [sumList_append]
      unfold Ledger.reserve at hle
      omega
    · simp at h
  | claim i c =>
    simp only [step] at h
    split at h
    · simp at h
    · rename_i u hu
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        have := sumList_set l.unclaimed i (u - c) u hu
        simp only
        omega
      · simp at h

/-- **The claim reserve is always covered by the contract's own balance**, after any sequence of
    arrivals, settlements and claims. Combined with `claim_covered`, no claim's transfer can ever
    fail for lack of funds. -/
theorem run_solvent {l l' : Ledger} {ops : List Op} (hs : Solvent l) (h : run l ops = some l') :
    Solvent l' := by
  induction ops generalizing l with
  | nil => simp [run] at h; subst h; exact hs
  | cons op ops ih =>
    simp only [run] at h
    cases hst : step l op with
    | none => simp [hst] at h
    | some l₁ => simp [hst] at h; exact ih (step_solvent hs hst) h

/-- A fresh contract holds nothing and owes nothing. -/
theorem init_solvent : Solvent { bank := 0, unclaimed := [] } := by
  simp [Solvent, Ledger.reserve, sumList]

end Vatom.Solvency
