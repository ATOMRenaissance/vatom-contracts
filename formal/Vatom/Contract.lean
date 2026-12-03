/-
  The whole contract as one state machine: where every uatom is.

  Chain side (what the Hub holds for the contract):
    `delegated`  live delegation                     (`AllDelegations`)
    `unbonding`  undelegated, not yet delivered      (unbonding entries)
    `bank`       the contract's own ATOM balance
  Books (what the contract records):
    `pooled`     backing of the vATOM supply          (`total_pooled_atom`)
    `batch`      backing of the open unbond batch     (`UnbondBatch::backing`)
    `reserve`    finalized, not yet claimed           (`claimable_reserve_atom`)
  Flows, cumulative:
    `deposited`, `folded` (rewards restaked), `donated` (sent to the contract by anyone),
    `paid` (claims), `slashed` (lost to slashing, live or while unbonding).

  Every contract operation that prices anything (`Stake`, `Redeem`, `ProcessUnbondBatch`,
  `RestakeRewards`) first recognizes any slash, exactly as the Rust calls
  `reconcile_pool[_against]` first (see `Slash.lean` for that arithmetic).

  Proved, across any sequence of contract operations and chain events from a fresh deployment:
  1. conservation: deposited + folded + donated = delegated + unbonding + bank + paid + slashed;
  2. the books never record less stake than is actually delegated less a slash not yet seen,
     and match it exactly after every contract operation;
  3. the claim reserve never exceeds the bank.
-/
import Vatom.Slash

namespace Vatom.Contract

structure S where
  delegated : Nat
  unbonding : Nat
  bank : Nat
  pooled : Nat
  batch : Nat
  reserve : Nat
  deposited : Nat
  folded : Nat
  donated : Nat
  paid : Nat
  slashed : Nat
  deriving Repr

def S.init : S := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `reconcile_pool_against`: if a slash left the live delegation below the books, split the
    shortfall between the pool and the open batch. -/
def reconcile (s : S) : S :=
  if s.delegated < s.pooled + s.batch then
    { s with pooled := Slash.pooled' s.pooled s.batch s.delegated,
             batch := Slash.backing' s.pooled s.batch s.delegated }
  else s

inductive Op where
  -- contract operations
  | stake (amount : Nat)
  | fold (amount : Nat)
  | redeem (due : Nat)
  | process
  | settle (credit : Nat)
  | claim (amount : Nat)
  -- chain events
  | slash (amount : Nat)
  | slashUnbonding (amount : Nat)
  | complete (amount : Nat)
  | donate (amount : Nat)

def step (s : S) : Op → Option S
  | .stake a =>
    let r := reconcile s
    some { r with delegated := r.delegated + a, pooled := r.pooled + a, deposited := r.deposited + a }
  | .fold f =>
    let r := reconcile s
    some { r with delegated := r.delegated + f, pooled := r.pooled + f, folded := r.folded + f }
  | .redeem d =>
    -- `atom_for_receipt` never exceeds the pool (`Shares.redeem_due_le`).
    let r := reconcile s
    if d ≤ r.pooled then some { r with pooled := r.pooled - d, batch := r.batch + d } else none
  | .process =>
    -- `split_undelegation` undelegates exactly the open batch's backing (`Split.split_sum`).
    let r := reconcile s
    if r.batch ≤ r.delegated then
      some { r with delegated := r.delegated - r.batch, unbonding := r.unbonding + r.batch, batch := 0 }
    else none
  | .settle c =>
    if c ≤ s.bank - s.reserve then some { s with reserve := s.reserve + c } else none
  | .claim c =>
    if c ≤ s.reserve then some { s with reserve := s.reserve - c, bank := s.bank - c, paid := s.paid + c }
    else none
  | .slash x =>
    if x ≤ s.delegated then some { s with delegated := s.delegated - x, slashed := s.slashed + x } else none
  | .slashUnbonding x =>
    if x ≤ s.unbonding then some { s with unbonding := s.unbonding - x, slashed := s.slashed + x } else none
  | .complete x =>
    if x ≤ s.unbonding then some { s with unbonding := s.unbonding - x, bank := s.bank + x } else none
  | .donate x => some { s with bank := s.bank + x, donated := s.donated + x }

def run (s : S) : List Op → Option S
  | [] => some s
  | op :: ops => (step s op).bind (fun s' => run s' ops)

/-- Every uatom that came in is somewhere. -/
def Conserved (s : S) : Prop :=
  s.deposited + s.folded + s.donated = s.delegated + s.unbonding + s.bank + s.paid + s.slashed

/-- The books never record less than is delegated: a slash can make them run ahead of the
    chain until it is recognized, never behind. -/
def BooksCover (s : S) : Prop := s.delegated ≤ s.pooled + s.batch

def Solvent (s : S) : Prop := s.reserve ≤ s.bank

def Inv (s : S) : Prop := Conserved s ∧ BooksCover s ∧ Solvent s

theorem init_inv : Inv S.init := by simp [Inv, Conserved, BooksCover, Solvent, S.init]

/-- After `reconcile` the books match the chain exactly. -/
theorem reconcile_exact (s : S) (h : BooksCover s) :
    (reconcile s).pooled + (reconcile s).batch = (reconcile s).delegated := by
  unfold reconcile
  split
  · exact Slash.balances _ _ _
  · unfold BooksCover at h; omega

/-- `reconcile` touches only the books. -/
theorem reconcile_chain (s : S) :
    (reconcile s).delegated = s.delegated ∧ (reconcile s).unbonding = s.unbonding ∧
    (reconcile s).bank = s.bank ∧ (reconcile s).reserve = s.reserve ∧
    (reconcile s).deposited = s.deposited ∧ (reconcile s).folded = s.folded ∧
    (reconcile s).donated = s.donated ∧ (reconcile s).paid = s.paid ∧
    (reconcile s).slashed = s.slashed := by
  unfold reconcile; split <;> simp

theorem step_inv {s s' : S} {op : Op} (hs : Inv s) (h : step s op = some s') : Inv s' := by
  obtain ⟨hc, hb, hv⟩ := hs
  have hr := reconcile_exact s hb
  obtain ⟨d1, u1, b1, r1, e1, f1, n1, p1, x1⟩ := reconcile_chain s
  unfold Conserved at hc; unfold Solvent at hv
  cases op with
  | stake a =>
    simp only [step, Option.some.injEq] at h; subst h
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Conserved, BooksCover, Solvent] <;> omega
  | fold f =>
    simp only [step, Option.some.injEq] at h; subst h
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Conserved, BooksCover, Solvent] <;> omega
  | redeem d =>
    simp only [step] at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Conserved, BooksCover, Solvent] <;> omega
    · simp at h
  | process =>
    simp only [step] at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Conserved, BooksCover, Solvent] <;> omega
    · simp at h
  | settle c =>
    simp only [step] at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨hc, hb, by simp only [Solvent]; omega⟩
    · simp at h
  | claim c =>
    simp only [step] at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, hb, ?_⟩ <;> simp only [Conserved, Solvent] <;> omega
    · simp at h
  | slash x =>
    simp only [step] at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      unfold BooksCover at hb
      refine ⟨?_, ?_, hv⟩ <;> simp only [Conserved, BooksCover] <;> omega
    · simp at h
  | slashUnbonding x =>
    simp only [step] at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, hb, hv⟩; simp only [Conserved]; omega
    · simp at h
  | complete x =>
    simp only [step] at h; split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, hb, ?_⟩ <;> simp only [Conserved, Solvent] <;> omega
    · simp at h
  | donate x =>
    simp only [step, Option.some.injEq] at h; subst h
    refine ⟨?_, hb, ?_⟩ <;> simp only [Conserved, Solvent] <;> omega

theorem run_inv {s s' : S} {ops : List Op} (hs : Inv s) (h : run s ops = some s') : Inv s' := by
  induction ops generalizing s with
  | nil => simp [run] at h; subst h; exact hs
  | cons op ops ih =>
    simp only [run] at h
    cases hst : step s op with
    | none => simp [hst] at h
    | some s₁ => simp [hst] at h; exact ih (step_inv hs hst) h

/-- **Every uatom is accounted for.** From a fresh deployment, after any sequence of contract
    operations and chain events, everything deposited, restaked or donated is delegated,
    unbonding, in the contract's balance, paid out to a claimant, or lost to a slash. -/
theorem conservation {s : S} {ops : List Op} (h : run S.init ops = some s) :
    s.deposited + s.folded + s.donated = s.delegated + s.unbonding + s.bank + s.paid + s.slashed :=
  (run_inv init_inv h).1

/-- **The claim reserve is always covered.** -/
theorem solvency {s : S} {ops : List Op} (h : run S.init ops = some s) : s.reserve ≤ s.bank :=
  (run_inv init_inv h).2.2

/-- **The books never under-record stake**, and after every contract operation they match the
    live delegation exactly: a slash is visible to the books from the next operation on. -/
theorem books_cover {s : S} {ops : List Op} (h : run S.init ops = some s) :
    s.delegated ≤ s.pooled + s.batch :=
  (run_inv init_inv h).2.1

theorem books_exact_after (s s' : S) (op : Op) (hs : Inv s) (h : step s op = some s')
    (hop : op matches .stake _ | .fold _ | .redeem _ | .process) :
    s'.pooled + s'.batch = s'.delegated := by
  have hr := reconcile_exact s hs.2.1
  have hd := (reconcile_chain s).1
  cases op <;> simp at hop
  all_goals (simp only [step] at h)
  all_goals (try split at h)
  all_goals (first | (simp at h; done) | (simp only [Option.some.injEq] at h; subst h; simp; omega))

end Vatom.Contract
