/-
  Share accounting: deposits, redemptions, reward folds and vesting.

  Mirrors `contracts/vatom/src/helpers.rs` (`mint_amount`, `atom_for_receipt`,
  `effective_pooled_atom`) and the state updates in `stake.rs::execute_stake` and
  `unbond.rs::execute_redeem`. Amounts are natural numbers (uatom / uvatom) and every division
  rounds down, exactly as `Uint128::multiply_ratio` does.

  The exchange rate is `effective / supply`, where `effective = pooled - unvested`. Rates are
  compared by cross-multiplying, so nothing here depends on division being exact.
-/
namespace Vatom

/-- Receipt supply locked by the first deposit (`LOCKED_RECEIPT_SUPPLY`, 1 vATOM). -/
def LOCKED : Nat := 1000000

theorem LOCKED_pos : 0 < LOCKED := by decide

/-- The part of `State` the exchange rate depends on. `unvested` is the still-vesting reward
    lump at the current block time (`unvested_rewards`); it is part of `pooled` but not yet
    recognized by the rate. -/
structure Pool where
  pooled : Nat
  supply : Nat
  unvested : Nat
  deriving Repr, DecidableEq

/-- `effective_pooled_atom`. -/
def Pool.effective (p : Pool) : Nat := p.pooled - p.unvested

/-- `p`'s exchange rate is at most `q`'s: `p.effective / p.supply ≤ q.effective / q.supply`,
    cross-multiplied. -/
def rateLe (p q : Pool) : Prop := p.effective * q.supply ≤ q.effective * p.supply

/-- What the contract can do to the pool, other than recognize a slash (`Slash.lean`). -/
inductive Op where
  /-- `Stake` with `amount` uatom. -/
  | stake (amount : Nat)
  /-- `Redeem` burning `receipt` uvatom. -/
  | redeem (receipt : Nat)
  /-- `RestakeRewards` folding `amount` uatom from the vault: delegated and pooled at once,
      recognized by the rate only as it vests. -/
  | fold (amount : Nat)
  /-- Time passing: the unvested lump shrinks to `remaining` (`unvested_rewards` is
      non-increasing in time). -/
  | vest (remaining : Nat)

/-- One step, or `none` where the contract returns an error. -/
def step (p : Pool) : Op → Option Pool
  | .stake a =>
    if p.supply = 0 then
      -- First deposit into an empty pool: minted 1:1, `LOCKED` of it to nobody.
      -- `UnownedPool` if anything is pooled; `FirstDepositTooSmall` unless it exceeds the lock.
      if p.pooled = 0 ∧ LOCKED < a then some { p with pooled := a, supply := a } else none
    else
      let minted := a * p.supply / p.effective
      -- `ZeroBacking` on an empty basis; `ZeroShares` on a deposit that rounds to nothing.
      if p.effective = 0 ∨ minted = 0 then none
      else some { p with pooled := p.pooled + a, supply := p.supply + minted }
  | .redeem r =>
    let due := r * p.effective / p.supply
    -- Only circulating vATOM can be sent in: the locked units were never minted to anyone.
    if p.supply = 0 ∨ r = 0 ∨ p.supply - LOCKED < r ∨ due = 0 then none
    else some { p with pooled := p.pooled - due, supply := p.supply - r }
  | .fold f =>
    -- `NoSupplyToRestakeInto` when nobody holds vATOM; `RewardVestingActive` while a lump vests.
    if p.supply = 0 ∨ p.unvested ≠ 0 then none
    else some { p with pooled := p.pooled + f, unvested := f }
  | .vest u => if u ≤ p.unvested then some { p with unvested := u } else none

/-- A sequence of steps; `none` as soon as one fails. -/
def run (p : Pool) : List Op → Option Pool
  | [] => some p
  | op :: ops => (step p op).bind (fun q => run q ops)

/-- What every reachable pool satisfies: the unvested lump is part of the pool, and once anyone
    holds vATOM the supply never drops below the locked amount. -/
def Pool.Inv (p : Pool) : Prop :=
  p.unvested ≤ p.pooled ∧ (p.supply = 0 → p.pooled = 0) ∧ (p.supply ≠ 0 → LOCKED ≤ p.supply)

/-! ## Single steps -/

/-- A deposit is never minted more than it is worth: `minted × effective ≤ amount × supply`.
    (`mint_amount` rounds down, so the depositor absorbs the rounding.) -/
theorem stake_never_overpays (a S E : Nat) : a * S / E * E ≤ a * S :=
  Nat.div_mul_le_self _ _

/-- A redemption is never paid more than it is worth: `due × supply ≤ receipt × effective`. -/
theorem redeem_never_overpays (r S E : Nat) : r * E / S * S ≤ r * E :=
  Nat.div_mul_le_self _ _

/-- A redemption never takes more than the whole effective pool. -/
theorem redeem_due_le (r S E : Nat) (h : r ≤ S) : r * E / S ≤ E :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm S E, Nat.mul_comm r E]; exact Nat.mul_le_mul_left E h)

/-- Depositing never lowers the rate for everyone already holding vATOM. -/
theorem stake_rate_nondecreasing (a S E : Nat) :
    E * (S + a * S / E) ≤ (E + a) * S := by
  calc E * (S + a * S / E) = E * S + a * S / E * E := by rw [Nat.mul_add, Nat.mul_comm E (a * S / E)]
    _ ≤ E * S + a * S := Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
    _ = (E + a) * S := by rw [Nat.add_mul]

/-- Redeeming never lowers the rate for everyone who stays. -/
theorem redeem_rate_nondecreasing (r S E : Nat) :
    E * (S - r) ≤ (E - r * E / S) * S := by
  rw [Nat.mul_sub, Nat.sub_mul]
  exact Nat.sub_le_sub_left (by rw [Nat.mul_comm E r]; exact Nat.div_mul_le_self _ _) _

/-- `rateLe` chains, given the middle pool has holders. -/
theorem rateLe_trans {p q r : Pool} (hq : 0 < q.supply) (h1 : rateLe p q) (h2 : rateLe q r) :
    rateLe p r := by
  unfold rateLe at *
  apply Nat.le_of_mul_le_mul_right _ hq
  calc p.effective * r.supply * q.supply
        = p.effective * q.supply * r.supply := by
          rw [Nat.mul_assoc, Nat.mul_comm r.supply, ← Nat.mul_assoc]
    _ ≤ q.effective * p.supply * r.supply := Nat.mul_le_mul_right _ h1
    _ = q.effective * r.supply * p.supply := by
          rw [Nat.mul_assoc, Nat.mul_comm p.supply, ← Nat.mul_assoc]
    _ ≤ r.effective * q.supply * p.supply := Nat.mul_le_mul_right _ h2
    _ = r.effective * p.supply * q.supply := by
          rw [Nat.mul_assoc, Nat.mul_comm q.supply, ← Nat.mul_assoc]

theorem rateLe_refl (p : Pool) : rateLe p p := Nat.le_refl _

theorem Pool.effective_def (p : Pool) : p.effective = p.pooled - p.unvested := rfl

/-- Every step preserves the invariant. -/
theorem step_inv {p q : Pool} {op : Op} (hp : p.Inv) (h : step p op = some q) : q.Inv := by
  obtain ⟨hu, hz, hl⟩ := hp
  cases op with
  | stake a =>
    simp only [step] at h
    split at h
    · rename_i hs
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        have h0 := hz hs
        exact ⟨by show p.unvested ≤ a; omega, fun e => e, fun _ => by
          show LOCKED ≤ a; omega⟩
      · simp at h
    · rename_i hs
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨by show p.unvested ≤ p.pooled + a; omega,
          fun e => absurd (Nat.eq_zero_of_add_eq_zero_right e) hs,
          fun _ => Nat.le_add_right_of_le (hl hs)⟩
  | redeem r =>
    simp only [step] at h
    split at h
    · simp at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      have hS : p.supply ≠ 0 := fun e => hc (Or.inl e)
      have hL := hl hS
      have hL0 := LOCKED_pos
      have hr : r ≤ p.supply := by omega
      have hdue := redeem_due_le r p.supply p.effective hr
      have he := p.effective_def
      generalize r * p.effective / p.supply = due at hdue ⊢
      exact ⟨by show p.unvested ≤ p.pooled - due; omega,
        fun e => absurd (show p.supply - r = 0 from e) (by omega),
        fun _ => by show LOCKED ≤ p.supply - r; omega⟩
  | fold f =>
    simp only [step] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i hc
      have hS : p.supply ≠ 0 := fun e => hc (Or.inl e)
      exact ⟨by show f ≤ p.pooled + f; omega, fun e => absurd e hS, fun _ => hl hS⟩
  | vest u =>
    simp only [step] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i hle
      exact ⟨by show u ≤ p.pooled; omega, hz, hl⟩
    · simp at h

/-- No step except a slash lowers the exchange rate of a pool that has holders. -/
theorem step_rate {p q : Pool} {op : Op} (hp : p.Inv) (hs : p.supply ≠ 0)
    (h : step p op = some q) : rateLe p q := by
  obtain ⟨hu, _, _⟩ := hp
  unfold rateLe
  cases op with
  | stake a =>
    simp only [step, hs, if_false] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h
      have heff : Pool.effective { p with pooled := p.pooled + a, supply := p.supply + a * p.supply / p.effective }
          = p.effective + a := by
        show p.pooled + a - p.unvested = p.effective + a
        rw [p.effective_def]; omega
      rw [heff]
      exact stake_rate_nondecreasing a p.supply p.effective
  | redeem r =>
    simp only [step] at h
    split at h
    · simp at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      have hr : r ≤ p.supply := by omega
      have hdue := redeem_due_le r p.supply p.effective hr
      have he := p.effective_def
      have heff : Pool.effective { p with pooled := p.pooled - r * p.effective / p.supply, supply := p.supply - r }
          = p.effective - r * p.effective / p.supply := by
        show p.pooled - r * p.effective / p.supply - p.unvested = _
        generalize r * p.effective / p.supply = due at hdue ⊢
        omega
      rw [heff]
      exact redeem_rate_nondecreasing r p.supply p.effective
  | fold f =>
    simp only [step] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i hc
      have h0 : p.unvested = 0 := by omega
      unfold Pool.effective; simp [h0]
  | vest u =>
    simp only [step] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i hle
      unfold Pool.effective; simp
      exact Nat.mul_le_mul_right _ (by omega)
    · simp at h

/-- Supply never returns to zero once someone holds vATOM. -/
theorem step_supply_pos {p q : Pool} {op : Op} (hp : p.Inv) (hs : p.supply ≠ 0)
    (h : step p op = some q) : q.supply ≠ 0 := by
  have := (step_inv hp h).2.2
  obtain ⟨_, _, hl⟩ := hp
  have hL := hl hs
  cases op with
  | stake a =>
    simp only [step, hs, if_false] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp; omega
  | redeem r =>
    simp only [step] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp [LOCKED] at *; omega
  | fold f =>
    simp only [step] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simpa
  | vest u =>
    simp only [step] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simpa
    · simp at h

/-! ## Any sequence -/

/-- **No sequence of deposits, redemptions, reward folds and time can lower the exchange rate**
    of a pool that has holders. Whatever order and size, a holder's vATOM is never worth less
    ATOM afterwards; only a slash can do that. -/
theorem run_rate {p q : Pool} {ops : List Op} (hp : p.Inv) (hs : p.supply ≠ 0)
    (h : run p ops = some q) : rateLe p q := by
  induction ops generalizing p with
  | nil => simp [run] at h; subst h; exact rateLe_refl p
  | cons op ops ih =>
    simp only [run] at h
    cases hst : step p op with
    | none => simp [hst] at h
    | some p' =>
      simp [hst] at h
      have hp' := step_inv hp hst
      have hs' := step_supply_pos hp hs hst
      exact rateLe_trans (Nat.pos_of_ne_zero hs') (step_rate hp hs hst) (ih hp' hs' h)

/-- **The locked supply holds forever**: from any reachable pool with holders, every sequence
    of operations leaves at least `LOCKED` uvatom of supply. -/
theorem run_locked {p q : Pool} {ops : List Op} (hp : p.Inv) (hs : p.supply ≠ 0)
    (h : run p ops = some q) : LOCKED ≤ q.supply := by
  induction ops generalizing p with
  | nil => simp [run] at h; subst h; exact hp.2.2 hs
  | cons op ops ih =>
    simp only [run] at h
    cases hst : step p op with
    | none => simp [hst] at h
    | some p' =>
      simp [hst] at h
      exact ih (step_inv hp hst) (step_supply_pos hp hs hst) h

end Vatom
