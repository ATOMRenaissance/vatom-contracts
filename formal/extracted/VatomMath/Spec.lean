/-
  Specifications of the extracted `contracts/vatom/src/math.rs`, proved against the code Aeneas
  generated from it (`Funs.lean`). `f ⦃ r => P r ⦄` means: `f` returns normally (no overflow,
  underflow or division by zero, so no panic) with a result `r` satisfying `P`.
-/
import VatomMath.Funs
open Aeneas Aeneas.Std Result

namespace vatom.math

theorem add_spec (a b : Std.U128) :
    add a b ⦃ r => match r with
      | some x => x.val = a.val + b.val
      | none => Std.U128.max < a.val + b.val ⦄ := by
  unfold add
  have hm : Std.U128.max = Std.U128.rMax := by rw [Std.U128.max_eq]; rfl
  step as ⟨ m ⟩
  split
  · simp; scalar_tac
  · step as ⟨ t ⟩
    simp_all

theorem sum_take_le (L : List Nat) (j : Nat) : (L.take j).sum ≤ L.sum := by
  calc (L.take j).sum ≤ (L.take j).sum + (L.drop j).sum := Nat.le_add_right _ _
    _ = L.sum := by rw [← List.sum_append, List.take_append_drop]

/-- The loop invariant of `sum`: `total` is the sum of the first `i` elements. -/
theorem sum_loop_spec (xs : Slice Std.U128) (total : Std.U128) (i : Std.Usize)
    (hi : i.val ≤ xs.length) (ht : total.val = ((xs.val.map (·.val)).take i.val).sum) :
    sum_loop xs total i ⦃ r => match r with
      | some t => t.val = (xs.val.map (·.val)).sum
      | none => Std.U128.max < (xs.val.map (·.val)).sum ⦄ := by
  unfold sum_loop
  apply loop.spec_decr_nat (fun (_, i) => xs.length - i.val)
    (fun (t, i) => i.val ≤ xs.length ∧ t.val = ((xs.val.map (·.val)).take i.val).sum)
  · rintro ⟨t, j⟩ ⟨hj, htj⟩
    unfold sum_loop.body
    simp only
    split
    · rename_i hlt
      step as ⟨ x ⟩
      step with add_spec as ⟨ o, ho ⟩
      have hjl : j.val < (xs.val.map (·.val)).length := by simp; scalar_tac
      have hs := List.sum_take_succ (xs.val.map (·.val)) j.val hjl
      have hle := sum_take_le (xs.val.map (·.val)) (j.val + 1)
      split
      · simp only at ho
        simp only [WP.spec_ok]
        simp_all; omega
      · rename_i t'
        step as ⟨ j' ⟩
        simp only at ho
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simp_all
    · rename_i hge
      simp only [WP.spec_ok]
      have hj' : j.val = (xs.val.map (·.val)).length := by simp; scalar_tac
      rw [hj', List.take_length] at htj
      exact htj
  · exact ⟨hi, ht⟩


theorem max_eq_rMax : Std.U128.max = Std.U128.rMax := by rw [Std.U128.max_eq]; rfl

/-- The bound under which the liveness theorems hold: all ATOM in existence is below 2^49 uatom. -/
def B64 : Nat := 2 ^ 64

theorem max_ge : B64 * B64 - 1 ≤ Std.U128.max := by rw [Std.U128.max_eq]; decide

theorem B64_eq : B64 = 18446744073709551616 := by unfold B64; norm_num

/-- Two values below 2^64 multiply without overflowing `u128`. -/
theorem mul_fits (x y : Nat) (hx : x < B64) (hy : y < B64) : x * y ≤ Std.U128.max := by
  have := Nat.mul_lt_mul_of_lt_of_lt hx hy
  have := max_ge; omega

/-- `mul` on every input: the exact product, or `None` exactly when it overflows. -/
theorem mul_spec (a b : Std.U128) :
    mul a b ⦃ r => match r with
      | some x => x.val = a.val * b.val
      | none => Std.U128.max < a.val * b.val ⦄ := by
  have hm := max_eq_rMax
  unfold mul
  split
  · step as ⟨ m ⟩
    split
    · rename_i hbz _ hgt
      have hb : 0 < b.val := by scalar_tac
      have hlt : Std.U128.rMax / b.val < a.val := by scalar_tac
      have := (Nat.div_lt_iff_lt_mul hb).mp hlt
      simp; omega
    · rename_i hbz _ hle
      have hb : 0 < b.val := by scalar_tac
      have hle' : a.val ≤ Std.U128.rMax / b.val := by scalar_tac
      have hfit : a.val * b.val ≤ Std.U128.rMax := (Nat.le_div_iff_mul_le hb).mp hle'
      step as ⟨ p ⟩
      simp_all
  · have hb0 : b.val = 0 := by scalar_tac
    step as ⟨ p ⟩
    simp_all

/-- Splitting `a` by the divisor is exact. -/
theorem route_a (a b c : Nat) (hc : 0 < c) : a / c * b + a % c * b / c = a * b / c := by
  have h : a * b = a % c * b + c * (a / c * b) := by
    conv_lhs => rw [← Nat.mod_add_div a c]
    ring
  rw [h, Nat.add_mul_div_left _ _ hc, Nat.add_comm]

/-- Splitting `b` by the divisor is exact. -/
theorem route_b (a b c : Nat) (hc : 0 < c) : a * (b / c) + a * (b % c) / c = a * b / c := by
  have := route_a b a c hc
  rw [Nat.mul_comm a b, ← this, Nat.mul_comm a (b / c), Nat.mul_comm a (b % c)]

/-- `mul_div` on every input: never panics; `some ⌊a*b/c⌋` whenever `c ≠ 0` and any of its three
    routes fits in 128 bits (in particular whenever the product does), `none` only on a zero
    divisor or when the product itself overflows. -/
theorem mul_div_total (a b c : Std.U128) :
    mul_div a b c ⦃ r => match r with
      | some x => c.val ≠ 0 ∧ x.val = a.val * b.val / c.val
      | none => c.val = 0 ∨ Std.U128.max < a.val * b.val ⦄ := by
  unfold mul_div
  split
  · simp; scalar_tac
  · rename_i hc
    have hc0 : 0 < c.val := by scalar_tac
    have hra := route_a a.val b.val c.val hc0
    have hrb := route_b a.val b.val c.val hc0
    step with mul_spec as ⟨ o, ho ⟩
    rcases o with _ | p
    · simp only at ho
      -- Every `none` from here on comes after the direct product overflowed.
      step as ⟨ q, hq ⟩
      step with mul_spec as ⟨ o1, ho1 ⟩
      rcases o1 with _ | hi
      · step as ⟨ q2, hq2 ⟩
        step with mul_spec as ⟨ o2, ho2 ⟩
        rcases o2 with _ | hi2
        · simp; right; exact ho
        · step as ⟨ r2, hr2 ⟩
          step with mul_spec as ⟨ o3, ho3 ⟩
          rcases o3 with _ | lo
          · simp; right; exact ho
          · step as ⟨ d, hd ⟩
            step with add_spec as ⟨ o4, ho4 ⟩
            rcases o4 with _ | x
            · simp; right; exact ho
            · simp only at ho2 ho3 ho4 ⊢
              refine ⟨by omega, ?_⟩
              rw [ho4, ho2, hd, ho3, hq2, hr2]; exact hrb
      · simp only at ho1
        step as ⟨ r1, hr1 ⟩
        step with mul_spec as ⟨ o2, ho2 ⟩
        rcases o2 with _ | lo
        · step as ⟨ q2, hq2 ⟩
          step with mul_spec as ⟨ o3, ho3 ⟩
          rcases o3 with _ | hi2
          · simp; right; exact ho
          · step as ⟨ r2, hr2 ⟩
            step with mul_spec as ⟨ o4, ho4 ⟩
            rcases o4 with _ | lo2
            · simp; right; exact ho
            · step as ⟨ d, hd ⟩
              step with add_spec as ⟨ o5, ho5 ⟩
              rcases o5 with _ | x
              · simp; right; exact ho
              · simp only at ho3 ho4 ho5 ⊢
                refine ⟨by omega, ?_⟩
                rw [ho5, ho3, hd, ho4, hq2, hr2]; exact hrb
        · simp only at ho2
          step as ⟨ d, hd ⟩
          step with add_spec as ⟨ o3, ho3 ⟩
          rcases o3 with _ | x
          · step as ⟨ q2, hq2 ⟩
            step with mul_spec as ⟨ o4, ho4 ⟩
            rcases o4 with _ | hi2
            · simp; right; exact ho
            · step as ⟨ r2, hr2 ⟩
              step with mul_spec as ⟨ o5, ho5 ⟩
              rcases o5 with _ | lo2
              · simp; right; exact ho
              · step as ⟨ d2, hd2 ⟩
                step with add_spec as ⟨ o6, ho6 ⟩
                rcases o6 with _ | x
                · simp; right; exact ho
                · simp only at ho4 ho5 ho6 ⊢
                  refine ⟨by omega, ?_⟩
                  rw [ho6, ho4, hd2, ho5, hq2, hr2]; exact hrb
          · simp only [WP.spec_ok]
            simp only at ho3
            refine ⟨by omega, ?_⟩
            rw [ho3, ho1, hd, ho2, hq, hr1]; exact hra
    · simp only at ho
      step as ⟨ d, hd ⟩
      refine ⟨by omega, ?_⟩
      rw [hd, ho]

theorem effective_spec (pooled unvested : Std.U128) :
    effective pooled unvested ⦃ r => r.val = pooled.val - unvested.val ⦄ := by
  unfold effective
  split
  · simp; scalar_tac
  · step as ⟨ r ⟩; scalar_tac

/-- `backing * delegated / combined ≤ delegated` whenever `backing ≤ combined`. -/
theorem share_le (b d c : Nat) (hbc : b ≤ c) : b * d / c ≤ d := by
  rcases Nat.eq_zero_or_pos c with h | h
  · simp [h]
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm c d, Nat.mul_comm b d]; exact Nat.mul_le_mul_left d hbc)

/-- **`reconcile` never panics**, for any input. When it recognizes a slash, the open batch keeps
    `backing * delegated / (pooled + backing)`, the pool keeps the rest of the live delegation,
    and the loss is `pooled + backing - delegated`: the arithmetic proved fair in `Slash.lean`. -/
theorem reconcile_spec (pooled backing delegated vesting : Std.U128) :
    reconcile pooled backing delegated vesting ⦃ r => match r with
      | none => B64 ≤ pooled.val ∨ B64 ≤ backing.val ∨ B64 ≤ delegated.val ∨ B64 ≤ vesting.val
      | some R =>
        (pooled.val + backing.val ≤ delegated.val →
          R.pooled = pooled ∧ R.backing = backing ∧ R.vesting = vesting ∧ R.slashed.val = 0) ∧
        (delegated.val < pooled.val + backing.val →
          R.backing.val = backing.val * delegated.val / (pooled.val + backing.val) ∧
          R.pooled.val + R.backing.val = delegated.val ∧
          R.slashed.val = pooled.val + backing.val - delegated.val ∧
          (vesting.val ≤ pooled.val → R.vesting.val ≤ R.pooled.val)) ⦄ := by
  have hB := B64_eq
  have hmax := max_ge
  unfold reconcile
  step with add_spec as ⟨ o, ho ⟩
  split
  · simp only [WP.spec_ok]
    simp only at ho; rw [hB] at hmax ⊢; omega
  · rename_i c
    simp only at ho
    split
    · simp; intro h; scalar_tac
    · split
      · simp; intro h; scalar_tac
      · step with mul_div_total as ⟨ o1, ho1 ⟩
        split
        · simp only [WP.spec_ok]
          by_contra hn
          simp only [not_or, not_le] at hn
          have := mul_fits backing.val delegated.val hn.2.1 hn.2.2.1
          rcases ho1 with h | h <;> scalar_tac
        · rename_i b
          obtain ⟨_, hbv⟩ := ho1
          have hble : b.val ≤ delegated.val := by
            rw [hbv, ho]; exact share_le _ _ _ (Nat.le_add_left _ _)
          step as ⟨ np, hnp ⟩
          split
          · split
            · rename_i hv hp
              step with mul_div_total as ⟨ o2, ho2 ⟩
              split
              · simp only [WP.spec_ok]
                by_contra hn
                simp only [not_or, not_le] at hn
                have := mul_fits vesting.val np.val hn.2.2.2 (by omega)
                rcases ho2 with h | h <;> scalar_tac
              · rename_i v
                obtain ⟨_, hvv⟩ := ho2
                step as ⟨ sl, hsl ⟩
                refine ⟨fun h => by scalar_tac, fun _ => ⟨by rw [hbv, ho], by scalar_tac, by rw [hsl, ho],
                  fun hvp => ?_⟩⟩
                rw [hvv]; apply Nat.div_le_of_le_mul
                calc vesting.val * np.val ≤ pooled.val * np.val := Nat.mul_le_mul_right _ hvp
                  _ = pooled.val * np.val := rfl
            · rename_i hv hp
              step as ⟨ sl, hsl ⟩
              refine ⟨fun h => by scalar_tac, fun _ => ⟨by rw [hbv, ho], by scalar_tac, by rw [hsl, ho],
                fun hvp => by scalar_tac⟩⟩
          · step as ⟨ sl, hsl ⟩
            refine ⟨fun h => by scalar_tac, fun _ => ⟨by rw [hbv, ho], by scalar_tac, by rw [hsl, ho],
              fun hvp => by scalar_tac⟩⟩

/-! ## `split` -/

/-- Spare room `cap - share`, per position. -/
def spares (caps shares : List Std.U128) : List Nat :=
  List.zipWith (fun c s => c.val - s.val) caps shares

def natSum (l : List Std.U128) : Nat := (l.map (·.val)).sum

theorem spares_drop (caps shares : List Std.U128) (j : Nat) (hj : j < caps.length)
    (hl : shares.length = caps.length) :
    ((spares caps shares).drop j).sum =
      (caps[j].val - shares[j].val) + ((spares caps shares).drop (j + 1)).sum := by
  have hlen : j < (spares caps shares).length := by simp [spares, hl]; omega
  rw [List.drop_eq_getElem_cons hlen]
  simp [spares, List.getElem_zipWith]

theorem spares_set_drop (caps shares : List Std.U128) (j : Nat) (x : Std.U128) :
    ((spares caps (shares.set j x)).drop (j + 1)) = ((spares caps shares).drop (j + 1)) := by
  unfold spares
  rw [List.drop_zipWith, List.drop_zipWith, List.drop_set_of_lt (Nat.lt_succ_self j)]

theorem sum_set_nat (L : List Nat) (j v : Nat) (hj : j < L.length) :
    (L.set j v).sum + L[j] = L.sum + v := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    cases j with
    | zero => simp; omega
    | succ j =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih j (by simpa using hj); omega

theorem natSum_set (l : List Std.U128) (j : Nat) (x : Std.U128) (hj : j < l.length) :
    natSum (l.set j x) + l[j].val = natSum l + x.val := by
  unfold natSum
  have := sum_set_nat (l.map (·.val)) j x.val (by simpa using hj)
  simpa [List.map_set] using this

/-- The remainder pass of `split`: never panics, keeps every share within its cap, and hands out
    the whole remainder. -/
theorem split_fill_spec (caps : Slice Std.U128) (shares : alloc.vec.Vec Std.U128)
    (rem : Std.U128) (j : Std.Usize) (target : Nat)
    (hj : j.val ≤ caps.length) (hl : shares.length = caps.length)
    (hcap : ∀ k (hk : k < caps.length), shares.val[k]!.val ≤ caps.val[k]!.val)
    (hsum : natSum shares.val + rem.val = target)
    (hrem : rem.val ≤ ((spares caps.val shares.val).drop j.val).sum) :
    split_loop0_loop0 caps shares rem j ⦃ r =>
      r.length = caps.length ∧ natSum r.val = target ∧
      ∀ k (hk : k < caps.length), r.val[k]!.val ≤ caps.val[k]!.val ⦄ := by
  unfold split_loop0_loop0
  apply loop.spec_decr_nat (fun (_, _, j) => caps.length - j.val)
    (fun (sh, r, j) => j.val ≤ caps.length ∧ sh.length = caps.length ∧
      (∀ k (hk : k < caps.length), sh.val[k]!.val ≤ caps.val[k]!.val) ∧
      natSum sh.val + r.val = target ∧ r.val ≤ ((spares caps.val sh.val).drop j.val).sum)
  · rintro ⟨sh, r, k⟩ ⟨hk, hshl, hshc, hss, hsr⟩
    unfold split_loop0_loop0.body
    simp only
    split
    · rename_i hklt
      split
      · rename_i hrpos
        have hkc : k.val < caps.val.length := by scalar_tac
        have hks : k.val < sh.val.length := by scalar_tac
        have hcapk := hshc k.val (by scalar_tac)
        step as ⟨ c, hc ⟩
        step as ⟨ x, hx ⟩
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkc,
          List.getElem?_eq_getElem hks, Option.getD_some] at hcapk
        step as ⟨ sp, hsp ⟩
        -- `extra = min sp r`, in both branches.
        have hspv : sp.val = caps.val[k.val].val - sh.val[k.val].val := by rw [hsp, hc, hx]
        have hsplit := spares_drop caps.val sh.val k.val hkc (by scalar_tac)
        by_cases hlt : sp < r
        · simp only [ite_eq_left_iff.mpr (fun h => absurd hlt h), bind_tc_ok, bind_ok]
          step as ⟨ cur, back, hcur, hback ⟩
          step as ⟨ nv, hnv ⟩
          step as ⟨ r1, hr1 ⟩
          step as ⟨ j1, hj1 ⟩
          subst hback
          have hesp : sp.val ≤ sp.val := le_refl _
          have her : sp.val ≤ r.val := by scalar_tac
          have hset := natSum_set sh.val k.val nv hks
          have hnvc : nv.val ≤ caps.val[k.val].val := by rw [hnv, hcur]; omega
          refine ⟨by scalar_tac, by simp; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
          · intro m hm
            simp only [alloc.vec.Vec.set_val_eq]
            by_cases hmk : m = k.val
            · subst hmk
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hks,
                List.getElem?_eq_getElem hkc, Option.getD_some]
              exact hnvc
            · have := hshc m hm
              simp only [List.getElem!_eq_getElem?_getD] at this ⊢
              rw [List.getElem?_set_ne (Ne.symm hmk)]; exact this
          · simp only [alloc.vec.Vec.set_val_eq]; rw [hcur] at hnv; omega
          · simp only [alloc.vec.Vec.set_val_eq]
            rw [hj1, spares_set_drop]
            omega
        · simp only [hlt, ↓reduceIte, bind_tc_ok, bind_ok]
          step as ⟨ cur, back, hcur, hback ⟩
          step as ⟨ nv, hnv ⟩
          step as ⟨ r1, hr1 ⟩
          step as ⟨ j1, hj1 ⟩
          subst hback
          have hesp : r.val ≤ sp.val := by scalar_tac
          have her : r.val ≤ r.val := le_refl _
          have hset := natSum_set sh.val k.val nv hks
          have hnvc : nv.val ≤ caps.val[k.val].val := by rw [hnv, hcur]; omega
          refine ⟨by scalar_tac, by simp; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
          · intro m hm
            simp only [alloc.vec.Vec.set_val_eq]
            by_cases hmk : m = k.val
            · subst hmk
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hks,
                List.getElem?_eq_getElem hkc, Option.getD_some]
              exact hnvc
            · have := hshc m hm
              simp only [List.getElem!_eq_getElem?_getD] at this ⊢
              rw [List.getElem?_set_ne (Ne.symm hmk)]; exact this
          · simp only [alloc.vec.Vec.set_val_eq]; rw [hcur] at hnv; omega
          · simp only [alloc.vec.Vec.set_val_eq]
            rw [hj1, spares_set_drop]
            omega
      · simp only [WP.spec_ok]
        refine ⟨hshl, by scalar_tac, hshc⟩
    · simp only [WP.spec_ok]
      have hkk : k.val = caps.length := by scalar_tac
      have : ((spares caps.val sh.val).drop k.val) = [] := by
        apply List.drop_eq_nil_of_le; simp [spares]; scalar_tac
      rw [this] at hsr
      refine ⟨hshl, by simp at hsr; omega, hshc⟩
  · exact ⟨hj, hl, hcap, hsum, hrem⟩


theorem spares_sum (caps sh : List Std.U128) (hl : sh.length = caps.length)
    (hle : ∀ k (hk : k < caps.length), sh[k]!.val ≤ caps[k]!.val) :
    (spares caps sh).sum + natSum sh = natSum caps := by
  induction caps generalizing sh with
  | nil => cases sh <;> simp_all [spares, natSum]
  | cons c caps ih =>
    cases sh with
    | nil => simp at hl
    | cons x sh =>
      have h0 := hle 0 (by simp)
      have ih' := ih sh (by simpa using hl) (fun k hk => by simpa using hle (k + 1) (by simpa using hk))
      simp [spares, natSum] at ih' h0 ⊢
      omega

theorem natSum_take_succ (l : List Std.U128) (i : Nat) (hi : i < l.length) :
    natSum (l.take (i + 1)) = natSum (l.take i) + l[i].val := by
  unfold natSum
  have := List.sum_take_succ (l.map (·.val)) i (by simpa using hi)
  simpa [List.map_take] using this

/-- The proportional pass of `split`. -/
theorem split_prop_spec (caps : Slice Std.U128) (total target : Std.U128)
    (sh : alloc.vec.Vec Std.U128) (acc : Std.U128) (i : Std.Usize)
    (hT : total.val = natSum caps.val) (hT0 : total.val ≠ 0) (htg : target.val ≤ total.val)
    (hi : i.val ≤ caps.length) (hl : sh.length = i.val)
    (hcap : ∀ k (hk : k < i.val), sh.val[k]!.val ≤ caps.val[k]!.val)
    (ha : natSum sh.val = acc.val)
    (hat : acc.val * total.val ≤ target.val * natSum (caps.val.take i.val)) :
    split_loop0 caps total target sh acc i ⦃ r => match r with
      | none => True
      | some out => out.length = caps.length ∧ natSum out.val = target.val ∧
          ∀ k (hk : k < caps.length), out.val[k]!.val ≤ caps.val[k]!.val ⦄ := by
  unfold split_loop0
  apply loop.spec_decr_nat (fun (_, _, i) => caps.length - i.val)
    (fun (sh, alloc, i) => i.val ≤ caps.length ∧ sh.length = i.val ∧
      (∀ k (hk : k < i.val), sh.val[k]!.val ≤ caps.val[k]!.val) ∧
      natSum sh.val = alloc.val ∧
      alloc.val * total.val ≤ target.val * natSum (caps.val.take i.val))
  · rintro ⟨sh, a, k⟩ ⟨hk, hshl, hshc, hsa, hat⟩
    unfold split_loop0.body
    simp only
    split
    · rename_i hklt
      have hkc : k.val < caps.val.length := by scalar_tac
      step as ⟨ c, hc ⟩
      step with mul_div_total as ⟨ o, ho ⟩
      split
      · simp
      · rename_i sv
        obtain ⟨_, hsv⟩ := ho
        -- s * total ≤ target * c, and s ≤ c because target ≤ total.
        have hsT : sv.val * total.val ≤ target.val * c.val := by
          rw [hsv]; exact Nat.div_mul_le_self _ _
        have hsc : sv.val ≤ c.val := by
          rw [hsv]; apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm total.val c.val, Nat.mul_comm target.val c.val]
          exact Nat.mul_le_mul_left _ htg
        have hpre := natSum_take_succ caps.val k.val hkc
        have hsum_le : natSum (caps.val.take (k.val + 1)) ≤ natSum caps.val := by
          unfold natSum; rw [List.map_take]; exact sum_take_le _ _
        have hnew : (a.val + sv.val) * total.val ≤ target.val * natSum (caps.val.take (k.val + 1)) := by
          rw [hpre, ← hc, Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add hat hsT
        have hfit : a.val + sv.val ≤ target.val := by
          apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hT0)
          calc (a.val + sv.val) * total.val ≤ target.val * natSum (caps.val.take (k.val + 1)) := hnew
            _ ≤ target.val * total.val := Nat.mul_le_mul_left _ (hT ▸ hsum_le)
        step as ⟨ a1, ha1 ⟩
        step as ⟨ sh1, hsh1 ⟩
        step as ⟨ k1, hk1 ⟩
        refine ⟨by scalar_tac, by simp [hsh1]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro m hm
          rw [hsh1]
          by_cases hmk : m = k.val
          · subst hmk
            have hlen : sh.val.length = k.val := by scalar_tac
            rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              List.getElem?_append_right (by omega), List.getElem?_eq_getElem hkc]
            simp [hlen]; rw [← hc]; exact hsc
          · have hmk' : m < k.val := by scalar_tac
            have := hshc m hmk'
            simp only [List.getElem!_eq_getElem?_getD] at this ⊢
            rw [List.getElem?_append_left (by scalar_tac)]; exact this
        · simp [hsh1, natSum] at hsa ⊢; scalar_tac
        · rw [hk1, ha1]; exact hnew
    · rename_i hge
      have hkk : k.val = caps.length := by scalar_tac
      have hat' : a.val ≤ target.val := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hT0)
        rw [hkk, List.take_of_length_le (by simp)] at hat; rw [← hT] at hat; exact hat
      step as ⟨ rem, hrem ⟩
      have hcapall : ∀ k (hk : k < caps.length), sh.val[k]!.val ≤ caps.val[k]!.val :=
        fun m hm => hshc m (by omega)
      have hsp := spares_sum caps.val sh.val (by scalar_tac) hcapall
      step with split_fill_spec caps sh rem 0#usize target.val (by simp) (by scalar_tac) hcapall
        (by scalar_tac) (by simp; omega) as ⟨ out, hout1, hout2, hout3 ⟩
      exact ⟨hout1, hout2, hout3⟩
  · exact ⟨hi, hl, hcap, ha, hat⟩

/-- **`split` never panics.** When it returns, the parts total exactly `min(amount, Σ caps)` and
    none exceeds its cap: no validator is asked to undelegate more than it holds, and a batch
    undelegates all it asked for. (`split_undelegation`, and the governed top-up.) -/
theorem split_spec (caps : Slice Std.U128) (amount : Std.U128) :
    split caps amount ⦃ r => match r with
      | none => True
      | some out => out.length = caps.length ∧
          natSum out.val = min amount.val (natSum caps.val) ∧
          ∀ k (hk : k < caps.length), out.val[k]!.val ≤ caps.val[k]!.val ⦄ := by
  unfold split
  step with sum_loop_spec caps 0#u128 0#usize (by simp) (by simp) as ⟨ o, ho ⟩
  split
  · simp
  · rename_i t
    simp only at ho
    have hT : t.val = natSum caps.val := by rw [ho]; rfl
    split
    · simp
    · rename_i ht0
      have hT0 : t.val ≠ 0 := by scalar_tac
      by_cases hlt : amount < t
      · simp only [hlt, ↓reduceIte, bind_tc_ok, bind_ok]
        step with split_prop_spec caps t amount (alloc.vec.Vec.new Std.U128) 0#u128 0#usize hT hT0
          (by scalar_tac) (by simp) (by simp) (by simp) (by simp [natSum]) (by simp) as ⟨ r, hr ⟩
        match r, hr with
        | none, _ => trivial
        | some out, hr =>
          refine ⟨hr.1, ?_, hr.2.2⟩; rw [hr.2.1, ← hT]; scalar_tac
      · simp only [hlt, ↓reduceIte, bind_tc_ok, bind_ok]
        step with split_prop_spec caps t t (alloc.vec.Vec.new Std.U128) 0#u128 0#usize hT hT0
          (le_refl _) (by simp) (by simp) (by simp) (by simp [natSum]) (by simp) as ⟨ r, hr ⟩
        match r, hr with
        | none, _ => trivial
        | some out, hr =>
          refine ⟨hr.1, ?_, hr.2.2⟩; rw [hr.2.1, ← hT]; scalar_tac


/-! ## `allocate_amounts` -/

theorem weighted_parts_loop_spec (amount : Std.U128) (weights : Slice Std.U128) (total_weight : Std.U128) (parts : alloc.vec.Vec Std.U128) (total : Std.U128) (i : Std.Usize)
    (hi : i.val ≤ weights.length) (hl : parts.length = i.val) (ht : natSum parts.val = total.val) :
    weighted_parts_loop amount weights total_weight parts total i ⦃ r => match r with
      | none => True
      | some (out, t) => out.length = weights.length ∧ natSum out.val = t.val ⦄ := by
  unfold weighted_parts_loop
  apply loop.spec_decr_nat (fun (_, _, i) => weights.length - i.val)
    (fun (p, t, i) => i.val ≤ weights.length ∧ p.length = i.val ∧ natSum p.val = t.val)
  · rintro ⟨p, t, k⟩ ⟨hk, hpl, hpt⟩
    unfold weighted_parts_loop.body
    simp only
    split
    · rename_i hklt
      step as ⟨ w, hw ⟩
      unfold weighted
      step with mul_div_total as ⟨ o, ho ⟩
      split
      · simp
      · rename_i pv
        step with add_spec as ⟨ o1, ho1 ⟩
        split
        · simp
        · rename_i tv
          simp only at ho1
          step as ⟨ p1, hp1 ⟩
          step as ⟨ k1, hk1 ⟩
          refine ⟨by scalar_tac, by simp [hp1]; scalar_tac, ?_, by scalar_tac⟩
          rw [hp1]; simp [natSum, List.sum_append] at hpt ⊢; scalar_tac
    · simp only [WP.spec_ok]
      exact ⟨by scalar_tac, hpt⟩
  · exact ⟨hi, hl, ht⟩

theorem fill_parts_loop_spec (rest : Std.U128) (deficits : Slice Std.U128) (gap : Std.U128) (parts : alloc.vec.Vec Std.U128) (total : Std.U128) (i : Std.Usize)
    (hi : i.val ≤ deficits.length) (hl : parts.length = i.val) (ht : natSum parts.val = total.val) :
    fill_parts_loop rest deficits gap parts total i ⦃ r => match r with
      | none => True
      | some (out, t) => out.length = deficits.length ∧ natSum out.val = t.val ⦄ := by
  unfold fill_parts_loop
  apply loop.spec_decr_nat (fun (_, _, i) => deficits.length - i.val)
    (fun (p, t, i) => i.val ≤ deficits.length ∧ p.length = i.val ∧ natSum p.val = t.val)
  · rintro ⟨p, t, k⟩ ⟨hk, hpl, hpt⟩
    unfold fill_parts_loop.body
    simp only
    split
    · rename_i hklt
      step as ⟨ w, hw ⟩
      step with mul_div_total as ⟨ o, ho ⟩
      split
      · simp
      · rename_i pv
        step with add_spec as ⟨ o1, ho1 ⟩
        split
        · simp
        · rename_i tv
          simp only at ho1
          step as ⟨ p1, hp1 ⟩
          step as ⟨ k1, hk1 ⟩
          refine ⟨by scalar_tac, by simp [hp1]; scalar_tac, ?_, by scalar_tac⟩
          rw [hp1]; simp [natSum, List.sum_append] at hpt ⊢; scalar_tac
    · simp only [WP.spec_ok]
      exact ⟨by scalar_tac, hpt⟩
  · exact ⟨hi, hl, ht⟩

theorem top_up_parts_loop_spec (over : Std.U128) (deficits weights : Slice Std.U128) (cw : Std.U128) (parts : alloc.vec.Vec Std.U128) (total : Std.U128) (i : Std.Usize)
    (hw : deficits.length ≤ weights.length) (hi : i.val ≤ deficits.length) (hl : parts.length = i.val) (ht : natSum parts.val = total.val) :
    top_up_parts_loop over deficits weights cw parts total i ⦃ r => match r with
      | none => True
      | some (out, t) => out.length = deficits.length ∧ natSum out.val = t.val ⦄ := by
  unfold top_up_parts_loop
  apply loop.spec_decr_nat (fun (_, _, i) => deficits.length - i.val)
    (fun (p, t, i) => i.val ≤ deficits.length ∧ p.length = i.val ∧ natSum p.val = t.val)
  · rintro ⟨p, t, k⟩ ⟨hk, hpl, hpt⟩
    unfold top_up_parts_loop.body
    simp only
    split
    · rename_i hklt
      step as ⟨ w, hw ⟩
      step with mul_div_total as ⟨ o, ho ⟩
      split
      · simp
      · rename_i ev
        step as ⟨ d, hd ⟩
        step with add_spec as ⟨ o1, ho1 ⟩
        split
        · simp
        · rename_i sv
          step with add_spec as ⟨ o2, ho2 ⟩
          split
          · simp
          · rename_i tv
            simp only at ho2
            step as ⟨ p1, hp1 ⟩
            step as ⟨ k1, hk1 ⟩
            refine ⟨by scalar_tac, by simp [hp1]; scalar_tac, ?_, by scalar_tac⟩
            rw [hp1]; simp [natSum, List.sum_append] at hpt ⊢; scalar_tac
    · simp only [WP.spec_ok]
      exact ⟨by scalar_tac, hpt⟩
  · exact ⟨hi, hl, ht⟩


theorem getElem_le_natSum (l : List Std.U128) (i : Nat) (hi : i < l.length) :
    l[i].val ≤ natSum l := by
  have := natSum_set l i 0#u128 hi
  simp at this; omega

/-- **`allocate_amounts` never panics, and dispatches exactly the deposit**: when it returns, the
    always-included parts and the candidates' parts total `amount`, one part per input. With
    `allocate`'s own guarantees (at most four always-included validators, at most
    `5 - always-included` candidates), at most five validators receive anything. -/
theorem allocate_amounts_spec (amount W : Std.U128) (fw ds ws : Slice Std.U128)
    (hw : ds.length ≤ ws.length) :
    allocate_amounts amount W fw ds ws ⦃ r => match r with
      | none => True
      | some (f, sh) => natSum f.val + natSum sh.val = amount.val ∧
          f.length = fw.length ∧ sh.length = ds.length ⦄ := by
  unfold allocate_amounts weighted_parts
  step with weighted_parts_loop_spec amount fw W (alloc.vec.Vec.new Std.U128) 0#u128 0#usize
    (by simp) (by simp) (by simp [natSum]) as ⟨ o, ho ⟩
  split
  · simp
  · rename_i fx
    obtain ⟨fixed, ft⟩ := fx
    obtain ⟨hfl, hft⟩ := ho
    by_cases h1 : amount.val < ft.val
    · simp [h1]
    · simp [h1]
      step as ⟨ rest, hrest ⟩
      split
      · split
        · simp
        · rename_i hf0
          have hf0' : 0 < fixed.val.length := by scalar_tac
          have hcur := getElem_le_natSum fixed.val 0 hf0'
          step as ⟨ cur, back, hcur', hback ⟩
          step as ⟨ nv, hnv ⟩
          subst hback
          have hset := natSum_set fixed.val 0 nv hf0'
          have hds : ds.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
          refine ⟨?_, by simp; scalar_tac, by simp [hds]⟩
          simp only [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.new]
          rw [hcur'] at hnv
          simp [natSum] at hset hft ⊢; scalar_tac
      · step with sum_loop_spec ds 0#u128 0#usize (by simp) (by simp) as ⟨ og, hog ⟩
        split
        · simp
        · rename_i g
          simp only at hog
          have hfilled : (if rest.val ≤ g.val then fill_parts rest ds g else do
              let o2 ← sum ws
              match o2 with
              | none => ok none
              | some chosen_weight =>
                let i1 ← rest - g
                top_up_parts i1 ds ws chosen_weight) ⦃ r => match r with
              | none => True
              | some (out, t) => out.length = ds.length ∧ natSum out.val = t.val ⦄ := by
            split
            · unfold fill_parts
              exact fill_parts_loop_spec rest ds g (alloc.vec.Vec.new Std.U128) 0#u128 0#usize
                (by simp) (by simp) (by simp [natSum])
            · step with sum_loop_spec ws 0#u128 0#usize (by simp) (by simp) as ⟨ ow, how ⟩
              split
              · simp
              · step as ⟨ ov, hov ⟩
                unfold top_up_parts
                exact top_up_parts_loop_spec ov ds ws _ (alloc.vec.Vec.new Std.U128) 0#u128 0#usize
                  hw (by simp) (by simp) (by simp [natSum])
          step with hfilled as ⟨ fl, hfl2 ⟩
          rcases fl with _ | ⟨shares, disp⟩
          · simp
          · obtain ⟨hsl, hsd⟩ := hfl2
            by_cases h4 : rest.val < disp.val
            · simp [h4]
            · simp [h4]
              step as ⟨ left, hleft ⟩
              have hs0 : 0 < shares.val.length := by scalar_tac
              have hcur := getElem_le_natSum shares.val 0 hs0
              step as ⟨ cur, back, hcur', hback ⟩
              step as ⟨ nv, hnv ⟩
              subst hback
              have hset := natSum_set shares.val 0 nv hs0
              refine ⟨?_, hfl, by simp; scalar_tac⟩
              simp only [alloc.vec.Vec.set_val_eq]
              rw [hcur'] at hnv; scalar_tac


/-! ## Pricing, payouts and processing -/

/-- `mint` computes `Shares.lean`'s mint, `amount * supply / basis`, so a deposit is never minted
    more than it is worth (`Vatom.stake_never_overpays`), and never panics. -/
theorem mint_spec (amount supply basis : Std.U128) :
    mint amount supply basis ⦃ r => match r with
      | some x => x.val = amount.val * supply.val / basis.val ∧ x.val * basis.val ≤ amount.val * supply.val
      | none => basis.val = 0 ∨ Std.U128.max < amount.val * supply.val ⦄ := by
  unfold mint
  step with mul_div_total as ⟨ o, ho ⟩
  split <;> simp_all
  exact Nat.div_mul_le_self _ _

/-- `redeem_due` computes `receipt * basis / supply`, so a redemption is never owed more than its
    vATOM is worth (`Vatom.redeem_never_overpays`), and never panics. -/
theorem redeem_due_spec (receipt basis supply : Std.U128) :
    redeem_due receipt basis supply ⦃ r => match r with
      | some x => x.val = receipt.val * basis.val / supply.val ∧ x.val * supply.val ≤ receipt.val * basis.val
      | none => supply.val = 0 ∨ Std.U128.max < receipt.val * basis.val ⦄ := by
  unfold redeem_due
  step with mul_div_total as ⟨ o, ho ⟩
  split <;> simp_all
  exact Nat.div_mul_le_self _ _

/-- `ratio` is `Decimal::from_ratio`: `numerator * 10^18 / denominator`, or 1.0 on a zero
    denominator. Never panics. -/
theorem ratio_spec (n d : Std.U128) :
    ratio n d ⦃ r => match r with
      | some x => (d.val = 0 ∧ x.val = DECIMAL.val) ∨ (d.val ≠ 0 ∧ x.val = n.val * DECIMAL.val / d.val)
      | none => d.val ≠ 0 ∧ Std.U128.max < n.val * DECIMAL.val ⦄ := by
  unfold ratio
  split
  · simp_all
  · step with mul_div_total as ⟨ o, ho ⟩
    split <;> simp_all

/-- `pay` is `units.mul_floor(ratio)`: `units * ratio / 10^18`. Never panics. Together with
    `ratio_spec` this is exactly `Payout.lean`'s `pay (ratio R T) u`, so no claim is paid more than
    its exact share (`Vatom.Payout.pay_le_share`). -/
theorem pay_spec (units r : Std.U128) :
    pay units r ⦃ o => match o with
      | some x => x.val = units.val * r.val / DECIMAL.val
      | none => Std.U128.max < units.val * r.val ⦄ := by
  unfold pay
  step with mul_div_total as ⟨ o, ho ⟩
  have : DECIMAL.val ≠ 0 := by simp [DECIMAL]
  split <;> simp_all

/-- `claim_payout`: the last claim of a batch takes everything left; any other is paid its
    rounded share, capped at what is left. Never panics, never pays more than is left. -/
theorem claim_payout_spec (claimed request : Std.U32) (unclaimed units r : Std.U128) :
    claim_payout claimed request unclaimed units r ⦃ o => match o with
      | some x => x.val ≤ unclaimed.val ∧
          (request.val ≤ claimed.val + 1 → x = unclaimed) ∧
          (claimed.val + 1 < request.val → x.val = min (units.val * r.val / DECIMAL.val) unclaimed.val)
      | none => claimed.val + 1 < request.val ∧ Std.U128.max < units.val * r.val ⦄ := by
  unfold claim_payout
  have hm32 : Std.U32.max = Std.U32.rMax := by rw [Std.U32.max_eq]; rfl
  split
  · rename_i hmax
    have hc : claimed.val = Std.U32.rMax := by scalar_tac
    simp only [bind_tc_ok, bind_ok]
    split
    · simp only [WP.spec_ok]
      exact ⟨le_refl _, fun _ => trivial, fun h => absurd h (by scalar_tac)⟩
    · exfalso; scalar_tac
  · step as ⟨ nx, hnx ⟩
    split
    · simp only [WP.spec_ok]
      exact ⟨le_refl _, fun _ => trivial, fun h => absurd h (by scalar_tac)⟩
    · step with pay_spec as ⟨ o, ho ⟩
      split
      · simp only [WP.spec_ok]; exact ⟨by scalar_tac, ho⟩
      · rename_i pv
        simp only at ho
        split
        · simp only [WP.spec_ok]
          exact ⟨by scalar_tac, fun h => absurd h (by scalar_tac), fun _ => by rw [← ho]; scalar_tac⟩
        · simp only [WP.spec_ok]
          exact ⟨le_refl _, fun _ => trivial, fun _ => by rw [← ho]; scalar_tac⟩

/-- `join_units`: a request joins at the batch's current backing per unit. Never panics. -/
theorem join_units_spec (due before backing : Std.U128) :
    join_units due before backing ⦃ r => match r with
      | some x => (before.val = 0 → x = due) ∧
          (before.val ≠ 0 → x.val = due.val * before.val / max backing.val 1)
      | none => before.val ≠ 0 ∧ Std.U128.max < due.val * before.val ⦄ := by
  unfold join_units
  split
  · simp_all
  · split
    · step with mul_div_total as ⟨ o, ho ⟩
      split <;> simp_all
    · step with mul_div_total as ⟨ o, ho ⟩
      split <;> simp_all
      congr 1; scalar_tac

/-- `process_split`: the batch undelegates `backing * min(delegated, combined) / combined` and the
    pool keeps the rest. Never panics, for any input. -/
theorem process_split_spec (pooled backing delegated : Std.U128) :
    process_split pooled backing delegated ⦃ r => match r with
      | none => True
      | some (p, u) => p.val + u.val = min delegated.val (pooled.val + backing.val) ∧
          u.val ≤ backing.val ⦄ := by
  unfold process_split
  step with add_spec as ⟨ o, ho ⟩
  split
  · simp
  · rename_i c
    simp only at ho
    split
    · rename_i hlt
      simp only [bind_ok]
      split
      · simp only [WP.spec_ok]; scalar_tac
      · step with mul_div_total as ⟨ o1, ho1 ⟩
        split
        · simp
        · rename_i u
          obtain ⟨_, hu⟩ := ho1
          have hle : u.val ≤ delegated.val := by
            rw [hu]; exact share_le _ _ _ (by scalar_tac)
          have hub : u.val ≤ backing.val := by
            rw [hu]; apply Nat.div_le_of_le_mul
            calc backing.val * delegated.val ≤ backing.val * c.val := Nat.mul_le_mul_left _ (by scalar_tac)
              _ = c.val * backing.val := Nat.mul_comm _ _
          step as ⟨ p, hp ⟩
          constructor <;> scalar_tac
    · rename_i hlt
      simp only [bind_ok]
      split
      · simp only [WP.spec_ok]; scalar_tac
      · step with mul_div_total as ⟨ o1, ho1 ⟩
        split
        · simp
        · rename_i u
          obtain ⟨_, hu⟩ := ho1
          have hle : u.val ≤ c.val := by
            rw [hu]; exact share_le _ _ _ (by scalar_tac)
          have hub : u.val ≤ backing.val := by
            rw [hu]; apply Nat.div_le_of_le_mul
            calc backing.val * c.val ≤ backing.val * c.val := Nat.mul_le_mul_left _ (by scalar_tac)
              _ = c.val * backing.val := Nat.mul_comm _ _
          step as ⟨ p, hp ⟩
          constructor <;> scalar_tac

/-- `unvested` never panics, and the still-locked part never exceeds the lump. -/
theorem unvested_spec (vesting : Std.U128) (started now window : Std.U64) :
    unvested vesting started now window ⦃ r => match r with
      | some x => x.val ≤ vesting.val
      | none => True ⦄ := by
  unfold unvested
  have hm64 : Std.U64.max = Std.U64.rMax := by rw [Std.U64.max_eq]; rfl
  split
  · simp
  · split
    · simp
    · step as ⟨ m, hm ⟩
      split
      · simp only [bind_tc_ok, bind_ok]
        split
        · simp
        · step as ⟨ d, hd ⟩
          split
          · simp only [bind_tc_ok, bind_ok]
            step as ⟨ a, ha ⟩
            step as ⟨ b, hb ⟩
            step with mul_div_total as ⟨ o, ho ⟩
            rcases o with _ | x
            · trivial
            · obtain ⟨_, hx⟩ := ho
              simp only
              rw [hx]; apply Nat.div_le_of_le_mul
              have hab : a.val ≤ b.val := by
                simp only [ha, hb, U64.cast_U128_val_eq]; scalar_tac
              calc vesting.val * a.val ≤ vesting.val * b.val := Nat.mul_le_mul_left _ hab
                _ = b.val * vesting.val := Nat.mul_comm _ _
          · simp only [bind_tc_ok, bind_ok]
            step as ⟨ a, ha ⟩
            step as ⟨ b, hb ⟩
            step with mul_div_total as ⟨ o, ho ⟩
            rcases o with _ | x
            · trivial
            · obtain ⟨_, hx⟩ := ho
              simp only
              rw [hx]; apply Nat.div_le_of_le_mul
              have hab : a.val ≤ b.val := by
                simp only [ha, hb, U64.cast_U128_val_eq]; scalar_tac
              calc vesting.val * a.val ≤ vesting.val * b.val := Nat.mul_le_mul_left _ hab
                _ = b.val * vesting.val := Nat.mul_comm _ _
      · step as ⟨ e, he ⟩
        split
        · simp
        · step as ⟨ d, hd ⟩
          split
          · simp only [bind_tc_ok, bind_ok]
            step as ⟨ a, ha ⟩
            step as ⟨ b, hb ⟩
            step with mul_div_total as ⟨ o, ho ⟩
            rcases o with _ | x
            · trivial
            · obtain ⟨_, hx⟩ := ho
              simp only
              rw [hx]; apply Nat.div_le_of_le_mul
              have hab : a.val ≤ b.val := by
                simp only [ha, hb, U64.cast_U128_val_eq]; scalar_tac
              calc vesting.val * a.val ≤ vesting.val * b.val := Nat.mul_le_mul_left _ hab
                _ = b.val * vesting.val := Nat.mul_comm _ _
          · simp only [bind_tc_ok, bind_ok]
            step as ⟨ a, ha ⟩
            step as ⟨ b, hb ⟩
            step with mul_div_total as ⟨ o, ho ⟩
            rcases o with _ | x
            · trivial
            · obtain ⟨_, hx⟩ := ho
              simp only
              rw [hx]; apply Nat.div_le_of_le_mul
              have hab : a.val ≤ b.val := by
                simp only [ha, hb, U64.cast_U128_val_eq]; scalar_tac
              calc vesting.val * a.val ≤ vesting.val * b.val := Nat.mul_le_mul_left _ hab
                _ = b.val * vesting.val := Nat.mul_comm _ _

/-! ## Liveness: valid inputs always return a result

The specifications above say what a function returns *if* it returns `some`. A `none` reverts the
call with `Overflow`. These theorems show that for every realistic input (amounts and weights below
2^64, so all ATOM in existence with room to spare, and at most 64 entries) `none` cannot happen. -/

theorem natSum_le_len_mul (l : List Std.U128) (B : Nat) (h : ∀ x ∈ l, x.val < B) :
    natSum l ≤ l.length * B := by
  induction l with
  | nil => simp [natSum]
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp [natSum] at this ⊢; rw [Nat.succ_mul]; omega

/-- The always-included pass, live: never `none`, its total never exceeds `amount` when the
    weights total at most `W`, and each part is exactly `amount * w / W`. -/
theorem weighted_parts_live (amount : Std.U128) (ws : Slice Std.U128) (W : Std.U128)
    (parts : alloc.vec.Vec Std.U128) (total : Std.U128) (i : Std.Usize)
    (hW : 0 < W.val) (hsum : natSum ws.val ≤ W.val) (ha : amount.val < B64)
    (hw : ∀ x ∈ ws.val, x.val < B64)
    (hi : i.val ≤ ws.length) (hl : parts.length = i.val) (ht : natSum parts.val = total.val)
    (htw : total.val * W.val ≤ amount.val * natSum (ws.val.take i.val))
    (hp : ∀ k (hk : k < i.val), parts.val[k]!.val = amount.val * ws.val[k]!.val / W.val) :
    weighted_parts_loop amount ws W parts total i ⦃ r => ∃ out t, r = some (out, t) ∧
      out.length = ws.length ∧ natSum out.val = t.val ∧ t.val ≤ amount.val ∧
      ∀ k (hk : k < ws.length), out.val[k]!.val = amount.val * ws.val[k]!.val / W.val ⦄ := by
  have hmax := max_ge
  unfold weighted_parts_loop
  apply loop.spec_decr_nat (fun (_, _, i) => ws.length - i.val)
    (fun (p, t, i) => i.val ≤ ws.length ∧ p.length = i.val ∧ natSum p.val = t.val ∧
      t.val * W.val ≤ amount.val * natSum (ws.val.take i.val) ∧
      ∀ k (hk : k < i.val), p.val[k]!.val = amount.val * ws.val[k]!.val / W.val)
  · rintro ⟨p, t, k⟩ ⟨hk, hpl, hpt, htk, hpk⟩
    unfold weighted_parts_loop.body
    simp only
    split
    · rename_i hklt
      have hkc : k.val < ws.val.length := by scalar_tac
      step as ⟨ w, hwv ⟩
      have hwlt : w.val < B64 := by rw [hwv]; exact hw _ (List.getElem_mem hkc)
      have hfit : amount.val * w.val ≤ Std.U128.max := by
        have := Nat.mul_lt_mul_of_lt_of_lt ha hwlt
        unfold B64 at *; omega
      unfold weighted
      step with mul_div_total as ⟨ o, ho ⟩
      rcases o with _ | sv
      · simp only at ho; exfalso; rcases ho with h | h <;> omega
      · obtain ⟨_, hsv⟩ := ho
        have hpre := natSum_take_succ ws.val k.val hkc
        have hsT : sv.val * W.val ≤ amount.val * w.val := by rw [hsv]; exact Nat.div_mul_le_self _ _
        have hnew : (t.val + sv.val) * W.val ≤ amount.val * natSum (ws.val.take (k.val + 1)) := by
          rw [hpre, ← hwv, Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add htk hsT
        have htle : natSum (ws.val.take (k.val + 1)) ≤ W.val := by
          have : natSum (ws.val.take (k.val + 1)) ≤ natSum ws.val := by
            unfold natSum; rw [List.map_take]; exact sum_take_le _ _
          omega
        have hbound : t.val + sv.val ≤ amount.val := by
          apply Nat.le_of_mul_le_mul_right _ hW
          calc (t.val + sv.val) * W.val ≤ amount.val * natSum (ws.val.take (k.val + 1)) := hnew
            _ ≤ amount.val * W.val := Nat.mul_le_mul_left _ htle
        step with add_spec as ⟨ o1, ho1 ⟩
        rcases o1 with _ | tv
        · simp only at ho1; exfalso; unfold B64 at *; omega
        · simp only at ho1
          step as ⟨ p1, hp1 ⟩
          step as ⟨ k1, hk1 ⟩
          refine ⟨by scalar_tac, by simp [hp1]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
          · rw [hp1]; simp [natSum, List.sum_append] at hpt ⊢; scalar_tac
          · rw [hk1, ho1]; exact hnew
          · intro m hm
            rw [hp1]
            by_cases hmk : m = k.val
            · subst hmk
              have hlen : p.val.length = k.val := by scalar_tac
              rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
                List.getElem?_append_right (by omega), List.getElem?_eq_getElem hkc]
              simp [hlen, hsv, hwv]
            · have hmk' : m < k.val := by scalar_tac
              have := hpk m hmk'
              rw [List.getElem!_eq_getElem?_getD] at this ⊢
              rw [List.getElem?_append_left (by scalar_tac)]; exact this
    · rename_i hge
      simp only [WP.spec_ok]
      have hkk : k.val = ws.length := by scalar_tac
      refine ⟨p, t, rfl, by scalar_tac, hpt, ?_, fun m hm => hpk m (by omega)⟩
      apply Nat.le_of_mul_le_mul_right _ hW
      calc t.val * W.val ≤ amount.val * natSum (ws.val.take k.val) := htk
        _ ≤ amount.val * W.val := by
          apply Nat.mul_le_mul_left
          rw [hkk, List.take_of_length_le (by simp)]; exact hsum
  · exact ⟨hi, hl, ht, htw, hp⟩

/-- The proportional fill, live: never `none`, and its total never exceeds `rest` when the
    deficits total `gap`. -/
theorem fill_parts_live (rest : Std.U128) (ds : Slice Std.U128) (gap : Std.U128)
    (parts : alloc.vec.Vec Std.U128) (total : Std.U128) (i : Std.Usize)
    (hg : 0 < gap.val) (hgs : natSum ds.val = gap.val) (hr : rest.val < B64)
    (hd : ∀ x ∈ ds.val, x.val < B64)
    (hi : i.val ≤ ds.length) (hl : parts.length = i.val) (ht : natSum parts.val = total.val)
    (htw : total.val * gap.val ≤ rest.val * natSum (ds.val.take i.val)) :
    fill_parts_loop rest ds gap parts total i ⦃ r => ∃ out t, r = some (out, t) ∧
      out.length = ds.length ∧ natSum out.val = t.val ∧ t.val ≤ rest.val ⦄ := by
  have hmax := max_ge
  unfold fill_parts_loop
  apply loop.spec_decr_nat (fun (_, _, i) => ds.length - i.val)
    (fun (p, t, i) => i.val ≤ ds.length ∧ p.length = i.val ∧ natSum p.val = t.val ∧
      t.val * gap.val ≤ rest.val * natSum (ds.val.take i.val))
  · rintro ⟨p, t, k⟩ ⟨hk, hpl, hpt, htk⟩
    unfold fill_parts_loop.body
    simp only
    split
    · rename_i hklt
      have hkc : k.val < ds.val.length := by scalar_tac
      step as ⟨ d, hdv ⟩
      have hdlt : d.val < B64 := by rw [hdv]; exact hd _ (List.getElem_mem hkc)
      have hfit : rest.val * d.val ≤ Std.U128.max := by
        have := Nat.mul_lt_mul_of_lt_of_lt hr hdlt
        unfold B64 at *; omega
      step with mul_div_total as ⟨ o, ho ⟩
      rcases o with _ | sv
      · simp only at ho; exfalso; rcases ho with h | h <;> omega
      · obtain ⟨_, hsv⟩ := ho
        have hpre := natSum_take_succ ds.val k.val hkc
        have hsT : sv.val * gap.val ≤ rest.val * d.val := by rw [hsv]; exact Nat.div_mul_le_self _ _
        have hnew : (t.val + sv.val) * gap.val ≤ rest.val * natSum (ds.val.take (k.val + 1)) := by
          rw [hpre, ← hdv, Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add htk hsT
        have htle : natSum (ds.val.take (k.val + 1)) ≤ gap.val := by
          have : natSum (ds.val.take (k.val + 1)) ≤ natSum ds.val := by
            unfold natSum; rw [List.map_take]; exact sum_take_le _ _
          omega
        have hbound : t.val + sv.val ≤ rest.val := by
          apply Nat.le_of_mul_le_mul_right _ hg
          calc (t.val + sv.val) * gap.val ≤ rest.val * natSum (ds.val.take (k.val + 1)) := hnew
            _ ≤ rest.val * gap.val := Nat.mul_le_mul_left _ htle
        step with add_spec as ⟨ o1, ho1 ⟩
        rcases o1 with _ | tv
        · simp only at ho1; exfalso; unfold B64 at *; omega
        · simp only at ho1
          step as ⟨ p1, hp1 ⟩
          step as ⟨ k1, hk1 ⟩
          refine ⟨by scalar_tac, by simp [hp1]; scalar_tac, ?_, ?_, by scalar_tac⟩
          · rw [hp1]; simp [natSum, List.sum_append] at hpt ⊢; scalar_tac
          · rw [hk1, ho1]; exact hnew
    · rename_i hge
      simp only [WP.spec_ok]
      have hkk : k.val = ds.length := by scalar_tac
      refine ⟨p, t, rfl, by scalar_tac, hpt, ?_⟩
      apply Nat.le_of_mul_le_mul_right _ hg
      calc t.val * gap.val ≤ rest.val * natSum (ds.val.take k.val) := htk
        _ ≤ rest.val * gap.val := by
          apply Nat.mul_le_mul_left
          rw [hkk, List.take_of_length_le (by simp)]; omega
  · exact ⟨hi, hl, ht, htw⟩

/-- Closing every gap and spreading the rest by weight, live: never `none`, and its total never
    exceeds the deficits plus `over` when the weights total `cw`. -/
theorem top_up_parts_live (over : Std.U128) (ds ws : Slice Std.U128) (cw : Std.U128)
    (parts : alloc.vec.Vec Std.U128) (total : Std.U128) (i : Std.Usize) (E : Nat)
    (hc : 0 < cw.val) (hcs : natSum ws.val = cw.val) (ho : over.val < B64)
    (hd : ∀ x ∈ ds.val, x.val < B64) (hw : ∀ x ∈ ws.val, x.val < B64)
    (hlen : ds.length ≤ ws.length) (h64 : ds.length ≤ 64)
    (hi : i.val ≤ ds.length) (hl : parts.length = i.val) (ht : natSum parts.val = total.val)
    (hE : total.val = natSum (ds.val.take i.val) + E)
    (hEw : E * cw.val ≤ over.val * natSum (ws.val.take i.val)) :
    top_up_parts_loop over ds ws cw parts total i ⦃ r => ∃ out t, r = some (out, t) ∧
      out.length = ds.length ∧ natSum out.val = t.val ∧ t.val ≤ natSum ds.val + over.val ⦄ := by
  have hmax := max_ge
  have hdsum := natSum_le_len_mul ds.val B64 hd
  unfold top_up_parts_loop
  apply loop.spec_decr_nat (fun (_, _, i) => ds.length - i.val)
    (fun (p, t, i) => i.val ≤ ds.length ∧ p.length = i.val ∧ natSum p.val = t.val ∧
      ∃ e, t.val = natSum (ds.val.take i.val) + e ∧ e * cw.val ≤ over.val * natSum (ws.val.take i.val))
  · rintro ⟨p, t, k⟩ ⟨hk, hpl, hpt, e, hte, hew⟩
    have hwsum : natSum (ws.val.take k.val) ≤ cw.val := by
      have : natSum (ws.val.take k.val) ≤ natSum ws.val := by
        unfold natSum; rw [List.map_take]; exact sum_take_le _ _
      omega
    have hele : e ≤ over.val := by
      apply Nat.le_of_mul_le_mul_right _ hc
      calc e * cw.val ≤ over.val * natSum (ws.val.take k.val) := hew
        _ ≤ over.val * cw.val := Nat.mul_le_mul_left _ hwsum
    unfold top_up_parts_loop.body
    simp only
    split
    · rename_i hklt
      have hkc : k.val < ds.val.length := by scalar_tac
      have hkw : k.val < ws.val.length := by scalar_tac
      step as ⟨ w, hwv ⟩
      have hwlt : w.val < B64 := by rw [hwv]; exact hw _ (List.getElem_mem hkw)
      have hfit : over.val * w.val ≤ Std.U128.max := by
        have := Nat.mul_lt_mul_of_lt_of_lt ho hwlt
        unfold B64 at *; omega
      step with mul_div_total as ⟨ o, hov ⟩
      rcases o with _ | ev
      · simp only at hov; exfalso; rcases hov with h | h <;> omega
      · obtain ⟨_, hev⟩ := hov
        have heT : ev.val * cw.val ≤ over.val * w.val := by rw [hev]; exact Nat.div_mul_le_self _ _
        step as ⟨ d, hdv ⟩
        have hdlt : d.val < B64 := by rw [hdv]; exact hd _ (List.getElem_mem hkc)
        have hevle : ev.val ≤ over.val := by
          rw [hev]; apply Nat.div_le_of_le_mul
          have : w.val ≤ cw.val := by
            have := natSum_take_succ ws.val k.val hkw
            have h2 : natSum (ws.val.take (k.val + 1)) ≤ natSum ws.val := by
              unfold natSum; rw [List.map_take]; exact sum_take_le _ _
            rw [← hwv] at this; omega
          calc over.val * w.val ≤ over.val * cw.val := Nat.mul_le_mul_left _ this
            _ = cw.val * over.val := Nat.mul_comm _ _
        step with add_spec as ⟨ o1, ho1 ⟩
        rcases o1 with _ | sv
        · simp only at ho1; exfalso; unfold B64 at *; omega
        · simp only at ho1
          have hpd := natSum_take_succ ds.val k.val hkc
          have hpw := natSum_take_succ ws.val k.val hkw
          have hdtake : natSum (ds.val.take (k.val + 1)) ≤ natSum ds.val := by
            unfold natSum; rw [List.map_take]; exact sum_take_le _ _
          have hnewE : (e + ev.val) * cw.val ≤ over.val * natSum (ws.val.take (k.val + 1)) := by
            rw [hpw, ← hwv, Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add hew heT
          have heE : e + ev.val ≤ over.val := by
            apply Nat.le_of_mul_le_mul_right _ hc
            calc (e + ev.val) * cw.val ≤ over.val * natSum (ws.val.take (k.val + 1)) := hnewE
              _ ≤ over.val * cw.val := by
                apply Nat.mul_le_mul_left
                have : natSum (ws.val.take (k.val + 1)) ≤ natSum ws.val := by
                  unfold natSum; rw [List.map_take]; exact sum_take_le _ _
                omega
          have hB := B64_eq
          have hds64 : natSum ds.val ≤ 64 * B64 :=
            hdsum.trans (Nat.mul_le_mul_right _ (by simpa using h64))
          have hdk : d.val = (ds.val[k.val]).val := by rw [hdv]
          have hts : t.val + sv.val ≤ natSum ds.val + over.val := by
            rw [hte, ho1]; omega
          step with add_spec as ⟨ o2, ho2 ⟩
          rcases o2 with _ | tv
          · simp only at ho2; exfalso; rw [hB] at hds64 ho hmax; omega
          · simp only at ho2
            step as ⟨ p1, hp1 ⟩
            step as ⟨ k1, hk1 ⟩
            refine ⟨by scalar_tac, by simp [hp1]; scalar_tac, ?_, ⟨e + ev.val, ?_, ?_⟩, by scalar_tac⟩
            · rw [hp1]; simp [natSum, List.sum_append] at hpt ⊢; scalar_tac
            · rw [hk1, ho2, ho1, hte, hpd, ← hdv]; omega
            · rw [hk1]; exact hnewE
    · rename_i hge
      simp only [WP.spec_ok]
      have hkk : k.val = ds.length := by scalar_tac
      refine ⟨p, t, rfl, by scalar_tac, hpt, ?_⟩
      rw [hte, hkk, List.take_of_length_le (by simp)]; omega
  · exact ⟨hi, hl, ht, E, hE, hEw⟩

theorem natSum_pos (l : List Std.U128) (hne : l ≠ []) (h : ∀ x ∈ l, 0 < x.val) : 0 < natSum l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x l => have := h x (by simp); simp [natSum]; omega

/-- **`allocate_amounts` always returns for a valid deposit**, dispatches exactly the deposit, and
    pays each always-included validator exactly `amount * weight / W`. "Valid" is what `allocate`
    guarantees by construction: the always-included weights are among the eligible ones, every
    candidate has a positive deficit and weight, there is someone to receive the deposit, and at
    most five recipients. Amounts below 2^64 cover all ATOM. -/
theorem allocate_amounts_live (amount W : Std.U128) (fw ds ws : Slice Std.U128)
    (hW : 0 < W.val) (hfw : natSum fw.val ≤ W.val) (ha : amount.val < B64)
    (hfwb : ∀ x ∈ fw.val, x.val < B64)
    (hd : ∀ x ∈ ds.val, 0 < x.val ∧ x.val < B64) (hw : ∀ x ∈ ws.val, 0 < x.val ∧ x.val < B64)
    (hlen : ds.length = ws.length) (h64 : ds.length ≤ 64) (hne : ds.length = 0 → fw.length ≠ 0) :
    allocate_amounts amount W fw ds ws ⦃ r => ∃ f sh, r = some (f, sh) ∧
      natSum f.val + natSum sh.val = amount.val ∧ f.length = fw.length ∧ sh.length = ds.length ∧
      (ds.length ≠ 0 → ∀ k (hk : k < fw.length), f.val[k]!.val = amount.val * fw.val[k]!.val / W.val) ⦄ := by
  have hmax := max_ge
  have hB := B64_eq
  have hdB : ∀ x ∈ ds.val, x.val < B64 := fun x hx => (hd x hx).2
  have hwB : ∀ x ∈ ws.val, x.val < B64 := fun x hx => (hw x hx).2
  have hds64 : natSum ds.val ≤ 64 * B64 :=
    (natSum_le_len_mul ds.val B64 hdB).trans (Nat.mul_le_mul_right _ (by simpa using h64))
  have hws64 : natSum ws.val ≤ 64 * B64 :=
    (natSum_le_len_mul ws.val B64 hwB).trans (Nat.mul_le_mul_right _
      (by simp only [Slice.length] at hlen h64; omega))
  unfold allocate_amounts weighted_parts
  step with weighted_parts_live amount fw W (alloc.vec.Vec.new Std.U128) 0#u128 0#usize hW hfw ha hfwb
    (by simp) (by simp) (by simp [natSum]) (by simp) (by simp)
    as ⟨ o, fixed, ft, hoeq, hfl, hft, hftle, hfx ⟩
  subst hoeq
  by_cases h1 : amount.val < ft.val
  · exfalso; omega
  · simp [h1]
    step as ⟨ rest, hrest ⟩
    split
    · rename_i hds0
      have hfw0 : fw.length ≠ 0 := hne (by scalar_tac)
      split
      · exfalso; scalar_tac
      · have hf0' : 0 < fixed.val.length := by scalar_tac
        have hcur := getElem_le_natSum fixed.val 0 hf0'
        step as ⟨ cur, back, hcur', hback ⟩
        step as ⟨ nv, hnv ⟩
        subst hback
        have hset := natSum_set fixed.val 0 nv hf0'
        have hds : ds.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
        refine ⟨_, _, rfl, ?_, by simp; scalar_tac, by simp [hds], fun h => absurd (by simp [hds]) h⟩
        simp only [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.new]
        rw [hcur'] at hnv
        simp [natSum] at hset hft ⊢; scalar_tac
    · rename_i hds
      have hdsne : ds.val ≠ [] := by intro e; apply hds; scalar_tac
      have hgpos := natSum_pos ds.val hdsne (fun x hx => (hd x hx).1)
      step with sum_loop_spec ds 0#u128 0#usize (by simp) (by simp) as ⟨ og, hog ⟩
      rcases og with _ | g
      · simp only at hog; exfalso; rw [hB] at hds64 hmax
        have : natSum ds.val = (ds.val.map (·.val)).sum := rfl
        omega
      · simp only at hog
        have hgv : g.val = natSum ds.val := hog
        have hfilled : (if rest.val ≤ g.val then fill_parts rest ds g else do
            let o2 ← sum ws
            match o2 with
            | none => ok none
            | some chosen_weight =>
              let i1 ← rest - g
              top_up_parts i1 ds ws chosen_weight) ⦃ r => ∃ out t, r = some (out, t) ∧
              out.length = ds.length ∧ natSum out.val = t.val ∧ t.val ≤ rest.val ⦄ := by
          split
          · unfold fill_parts
            exact fill_parts_live rest ds g (alloc.vec.Vec.new Std.U128) 0#u128 0#usize
              (by omega) hgv.symm (by scalar_tac) hdB (by simp) (by simp) (by simp [natSum]) (by simp)
          · rename_i hgt
            have hwsne : ws.val ≠ [] := by intro e; apply hdsne; apply List.eq_nil_of_length_eq_zero; scalar_tac
            have hcpos := natSum_pos ws.val hwsne (fun x hx => (hw x hx).1)
            step with sum_loop_spec ws 0#u128 0#usize (by simp) (by simp) as ⟨ ow, how ⟩
            rcases ow with _ | cw
            · simp only at how; exfalso; rw [hB] at hws64 hmax
              have : natSum ws.val = (ws.val.map (·.val)).sum := rfl
              omega
            · simp only at how
              step as ⟨ ov, hov ⟩
              unfold top_up_parts
              have hcwv : cw.val = natSum ws.val := how
              step with top_up_parts_live ov ds ws cw (alloc.vec.Vec.new Std.U128) 0#u128 0#usize 0
                (by omega) hcwv.symm (by scalar_tac) hdB hwB (by scalar_tac) h64 (by simp) (by simp)
                (by simp [natSum]) (by simp [natSum]) (by simp) as ⟨ r, out, t, hreq, h1, h2, h3 ⟩
              subst hreq
              exact ⟨out, t, rfl, h1, h2, by scalar_tac⟩
        step with hfilled as ⟨ fl, shares, disp, hfleq, hsl, hsd, hdle ⟩
        subst hfleq
        by_cases h4 : rest.val < disp.val
        · exfalso; omega
        · simp [h4]
          step as ⟨ left, hleft ⟩
          have hs0 : 0 < shares.val.length := by scalar_tac
          have hcur := getElem_le_natSum shares.val 0 hs0
          step as ⟨ cur, back, hcur', hback ⟩
          step as ⟨ nv, hnv ⟩
          subst hback
          have hset := natSum_set shares.val 0 nv hs0
          refine ⟨_, _, rfl, ?_, hfl, by simp; scalar_tac, fun _ k hk => by
            have := hfx k (by simpa using hk)
            simpa [List.getElem!_eq_getElem?_getD] using this⟩
          simp only [alloc.vec.Vec.set_val_eq]
          rw [hcur'] at hnv; scalar_tac

/-- The proportional pass of `split`, live: with the target and every cap below 2^64 it always
    returns. -/
theorem split_prop_live (caps : Slice Std.U128) (total target : Std.U128)
    (sh : alloc.vec.Vec Std.U128) (acc : Std.U128) (i : Std.Usize)
    (hT : total.val = natSum caps.val) (hT0 : total.val ≠ 0) (htg : target.val ≤ total.val)
    (htB : target.val < B64) (hcB : ∀ x ∈ caps.val, x.val < B64)
    (hi : i.val ≤ caps.length) (hl : sh.length = i.val)
    (hcap : ∀ k (hk : k < i.val), sh.val[k]!.val ≤ caps.val[k]!.val)
    (ha : natSum sh.val = acc.val)
    (hat : acc.val * total.val ≤ target.val * natSum (caps.val.take i.val)) :
    split_loop0 caps total target sh acc i ⦃ r => ∃ out, r = some out ∧
      out.length = caps.length ∧ natSum out.val = target.val ∧
      ∀ k (hk : k < caps.length), out.val[k]!.val ≤ caps.val[k]!.val ⦄ := by
  unfold split_loop0
  apply loop.spec_decr_nat (fun (_, _, i) => caps.length - i.val)
    (fun (sh, alloc, i) => i.val ≤ caps.length ∧ sh.length = i.val ∧
      (∀ k (hk : k < i.val), sh.val[k]!.val ≤ caps.val[k]!.val) ∧
      natSum sh.val = alloc.val ∧
      alloc.val * total.val ≤ target.val * natSum (caps.val.take i.val))
  · rintro ⟨sh, a, k⟩ ⟨hk, hshl, hshc, hsa, hat⟩
    unfold split_loop0.body
    simp only
    split
    · rename_i hklt
      have hkc : k.val < caps.val.length := by scalar_tac
      step as ⟨ c, hc ⟩
      step with mul_div_total as ⟨ o, ho ⟩
      split
      · exfalso
        have hcB' : c.val < B64 := by rw [hc]; exact hcB _ (List.getElem_mem hkc)
        have := mul_fits target.val c.val htB hcB'
        rcases ho with h | h <;> scalar_tac
      · rename_i sv
        obtain ⟨_, hsv⟩ := ho
        -- s * total ≤ target * c, and s ≤ c because target ≤ total.
        have hsT : sv.val * total.val ≤ target.val * c.val := by
          rw [hsv]; exact Nat.div_mul_le_self _ _
        have hsc : sv.val ≤ c.val := by
          rw [hsv]; apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm total.val c.val, Nat.mul_comm target.val c.val]
          exact Nat.mul_le_mul_left _ htg
        have hpre := natSum_take_succ caps.val k.val hkc
        have hsum_le : natSum (caps.val.take (k.val + 1)) ≤ natSum caps.val := by
          unfold natSum; rw [List.map_take]; exact sum_take_le _ _
        have hnew : (a.val + sv.val) * total.val ≤ target.val * natSum (caps.val.take (k.val + 1)) := by
          rw [hpre, ← hc, Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add hat hsT
        have hfit : a.val + sv.val ≤ target.val := by
          apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hT0)
          calc (a.val + sv.val) * total.val ≤ target.val * natSum (caps.val.take (k.val + 1)) := hnew
            _ ≤ target.val * total.val := Nat.mul_le_mul_left _ (hT ▸ hsum_le)
        step as ⟨ a1, ha1 ⟩
        step as ⟨ sh1, hsh1 ⟩
        step as ⟨ k1, hk1 ⟩
        refine ⟨by scalar_tac, by simp [hsh1]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro m hm
          rw [hsh1]
          by_cases hmk : m = k.val
          · subst hmk
            have hlen : sh.val.length = k.val := by scalar_tac
            rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              List.getElem?_append_right (by omega), List.getElem?_eq_getElem hkc]
            simp [hlen]; rw [← hc]; exact hsc
          · have hmk' : m < k.val := by scalar_tac
            have := hshc m hmk'
            simp only [List.getElem!_eq_getElem?_getD] at this ⊢
            rw [List.getElem?_append_left (by scalar_tac)]; exact this
        · simp [hsh1, natSum] at hsa ⊢; scalar_tac
        · rw [hk1, ha1]; exact hnew
    · rename_i hge
      have hkk : k.val = caps.length := by scalar_tac
      have hat' : a.val ≤ target.val := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hT0)
        rw [hkk, List.take_of_length_le (by simp)] at hat; rw [← hT] at hat; exact hat
      step as ⟨ rem, hrem ⟩
      have hcapall : ∀ k (hk : k < caps.length), sh.val[k]!.val ≤ caps.val[k]!.val :=
        fun m hm => hshc m (by omega)
      have hsp := spares_sum caps.val sh.val (by scalar_tac) hcapall
      step with split_fill_spec caps sh rem 0#usize target.val (by simp) (by scalar_tac) hcapall
        (by scalar_tac) (by simp; omega) as ⟨ out, hout1, hout2, hout3 ⟩
      exact ⟨out, rfl, hout1, hout2, hout3⟩
  · exact ⟨hi, hl, hcap, ha, hat⟩


/-- **`split` always returns for real amounts**: with at most 64 caps and every cap and the amount
    below 2^64, and caps not all zero, it returns parts totalling exactly `min(amount, Σ caps)`,
    none over its cap. (`split_undelegation`, and the governed top-up.) -/
theorem split_live (caps : Slice Std.U128) (amount : Std.U128)
    (hcB : ∀ x ∈ caps.val, x.val < B64) (h64 : caps.length ≤ 64) (haB : amount.val < B64)
    (hT0 : natSum caps.val ≠ 0) :
    split caps amount ⦃ r => ∃ out, r = some out ∧ out.length = caps.length ∧
      natSum out.val = min amount.val (natSum caps.val) ∧
      ∀ k (hk : k < caps.length), out.val[k]!.val ≤ caps.val[k]!.val ⦄ := by
  have hB := B64_eq
  have hmax := max_ge
  have hsum := (natSum_le_len_mul caps.val B64 hcB).trans (Nat.mul_le_mul_right _ (by simpa using h64))
  unfold split
  step with sum_loop_spec caps 0#u128 0#usize (by simp) (by simp) as ⟨ o, ho ⟩
  rcases o with _ | t
  · exfalso; simp only at ho; rw [hB] at hsum hmax
    have : natSum caps.val = (caps.val.map (·.val)).sum := rfl
    omega
  · simp only at ho
    have hT : t.val = natSum caps.val := by rw [ho]; rfl
    dsimp only
    split
    · exfalso; scalar_tac
    · by_cases hlt : amount < t
      · simp only [hlt, ↓reduceIte, bind_tc_ok, bind_ok]
        step with split_prop_live caps t amount (alloc.vec.Vec.new Std.U128) 0#u128 0#usize hT
          (by omega) (by scalar_tac) haB hcB (by simp) (by simp) (by simp) (by simp [natSum]) (by simp)
          as ⟨ r, out, hreq, h1, h2, h3 ⟩
        subst hreq
        exact ⟨out, rfl, h1, by rw [h2, ← hT]; scalar_tac, h3⟩
      · simp only [hlt, ↓reduceIte, bind_tc_ok, bind_ok]
        have htB : t.val < B64 := by
          by_contra hge; exact hlt (by scalar_tac)
        step with split_prop_live caps t t (alloc.vec.Vec.new Std.U128) 0#u128 0#usize hT
          (by omega) (le_refl _) htB hcB (by simp) (by simp) (by simp) (by simp [natSum]) (by simp)
          as ⟨ r, out, hreq, h1, h2, h3 ⟩
        subst hreq
        exact ⟨out, rfl, h1, by rw [h2, ← hT]; scalar_tac, h3⟩

/-- `mul_div` succeeds through its second route whenever that route's parts fit, even when the
    full product does not. -/
theorem mul_div_route_a_live (a b c : Std.U128) (hc : c.val ≠ 0)
    (h1 : a.val / c.val * b.val ≤ Std.U128.max) (h2 : a.val % c.val * b.val ≤ Std.U128.max)
    (h3 : a.val * b.val / c.val ≤ Std.U128.max) :
    mul_div a b c ⦃ r => ∃ x : Std.U128, r = some x ∧ x.val = a.val * b.val / c.val ⦄ := by
  have hc0 : 0 < c.val := Nat.pos_of_ne_zero hc
  have hra := route_a a.val b.val c.val hc0
  unfold mul_div
  split
  · exfalso; scalar_tac
  · step with mul_spec as ⟨ o, ho ⟩
    rcases o with _ | p
    · simp only at ho
      step as ⟨ q, hq ⟩
      step with mul_spec as ⟨ o1, ho1 ⟩
      rcases o1 with _ | hi
      · exfalso; simp only at ho1; rw [hq] at ho1; omega
      · simp only at ho1
        step as ⟨ r1, hr1 ⟩
        step with mul_spec as ⟨ o2, ho2 ⟩
        rcases o2 with _ | lo
        · exfalso; simp only at ho2; rw [hr1] at ho2; omega
        · simp only at ho2
          step as ⟨ d, hd ⟩
          step with add_spec as ⟨ o3, ho3 ⟩
          rcases o3 with _ | x
          · exfalso; simp only at ho3; rw [hd, ho1, ho2, hq, hr1, hra] at ho3; omega
          · simp only [WP.spec_ok]
            simp only at ho3
            exact ⟨x, rfl, by rw [ho3, ho1, hd, ho2, hq, hr1]; exact hra⟩
    · simp only at ho
      step as ⟨ d, hd ⟩
      exact ⟨d, rfl, by rw [hd, ho]⟩

/-- **Settlement cannot overflow.** `pay` with a ratio of at most 1.0 (every settlement effect the contract
    accepts) always returns, for any number of units: a batch whose units were inflated by a total
    slash cannot make a governed settlement revert. -/
theorem pay_live (units r : Std.U128) (hr : r.val ≤ DECIMAL.val) :
    pay units r ⦃ o => ∃ x : Std.U128, o = some x ∧ x.val = units.val * r.val / DECIMAL.val ⦄ := by
  have hD : DECIMAL.val = 1000000000000000000 := by simp [DECIMAL]
  have hm : Std.U128.max = 340282366920938463463374607431768211455 := Std.U128.max_eq
  have hu := units.hBounds
  have hUmax : units.val ≤ Std.U128.max := by scalar_tac
  unfold pay
  apply mul_div_route_a_live
  · rw [hD]; decide
  · calc units.val / DECIMAL.val * r.val ≤ units.val / DECIMAL.val * DECIMAL.val :=
          Nat.mul_le_mul_left _ hr
      _ ≤ units.val := Nat.div_mul_le_self _ _
      _ ≤ Std.U128.max := hUmax
  · have hm' : units.val % DECIMAL.val < DECIMAL.val := Nat.mod_lt _ (by rw [hD]; decide)
    calc units.val % DECIMAL.val * r.val ≤ DECIMAL.val * DECIMAL.val :=
          Nat.mul_le_mul (le_of_lt hm') hr
      _ ≤ Std.U128.max := by rw [hD, hm]; decide
  · calc units.val * r.val / DECIMAL.val ≤ units.val * DECIMAL.val / DECIMAL.val :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hr)
      _ = units.val := Nat.mul_div_cancel _ (by rw [hD]; decide)
      _ ≤ Std.U128.max := hUmax

end vatom.math
