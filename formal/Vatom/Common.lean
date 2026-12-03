/-
  Shared list sums and the one rounding lemma everything else leans on: splitting `x` by weights
  with each part rounded down never hands out more than `x`.
-/
namespace Vatom

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append (xs ys : List Nat) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

/-- Parts `x * w / W`, each rounded down. -/
def parts (x W : Nat) (ws : List Nat) : List Nat := ws.map (fun w => x * w / W)

theorem parts_length (x W : Nat) (ws : List Nat) : (parts x W ws).length = ws.length := by
  simp [parts]

theorem sum_parts_mul_le (x W : Nat) (ws : List Nat) :
    sumList (parts x W ws) * W ≤ x * sumList ws := by
  induction ws with
  | nil => simp [parts, sumList]
  | cons w ws ih =>
    simp only [parts, List.map_cons, sumList] at ih ⊢
    rw [Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

/-- **Splitting by weights never over-allocates**: if the weights total at most `W`, the
    rounded-down parts total at most `x`. -/
theorem sum_parts_le (x W : Nat) (ws : List Nat) (hW : 0 < W) (hs : sumList ws ≤ W) :
    sumList (parts x W ws) ≤ x := by
  apply Nat.le_of_mul_le_mul_right _ hW
  calc sumList (parts x W ws) * W ≤ x * sumList ws := sum_parts_mul_le x W ws
    _ ≤ x * W := Nat.mul_le_mul_left x hs

end Vatom
