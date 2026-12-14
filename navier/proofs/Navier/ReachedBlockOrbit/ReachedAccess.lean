import Navier.ReachedBlockOrbit.ReachedWords

/-! Pointwise access to the exact rounded replay and its incoming faces. -/

namespace Navier.ReachedBlockOrbit.ReachedWords

/-- Face values after subtracting the window's words and before remapping. -/
def incoming (N j : ℕ) : List ℚ :=
  stencil id (fun i l c r => c - (word (interiorOperand N (j % 2 = 1) i l c r) : ℚ))
    (reached N j)

theorem reached_length (N j : ℕ) : (reached N j).length = N + 1 :=
  (reached_geometry N j).1

theorem incoming_length (N j : ℕ) : (incoming N j).length = N + 1 := by
  rw [incoming, stencil_length, reached_length]

@[simp] theorem word_zero : word (0 : ℚ) = 0 := by decide

@[simp] theorem operand_first (N j : ℕ) : operand N j 0 = 0 := by simp [operand]

@[simp] theorem operand_last (N j : ℕ) : operand N j N = 0 := by simp [operand]

theorem incoming_value_nat (N j i : ℕ) (hi : i ≤ N) :
    (incoming N j).getD i 0 = (reached N j).getD i 0 - (word (operand N j i) : ℚ) := by
  have hi' : i < (reached N j).length := by rw [reached_length]; omega
  have hPin : (i = 0 ∨ i + 1 = N + 1) ↔ (i = 0 ∨ N ≤ i) := by omega
  rw [incoming, stencil_getD id _ (reached N j) 0 0 i hi', reached_length]
  simp only [hPin, id_eq, operand]
  split_ifs
  · simp only [word_zero, Int.cast_zero, sub_zero]
  · rfl

theorem incoming_value (N j : ℕ) (i : Fin (N + 1)) :
    (incoming N j).getD i 0 = (reached N j).getD i 0 - (word (operand N j i) : ℚ) :=
  incoming_value_nat N j i (Nat.le_of_lt_succ i.isLt)

theorem reached_succ_value_nat (N j i : ℕ) (hi : i ≤ N) :
    (reached N (j + 1)).getD i 0 =
      if i = 0 ∨ i = N then (incoming N j).getD i 0 else
        interiorRemap (j % 2 = 1) i ((incoming N j).getD (i - 1) 0)
          ((incoming N j).getD i 0) ((incoming N j).getD (i + 1) 0) := by
  have hi' : i < (incoming N j).length := by rw [incoming_length]; omega
  have hPin : (i = 0 ∨ i + 1 = N + 1) ↔ (i = 0 ∨ i = N) := by omega
  change (stencil id (interiorRemap (j % 2 = 1)) (incoming N j)).getD i 0 = _
  simp only [stencil_getD id _ (incoming N j) 0 0 i hi', incoming_length, hPin, id_eq]

/-- The forward remap and the two reverse rows are selected by `interiorRemap`. -/
theorem reached_succ_value (N j : ℕ) (i : Fin (N + 1)) :
    (reached N (j + 1)).getD i 0 =
      if (i : ℕ) = 0 ∨ (i : ℕ) = N then (incoming N j).getD i 0 else
        interiorRemap (j % 2 = 1) i ((incoming N j).getD ((i : ℕ) - 1) 0)
          ((incoming N j).getD i 0) ((incoming N j).getD ((i : ℕ) + 1) 0) :=
  reached_succ_value_nat N j i (Nat.le_of_lt_succ i.isLt)

theorem reached_succ_interior (N j i : ℕ) (hi : 0 < i) (hiN : i < N) :
    (reached N (j + 1)).getD i 0 =
      interiorRemap (j % 2 = 1) i ((incoming N j).getD (i - 1) 0)
        ((incoming N j).getD i 0) ((incoming N j).getD (i + 1) 0) := by
  rw [reached_succ_value_nat N j i hiN.le, if_neg (by omega)]

-- Simplify pinned values before the generic `List.getD` rewrite to `getElem?`.
@[simp high] theorem reached_first (N j : ℕ) : (reached N j).getD 0 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, (reached_geometry N j).2.1]
  rfl

@[simp high] theorem reached_last (N j : ℕ) : (reached N j).getD N 0 = 0 := by
  have hLast : (reached N j).length - 1 = N := by rw [reached_length]; omega
  have hValue := (reached_geometry N j).2.2
  rw [List.getLast?_eq_getElem?, hLast] at hValue
  rw [List.getD_eq_getElem?_getD, hValue]
  rfl

@[simp high] theorem incoming_first (N j : ℕ) : (incoming N j).getD 0 0 = 0 := by
  simp only [incoming_value_nat N j 0 (Nat.zero_le N), reached_first, operand_first,
    word_zero, Int.cast_zero, sub_zero]

@[simp high] theorem incoming_last (N j : ℕ) : (incoming N j).getD N 0 = 0 := by
  simp only [incoming_value_nat N j N (Nat.le_refl N), reached_last, operand_last,
    word_zero, Int.cast_zero, sub_zero]

end Navier.ReachedBlockOrbit.ReachedWords
