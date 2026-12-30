import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Cleared

/-! # Uniform three-log schedule and column bounds

For every positive L, the given side and degree either leave a small primitive
coefficient vector, produce an orthogonal relation of norm below 500 L, or give
an integral minor with nonzero determinant. The additive coordinates of every
column satisfy the height bound needed in the ordinary branch.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Schedule

open Pullback Rows Cube Cleared
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

def order (L : ℕ) : ℕ := 1000000000 * L ^ 2

def side (L : ℕ) : ℕ := 2000000 * L ^ 2

def bound (L : ℕ) : ℕ := 2 * side L + L

def height (B L : ℕ) : ℕ := B * (8000001 * L ^ 2)

def Relation (c : Triple) (L : ℕ) : Prop :=
  ∃ a, IsPrimitive3 a ∧ Orthogonal a c ∧ vecInfNorm a < 500 * L

abbrev Selection (L : ℕ) := Row (order L) L ↪ ↥(grid L (side L))

def determinant (c γ : Triple) {L : ℕ} (e : Selection L) : ℤ :=
  (matrix c γ (fun j => (e j).val)).det

variable {L B : ℕ} {c γ : Triple}

theorem order_side (L : ℕ) : order L = 500 * side L := by
  unfold order side
  ring

theorem side_pos (hL : 0 < L) : 0 < side L := by unfold side; positivity

theorem order_pos (hL : 0 < L) : 0 < order L := by unfold order; positivity

theorem degree_lt (hL : 0 < L) : L * (order L - 1) < 500 * L * side L := by
  have h : order L - 1 < order L := Nat.sub_lt (order_pos hL) (by decide)
  refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left h hL) ?_
  rw [order_side]
  ring

theorem width (hL : 0 < L) : L * (order L - 1) < side L * side L := by
  apply lt_of_lt_of_le (degree_lt hL) (Nat.mul_le_mul_right _ ?_)
  unfold side
  nlinarith

theorem volume (hL : 0 < L) : 8 * (L * (order L - 1)) ^ 2 < side L ^ 3 := by
  refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (degree_lt hL) (by decide : 2 ≠ 0)) (by decide : 0 < 8)) ?_
  unfold side
  ring

theorem relation (hL : 0 < L) (hs : Short c (side L) (L * (order L - 1))) :
    Relation c L := by
  obtain ⟨a, ha, ort, h⟩ := hs
  exact ⟨a, ha, ort, (Nat.mul_lt_mul_right (side_pos hL)).mp (h.trans_lt (degree_lt hL))⟩

/-- Every small projected cube is used with a separate line, so the third
coordinate has the same bound as the second. -/
theorem limits {i : Index} (hi : i ∈ grid L (side L)) :
    i.1 < bound L ∧ i.2.1 < bound L ∧ i.2.2 < bound L := by
  rw [grid_iff] at hi
  unfold bound
  omega

theorem size (h : vecInfNorm c ≤ B) (i : Fin 3) : (c i).natAbs ≤ B := by
  simp only [vecInfNorm, max_le_iff] at h
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem coordinate (h : vecInfNorm c ≤ B) {r t : ℕ} (i : Fin 3)
    (hrt : r + t ≤ 4 * side L + L - 5) :
    (c 2 * (r : ℤ) - c i * (t : ℤ)).natAbs ≤ height B L := by
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.mul_le_mul_right r (size h 2))
    (Nat.mul_le_mul_right t (size h i))).trans ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  refine hrt.trans (le_trans (Nat.sub_le _ _) ?_)
  unfold side
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) L]

theorem coordinates (hL : 0 < L) (h : vecInfNorm c ≤ B) {i : Index}
    (hi : i ∈ grid L (side L)) :
    (left c i).natAbs ≤ height B L ∧ (right c i).natAbs ≤ height B L := by
  rw [grid_iff] at hi
  exact ⟨coordinate h 0 (by omega), coordinate h 1 (by omega)⟩

/-- The three branches use only the nonvanishing of the chosen pivot here.
Unit conditions enter later, when clearing powers in the valuation estimate. -/
theorem alternative (hL : 0 < L) (h : IsPrimitive3 c) (hc : c 2 ≠ 0)
    (hg : ∀ i, 0 < γ i) (h₀ : 1 < γ 0) :
    vecInfNorm c < side L ∨ Relation c L ∨ ∃ e : Selection L, determinant c γ e ≠ 0 := by
  rcases lt_or_ge (vecInfNorm c) (side L) with small | large
  · exact Or.inl small
  refine Or.inr ?_
  have h₃ : (L * (order L - 1)) ^ 2 < side L ^ 3 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)) (volume hL)
  rcases det_or_short h hc large hg h₀ (width hL) h₃ with minor | short
  · exact Or.inr minor
  exact Or.inl (relation hL short)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Schedule
