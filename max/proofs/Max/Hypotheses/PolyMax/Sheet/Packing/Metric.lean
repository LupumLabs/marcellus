import Max.Hypotheses.PolyMax.Sheet.Soft.Basic

/-! # The softened distances used to select a block of sites -/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {t : ℝ}

abbrev d (p : Fin n → Space) (t : ℝ) (x : Space) (i : Fin n) :=
  Real.sqrt (Soft.square p t x i)

theorem d_pos (ht : 0 < t) (i : Fin n) : 0 < d p t x i :=
  Real.sqrt_pos.mpr (Soft.square_pos p ht.ne' x i)

theorem d_sq (ht : 0 < t) (i : Fin n) :
    d p t x i ^ 2 = dist x (p i) ^ 2 + t ^ 2 :=
  Real.sq_sqrt (Soft.square_pos p ht.ne' x i).le

theorem d_dist (ht : 0 < t) (i : Fin n) : dist x (p i) ≤ d p t x i := by
  apply le_of_sq_le_sq _ (d_pos ht i).le
  rw [d_sq ht]
  exact le_add_of_nonneg_right (sq_nonneg t)

theorem d_triangle (ht : 0 < t) (i l : Fin n) :
    d p t x i ≤ d p t x l + dist (p i) (p l) := by
  have sep : 0 ≤ dist (p i) (p l) := dist_nonneg
  apply le_of_sq_le_sq _ (add_nonneg (d_pos ht l).le sep)
  have le : dist x (p i) ≤ dist x (p l) + dist (p i) (p l) :=
    dist_triangle_right _ _ _
  have e := pow_le_pow_left₀ dist_nonneg le 2
  have c := mul_le_mul_of_nonneg_right (d_dist (p := p) (x := x) ht l) sep
  nlinarith [d_sq (p := p) (x := x) ht i, d_sq (p := p) (x := x) ht l]

end
end Max.Hypotheses.PolyMax.Sheet.Packing
