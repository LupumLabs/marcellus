import Max.Hypotheses.PolyMax.Sheet.Packing.Metric

/-! # Separation in direction when the neighbor is much closer

Two sites beyond three times the radius of their nearest neighbors must
point in different directions. Normalizing by softened, rather than
ordinary, distances also allows the observation point at a site.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {t : ℝ}

def direction (p : Fin n → Space) (t : ℝ) (x : Space) (i : Fin n) : Space :=
  (d p t x i)⁻¹ • (p i - x)

theorem direction_unit (ht : 0 < t) (i : Fin n) : ‖direction p t x i‖ ≤ 1 := by
  have pos := d_pos (p := p) (x := x) ht i
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div,
    ← dist_eq_norm, dist_comm]
  exact (div_le_one pos).mpr (d_dist ht i)

theorem direction_sep (ht : 0 < t) (i l m : Fin n)
    (near : dist (p i) (p m) ≤ dist (p i) (p l))
    (small : 3 * d p t x m ≤ d p t x l) (large : d p t x l ≤ d p t x i) :
    2 / 3 ≤ dist (direction p t x i) (direction p t x l) := by
  let y := direction p t x
  let a := d p t x
  have pos (u) : 0 < a u := d_pos ht _
  have scale (u) : a u • y u = p u - x := smul_inv_smul₀ (pos u).ne' _
  have eq : (a i - a l) • y i + a l • (y i - y l) = p i - p l := by
    rw [sub_smul, smul_sub, scale, scale]
    abel
  have up := norm_add_le ((a i - a l) • y i) (a l • (y i - y l))
  rw [eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr large), abs_of_pos (pos l), ← dist_eq_norm,
    ← dist_eq_norm] at up
  have bd := mul_le_of_le_one_right (show 0 ≤ a i - a l from sub_nonneg.mpr large)
    (show ‖y i‖ ≤ 1 from direction_unit ht i)
  have low : a i ≤ a m + dist (p i) (p l) :=
    (d_triangle (p := p) (x := x) ht i m).trans (add_le_add_right near _)
  change 3 * a m ≤ a l at small
  change 2 / 3 ≤ dist (y i) (y l)
  apply le_of_mul_le_mul_left _ (pos l)
  linarith only [small, low, up, bd]

end
end Max.Hypotheses.PolyMax.Sheet.Packing
