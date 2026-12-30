import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Three scaled derivatives on the perpendicular bisector

The marked sites are a distance √a from their midpoint. At height y on the
bisector, multiply the vertical field by the marked distance cubed divided by y.
The contribution of one unit charge at height z is W. The marked contributions
become constants. The first two derivatives are renormalized by positive factors
independent of z. The third derivative in this chain is strictly negative on
each side of z, even for charges outside the selected half-plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisScalar

open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {a z y : ℝ}

/-- Marked distance cubed. -/
def cube (a y : ℝ) := (a + y ^ 2) * Real.sqrt (a + y ^ 2)

/-- Sign of the vertical displacement, used only away from the source. -/
def sign (z y : ℝ) : ℝ := if z < y then 1 else -1

/-- Vertical field times the common rescaling factor. -/
def W (a z y : ℝ) := sign z y * cube a y / (y * (y - z) ^ 2)

/-- First derivative of W, scaled by y². -/
def T (a z y : ℝ) :=
  sign z y * Real.sqrt (a + y ^ 2) * (a * z - 3 * a * y - 2 * z * y ^ 2) / (y - z) ^ 3

/-- Second stage of the scaled derivative chain. -/
def U (a z y : ℝ) :=
  sign z y * (a * (y - z) ^ 2 + 2 * (a + z * y) ^ 2) / ((a + 2 * y ^ 2) * (y - z) ^ 4)

/-- The positive factor relating the derivative of T to U. -/
def scale (a y : ℝ) := 3 * y * (a + 2 * y ^ 2) / Real.sqrt (a + y ^ 2)

theorem cube_pos (ha : 0 < a) (y : ℝ) : 0 < cube a y := by
  unfold cube
  positivity

theorem scale_pos (ha : 0 < a) (hy : 0 < y) : 0 < scale a y := by
  unfold scale
  positivity

theorem W_eq (a z : ℝ) (hy : 0 < y) :
    y * W a z y = (y - z) / |y - z| ^ 3 * cube a y := by
  unfold W sign
  rcases lt_trichotomy y z with lt | eq | gt
  · rw [if_neg lt.not_gt, abs_of_neg (sub_neg.mpr lt)]
    have := sub_ne_zero.mpr lt.ne
    field_simp
  · simp [eq]
  rw [if_pos gt, abs_of_pos (sub_pos.mpr gt)]
  have := sub_ne_zero.mpr gt.ne'
  field_simp

private theorem hsign (hz : y ≠ z) : HasDerivAt (sign z) 0 y := by
  refine (hasDerivAt_const y (sign z y)).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne hz with lt | gt
  · filter_upwards [gt_mem_nhds lt] with t ht
    simp only [sign, if_neg (not_lt.mpr ht.le), if_neg lt.not_gt]
  filter_upwards [lt_mem_nhds gt] with t ht
  simp only [sign, if_pos ht, if_pos gt]

theorem hcube (ha : 0 < a) (y : ℝ) :
    HasDerivAt (cube a) (3 * y * Real.sqrt (a + y ^ 2)) y := by
  have h := ((hasDerivAt_id' y).fun_pow 2).const_add a
  have pos : 0 < a + y ^ 2 := by positivity
  have sq := Real.sq_sqrt pos.le
  have hs := Real.sqrt_pos.mpr pos
  convert! h.fun_mul (h.sqrt pos.ne') using 1
  norm_num
  field_simp
  linear_combination y * sq

theorem hW (ha : 0 < a) (hy : 0 < y) (hz : y ≠ z) :
    HasDerivAt (W a z) (T a z y / y ^ 2) y := by
  have h := hasDerivAt_id' y
  have hn := sub_ne_zero.mpr hz
  convert! ((hsign hz).fun_mul (hcube ha y)).fun_div
    (h.fun_mul ((h.sub_const z).fun_pow 2)) (mul_ne_zero hy.ne' (pow_ne_zero 2 hn)) using 1
  norm_num [T, cube]
  field_simp
  ring

theorem hT (ha : 0 < a) (hz : y ≠ z) :
    HasDerivAt (T a z) (scale a y * U a z y) y := by
  have h := hasDerivAt_id' y
  have hn := sub_ne_zero.mpr hz
  have pos : 0 < a + y ^ 2 := by positivity
  have hg : 0 < a + 2 * y ^ 2 := by positivity
  have sq := Real.sq_sqrt pos.le
  have hs := Real.sqrt_pos.mpr pos
  have r := ((h.fun_pow 2).const_add a).sqrt pos.ne'
  have k := ((h.const_mul (3 * a)).const_sub (a * z)).fun_sub ((h.fun_pow 2).const_mul (2 * z))
  convert! (((hsign hz).fun_mul r).fun_mul k).fun_div
    ((h.sub_const z).fun_pow 3) (pow_ne_zero 3 hn) using 1
  norm_num [scale, U]
  field_simp
  rw [sq]
  ring

private def K (a z y : ℝ) :=
  (6 * a ^ 2 + 12 * a * y ^ 2 + 16 * y ^ 4) * (y - z) ^ 2 -
    4 * y * (a + y ^ 2) * (3 * a + 8 * y ^ 2) * (y - z) +
      8 * (a + 2 * y ^ 2) * (a + y ^ 2) ^ 2

private theorem K_pos (ha : 0 < a) (z y : ℝ) : 0 < K a z y := by
  let C := 6 * a ^ 2 + 12 * a * y ^ 2 + 16 * y ^ 4
  have hC : 0 < C := by unfold C; positivity
  have eq : C * K a z y =
      (C * (y - z) - 2 * y * (a + y ^ 2) * (3 * a + 8 * y ^ 2)) ^ 2 +
        4 * a * (a + y ^ 2) ^ 2 * (12 * a ^ 2 + 39 * a * y ^ 2 + 32 * y ^ 4) := by
    unfold C K
    ring
  apply pos_of_mul_pos_right _ hC.le
  rw [eq]
  positivity

/-- The last function in the chain is strictly decreasing between source heights. -/
theorem hU (ha : 0 < a) (hz : y ≠ z) : ∃ d, HasDerivAt (U a z) d y ∧ d < 0 := by
  have h := hasDerivAt_id' y
  have hn := sub_ne_zero.mpr hz
  have hg : 0 < a + 2 * y ^ 2 := by positivity
  have k := (((h.sub_const z).fun_pow 2).const_mul a).fun_add
    ((((h.const_mul z).const_add a).fun_pow 2).const_mul 2)
  have g := (((h.fun_pow 2).const_mul 2).const_add a).fun_mul ((h.sub_const z).fun_pow 4)
  refine ⟨-(sign z y * K a z y / ((a + 2 * y ^ 2) ^ 2 * (y - z) ^ 5)), ?_, ?_⟩
  · convert! ((hsign hz).fun_mul k).fun_div g
      (mul_ne_zero hg.ne' (pow_ne_zero 4 hn)) using 1
    norm_num [K]
    field_simp
    ring
  rw [neg_lt_zero]
  have hk := K_pos ha z y
  rcases lt_or_gt_of_ne hz with lt | gt
  · rw [sign, if_neg lt.not_gt, neg_one_mul]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hk)
      (mul_neg_of_pos_of_neg (by positivity)
        (Odd.pow_neg (by decide : Odd 5) (sub_neg.mpr lt)))
  rw [sign, if_pos gt]
  have := sub_pos.mpr gt
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisScalar
