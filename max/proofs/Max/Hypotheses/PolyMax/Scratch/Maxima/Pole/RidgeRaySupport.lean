import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Tangent support and deletion for arbitrary source positions

A pair of upward crossings of the normalized vertical field requires negative
total tangent residual. Every closed far source has nonnegative residual.
An intervening near source also has nonnegative residual under either of two
explicit geometric inequalities. No regularity of a near term between the
observations is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRaySupport

open RidgeRayScalar Set

set_option autoImplicit false
noncomputable section

variable {a B z x y : ℝ}

/-- The positive difference in the inverse squared marked radius, divided by two. -/
def step (a x y : ℝ) := 1 / (2 * (a + x ^ 2)) - 1 / (2 * (a + y ^ 2))

/-- Tangent residual of a unit source. -/
def gap (a B z x y : ℝ) := W a B z y - W a B z x - step a x y * J a B z x

theorem step_pos (ha : 0 < a) (hx : 0 < x) (xy : x < y) : 0 < step a x y := by
  unfold step
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))

private theorem hstep (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (step a x) (y / (a + y ^ 2) ^ 2) y := by
  have h := (((hasDerivAt_id' y).fun_pow 2).const_add a).const_mul 2
  convert! ((hasDerivAt_const y (1 : ℝ)).fun_div h
    (show 2 * (a + y ^ 2) ≠ 0 by positivity)).const_sub (1 / (2 * (a + x ^ 2))) using 1
  norm_num
  field_simp

/-- Tangent support for an arbitrary source in the closed far half-plane. -/
theorem far (ha : 0 < a) (hB : 0 ≤ B) (hz : z ≤ 0) (hx : 0 < x) (xy : x < y) :
    0 ≤ gap a B z x y := by
  have ht (t : ℝ) (h : t ∈ Icc x y) := hx.trans_le h.1
  have hd (t : ℝ) (h : t ∈ Icc x y) : 0 < D a B z t :=
    div_pos (add_pos_of_nonneg_of_pos hB (pow_pos (sub_pos.mpr (hz.trans_lt (ht t h))) 2))
      (by positivity)
  have mono : MonotoneOn (J a B z) (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t h => (hJ ha (ht t h) (hd t h)).continuousAt.continuousWithinAt
    · intro t h
      have hh := interior_subset h
      exact (hJ ha (ht t hh) (hd t hh)).differentiableAt.differentiableWithinAt
    intro t h
    have hh := interior_subset h
    have hp := ht t hh
    have d := hd t hh
    rw [(hJ ha hp d).deriv]
    exact div_nonneg (mul_nonneg hp.le (curve_nonneg ha hp hz B)) (by positivity)
  have der (t) (h : t ∈ Icc x y) :
      HasDerivAt (gap a B z x) (t / (a + t ^ 2) ^ 2 * (J a B z t - J a B z x)) t := by
    rw [mul_sub]
    exact ((hW ha (ht t h) (hd t h)).sub_const (W a B z x)).fun_sub
      ((hstep ha x t).mul_const (J a B z x))
  have grow : MonotoneOn (gap a B z x) (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t h => (der t h).continuousAt.continuousWithinAt
    · exact fun t h => (der t (interior_subset h)).differentiableAt.differentiableWithinAt
    intro t h
    have hh := interior_subset h
    rw [(der t hh).deriv]
    exact mul_nonneg (div_nonneg (ht t hh).le (sq_nonneg _))
      (sub_nonneg.mpr (mono (left_mem_Icc.mpr xy.le) hh hh.1))
  have eq : gap a B z x x = 0 := by simp [gap, step]
  exact eq.symm.trans_le (grow (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le) xy.le)

/-- Condition on an intervening source, allowing nonzero horizontal offset.
The second alternative places no restriction on the horizontal offset. -/
def Between (a B z x y : ℝ) : Prop :=
  x ≤ z ∧ z ≤ y ∧
    ((a ≤ 4 * x ^ 2 ∧ B ≤ 2 * (x - z) ^ 2) ∨ 5 * x ^ 3 ≤ (4 * x ^ 2 - a) * z)

private theorem numerator (hB : 0 ≤ B) (ha : 0 < a) (hx : 0 < x)
    (between : Between a B z x y) :
    N a B z x + 2 * (a + x ^ 2) * L z x * D a B z x ≤ 0 := by
  have hr : 0 < a + x ^ 2 := by positivity
  have eq : (N a B z x + 2 * (a + x ^ 2) * L z x * D a B z x) * x ^ 3 =
      (5 * x ^ 3 - (4 * x ^ 2 - a) * z) * (B + (x - z) ^ 2) -
        3 * (a + x ^ 2) * x * (x - z) ^ 2 := by
    unfold N P U D L
    field_simp
    ring
  apply nonpos_of_mul_nonpos_left _ (pow_pos hx 3)
  rw [eq, sub_nonpos]
  rcases between with ⟨xz, _, ⟨h, le⟩ | high⟩
  · have bound : 5 * x ^ 3 - (4 * x ^ 2 - a) * z ≤ (a + x ^ 2) * x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr xz)]
    exact (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ B + (x - z) ^ 2)).trans
      ((mul_le_mul_of_nonneg_left (show B + (x - z) ^ 2 ≤ 3 * (x - z) ^ 2 by linarith)
        (mul_pos hr hx).le).trans_eq (by ring))
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr high) (by positivity)).trans
    (by positivity)

/-- Deletion of an intervening pole by a signed endpoint test. -/
theorem between (hB : 0 ≤ B) (ha : 0 < a) (hx : 0 < x) (xy : x < y)
    (dx : 0 < D a B z x) (dy : 0 < D a B z y) (h : Between a B z x y) :
    0 ≤ gap a B z x y := by
  have hy := hx.trans xy
  have wx : W a B z x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((one_le_div hx).mpr h.1)) (by positivity)
  have wy : 0 ≤ W a B z y :=
    div_nonneg (sub_nonneg.mpr ((div_le_one hy).mpr h.2.1)) (by positivity)
  have hr : 0 < a + x ^ 2 := by positivity
  have j : J a B z x ≤ -(2 * (a + x ^ 2) * W a B z x) := by
    rw [le_neg_iff_add_nonpos_right, J, W]
    have eq : N a B z x / (D a B z x ^ 2 * Real.sqrt (D a B z x)) +
        2 * (a + x ^ 2) * (L z x / (D a B z x * Real.sqrt (D a B z x))) =
        (N a B z x + 2 * (a + x ^ 2) * L z x * D a B z x) /
          (D a B z x ^ 2 * Real.sqrt (D a B z x)) := by
      have hs := Real.sqrt_pos.mpr dx
      field_simp
    rw [eq]
    exact div_nonpos_of_nonpos_of_nonneg (numerator hB ha hx h) (by positivity)
  have lim : step a x y ≤ 1 / (2 * (a + x ^ 2)) := sub_le_self _ (by positivity)
  have comp : step a x y * J a B z x ≤ -W a B z x := by
    refine (mul_le_mul_of_nonneg_left j (step_pos ha hx xy).le).trans ?_
    have nonneg := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      wx : 2 * (a + x ^ 2) * W a B z x ≤ 0)
    exact (mul_le_mul_of_nonneg_right lim nonneg).trans_eq (by field_simp)
  unfold gap
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRaySupport
