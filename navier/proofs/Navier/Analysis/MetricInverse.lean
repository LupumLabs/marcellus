import Navier.Analysis.RobustInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A weighted dissipativity estimate implies a minimum modulus in the original
norm. The angle between x and Mx costs less than two changes of norm. -/

namespace Navier.Analysis

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M F : E →L[ℝ] E} {m b d : ℝ}

/-- Cosine of the largest angle allowed by the scale interval. -/
def metricCosine (m b : ℝ) : ℝ := 2 * Real.sqrt (m * b) / (m + b)

theorem metricCosine_pos (hm : 0 < m) (hmb : m ≤ b) : 0 < metricCosine m b := by
  have hb := hm.trans_le hmb
  unfold metricCosine
  positivity

private theorem centered_norm (hmb : m ≤ b)
    (symm : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2) :
    ‖(2 : ℝ) • M - (m + b) • ContinuousLinearMap.id ℝ E‖ ≤ b - m := by
  refine opNorm_le_of_re_inner_le (sub_nonneg.mpr hmb) fun x y hx hy => ?_
  change ⟪(2 : ℝ) • M x - (m + b) • x, y⟫_ℝ ≤ b - m
  have hi := (scale (x + y)).2
  have lo := (scale (x - y)).1
  have xy : ⟪M y, x⟫_ℝ = ⟪M x, y⟫_ℝ := by rw [symm, real_inner_comm]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, hx, hy, xy]
    at hi lo ⊢
  linarith only [hi, lo]

theorem metric_angle (hm : 0 < m) (hmb : m ≤ b)
    (symm : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (x : E) : metricCosine m b * ‖x‖ * ‖M x‖ ≤ ⟪M x, x⟫_ℝ := by
  have hb := hm.trans_le hmb
  have c := centered_norm hmb symm scale
  have h := (le_opNorm _ x).trans (mul_le_mul_of_nonneg_right c (norm_nonneg x))
  change ‖(2 : ℝ) • M x - (m + b) • x‖ ≤ _ at h
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ m + b), real_inner_smul_left,
    real_inner_smul_right] at h₂
  have am := sq_nonneg (‖M x‖ - Real.sqrt (m * b) * ‖x‖)
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at am
  rw [metricCosine, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [am, h₂]

/-- The energy bound is in the test direction Mx, the result in the original norm. -/
theorem metric_minimum (hm : 0 < m) (hmb : m ≤ b) (hd : 0 < d)
    (symm : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (energy : ∀ x, d * ⟪M x, x⟫_ℝ ≤ ⟪M x, F x⟫_ℝ)
    (x : E) : d * metricCosine m b * ‖x‖ ≤ ‖F x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have pos : 0 < ‖M x‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h := (scale x).1
    rw [e, inner_zero_left] at h
    exact (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hx))).not_ge h
  have bound := (mul_le_mul_of_nonneg_left (metric_angle hm hmb symm scale x) hd.le).trans
    ((energy x).trans (real_inner_le_norm _ _))
  apply le_of_mul_le_mul_right _ pos
  linarith only [bound]

/-- The segment from dI to F preserves the same weighted lower bound.
This supplies surjectivity even in infinite dimension. -/
theorem metric_inverse [CompleteSpace E] (hm : 0 < m) (hmb : m ≤ b) (hd : 0 < d)
    (symm : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (scale : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ ∧ ⟪M x, x⟫_ℝ ≤ b * ‖x‖ ^ 2)
    (energy : ∀ x, d * ⟪M x, x⟫_ℝ ≤ ⟪M x, F x⟫_ℝ) :
    ∃ H : E ≃L[ℝ] E, H.toContinuousLinearMap = F ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (d * metricCosine m b)⁻¹ := by
  let P (t : ℝ) := ((1 - t) * d) • ContinuousLinearMap.id ℝ E + t • F
  have lower (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∀ x, d * metricCosine m b * ‖x‖ ≤ ‖P t x‖ := by
    refine metric_minimum hm hmb hd symm scale (fun x => ?_)
    simp only [P, add_apply, smul_apply, id_apply, inner_add_right, real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left (energy x) ht.1]
  have start : IsUnit (P 0) := by
    rw [isUnit_iff_bijective]
    have h : Function.Bijective (fun x : E => d • x) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun x => d⁻¹ • x,
        fun x => inv_smul_smul₀ hd.ne' x, fun x => smul_inv_smul₀ hd.ne' x⟩
    simpa [P, Function.Bijective, Function.Injective, Function.Surjective] using h
  simpa only [P, sub_self, zero_mul, zero_smul, one_smul, zero_add] using
    inverse_on_path isPreconnected_Icc (F := P) (by unfold P; fun_prop)
      (mul_pos hd (metricCosine_pos hm hmb)) lower (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) start

end
end Navier.Analysis

/-- info: 'Navier.Analysis.metric_angle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.metric_angle

/-- info: 'Navier.Analysis.metric_minimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.metric_minimum

/-- info: 'Navier.Analysis.metric_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.metric_inverse
