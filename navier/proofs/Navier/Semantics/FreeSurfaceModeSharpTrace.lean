import Navier.Semantics.FreeSurfaceModeKineticTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Sharp kinetic normal trace at finite depth.

With `α = q h`, the kinetic representer of the top value is `sinh (α r)`. The
primitive balance against `α sinh (α r)` and `α cosh (α r)` gives
`α (trace d) ^ 2 ≤ tanh α (‖d‖ ^ 2 + α ^ 2 ‖K d‖ ^ 2)`, hence the modal
constant `q tanh (q h) / ρ`. The constant is a supremum: the representer does
not satisfy the clamped bottom slope. -/

namespace Navier.Semantics.FreeSurfaceModeSharpTrace

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Primitive of the class of a continuous derivative. -/
theorem primitive_toLp {F f : ℝ → ℝ} (continuousF : Continuous f)
    (derivative : ∀ y, HasDerivAt F (f y) y) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive ((continuous_memLp continuousF).toLp f) y = F y - F 0 := by
  rw [primitive_eq_interval _ inside]
  have same : (∫ s in (0 : ℝ)..y, ((continuous_memLp continuousF).toLp f) s) =
      ∫ s in (0 : ℝ)..y, f s := by
    apply intervalIntegral.integral_congr_ae_restrict
    have subset : uIoc (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le inside.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl inside.2)
    exact ae_mono (Measure.restrict_mono subset le_rfl)
      (MemLp.coeFn_toLp (continuous_memLp continuousF))
  rw [same]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x)
    (continuousF.intervalIntegrable _ _)

private theorem sinhWeight_continuous (α : ℝ) :
    Continuous (fun y : ℝ => α * Real.sinh (α * y)) := by fun_prop

private theorem coshWeight_continuous (α : ℝ) :
    Continuous (fun y : ℝ => α * Real.cosh (α * y)) := by fun_prop

/-- The class of `α sinh (α r)`. -/
def sinhWeight (α : ℝ) : L2 :=
  (continuous_memLp (sinhWeight_continuous α)).toLp (fun y => α * Real.sinh (α * y))

/-- The class of `α cosh (α r)`. -/
def coshWeight (α : ℝ) : L2 :=
  (continuous_memLp (coshWeight_continuous α)).toLp (fun y => α * Real.cosh (α * y))

private theorem cosh_derivative (α y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cosh (α * y)) (α * Real.sinh (α * y)) y := by
  have inner : HasDerivAt (fun y : ℝ => α * y) α y := by
    simpa using (hasDerivAt_id' y).const_mul α
  convert inner.cosh using 1
  ring

private theorem sinh_derivative (α y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sinh (α * y)) (α * Real.cosh (α * y)) y := by
  have inner : HasDerivAt (fun y : ℝ => α * y) α y := by
    simpa using (hasDerivAt_id' y).const_mul α
  convert inner.sinh using 1
  ring

theorem primitive_sinhWeight (α : ℝ) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive (sinhWeight α) y = Real.cosh (α * y) - 1 := by
  rw [sinhWeight, primitive_toLp (sinhWeight_continuous α) (cosh_derivative α) inside]
  simp

theorem primitive_coshWeight (α : ℝ) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive (coshWeight α) y = Real.sinh (α * y) := by
  rw [coshWeight, primitive_toLp (coshWeight_continuous α) (sinh_derivative α) inside]
  simp

theorem K_sinhWeight {α : ℝ} (nonzero : α ≠ 0) :
    K (sinhWeight α) = α⁻¹ • coshWeight α - one := by
  apply Lp.ext
  filter_upwards [K_coe (sinhWeight α), Lp.coeFn_sub (α⁻¹ • coshWeight α) one,
    Lp.coeFn_smul α⁻¹ (coshWeight α),
    MemLp.coeFn_toLp (continuous_memLp (coshWeight_continuous α)), one_coe,
    ae_restrict_mem measurableSet_Icc] with y hK hSub hSmul hC hOne hy
  rw [hK, hSub, Pi.sub_apply, hSmul, Pi.smul_apply, hOne, primitive_sinhWeight α hy]
  change _ = α⁻¹ • (coshWeight α) y - 1
  rw [coshWeight, hC, smul_eq_mul]
  field_simp

theorem K_coshWeight {α : ℝ} (nonzero : α ≠ 0) :
    K (coshWeight α) = α⁻¹ • sinhWeight α := by
  apply Lp.ext
  filter_upwards [K_coe (coshWeight α), Lp.coeFn_smul α⁻¹ (sinhWeight α),
    MemLp.coeFn_toLp (continuous_memLp (sinhWeight_continuous α)),
    ae_restrict_mem measurableSet_Icc] with y hK hSmul hS hy
  rw [hK, hSmul, Pi.smul_apply, primitive_coshWeight α hy]
  change _ = α⁻¹ • (sinhWeight α) y
  rw [sinhWeight, hS, smul_eq_mul]
  field_simp

theorem trace_sinhWeight (α : ℝ) : trace (sinhWeight α) = Real.cosh α - 1 := by
  rw [trace_primitive, primitive_sinhWeight α (by norm_num), mul_one]

theorem trace_coshWeight (α : ℝ) : trace (coshWeight α) = Real.sinh α := by
  rw [trace_primitive, primitive_coshWeight α (by norm_num), mul_one]

private theorem inner_one_right (f : L2) : inner ℝ f one = trace f := real_inner_comm _ _

/-- Sharp trace inequality on the unit interval. -/
theorem trace_sharp {α : ℝ} (positive : 0 < α) (d : L2) :
    α * (trace d) ^ 2 ≤ Real.tanh α * (‖d‖ ^ 2 + α ^ 2 * ‖K d‖ ^ 2) := by
  have nonzero := positive.ne'
  have coshPos := Real.cosh_pos α
  have first := primitive_inner_balance d (sinhWeight α)
  have second := primitive_inner_balance (coshWeight α) (sinhWeight α)
  rw [K_sinhWeight nonzero, inner_sub_right, inner_smul_right, inner_one_right,
    trace_sinhWeight] at first
  rw [K_sinhWeight nonzero, K_coshWeight nonzero, inner_sub_right, inner_smul_right,
    real_inner_smul_left, inner_one_right, trace_sinhWeight, trace_coshWeight,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at second
  set p := inner ℝ (K d) (sinhWeight α) with hp
  set q := inner ℝ d (coshWeight α) with hq
  have cauchyP : |p| ≤ ‖K d‖ * ‖sinhWeight α‖ := abs_real_inner_le_norm _ _
  have cauchyQ : |q| ≤ ‖d‖ * ‖coshWeight α‖ := abs_real_inner_le_norm _ _
  have representation : α * trace d * Real.cosh α = α * p + q := by
    have scaled : α * (p + α⁻¹ * q) = α * (trace d * Real.cosh α) := by
      rw [show p + α⁻¹ * q = trace d * Real.cosh α by linarith]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ nonzero, one_mul] at scaled
    linarith
  have weights : ‖sinhWeight α‖ ^ 2 + ‖coshWeight α‖ ^ 2 = α * (Real.sinh α * Real.cosh α) := by
    have scaled : α * (α⁻¹ * ‖sinhWeight α‖ ^ 2 + α⁻¹ * ‖coshWeight α‖ ^ 2) =
        α * (Real.sinh α * Real.cosh α) := by
      rw [show α⁻¹ * ‖sinhWeight α‖ ^ 2 + α⁻¹ * ‖coshWeight α‖ ^ 2 =
        Real.sinh α * Real.cosh α by linarith]
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ nonzero, one_mul, one_mul] at scaled
    exact scaled
  have absolute : |α * p + q| ≤ α * (‖K d‖ * ‖sinhWeight α‖) + ‖d‖ * ‖coshWeight α‖ := by
    calc
      |α * p + q| ≤ |α * p| + |q| := abs_add_le _ _
      _ = α * |p| + |q| := by rw [abs_mul, abs_of_pos positive]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left cauchyP positive.le) cauchyQ
  have squared : (α * p + q) ^ 2 ≤
      (‖d‖ ^ 2 + α ^ 2 * ‖K d‖ ^ 2) * (‖sinhWeight α‖ ^ 2 + ‖coshWeight α‖ ^ 2) := by
    have bound : (α * p + q) ^ 2 ≤
        (α * (‖K d‖ * ‖sinhWeight α‖) + ‖d‖ * ‖coshWeight α‖) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (α * p + q)]) ((le_abs_self _).trans absolute)
    nlinarith [sq_nonneg (α * ‖K d‖ * ‖coshWeight α‖ - ‖d‖ * ‖sinhWeight α‖)]
  rw [← representation, weights] at squared
  have reduced : α * (trace d) ^ 2 * Real.cosh α ≤
      (‖d‖ ^ 2 + α ^ 2 * ‖K d‖ ^ 2) * Real.sinh α := by
    apply le_of_mul_le_mul_left (a := α * Real.cosh α) ?_ (by positivity)
    nlinarith
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, le_div_iff₀ coshPos]
  linarith

/-! Modal constant. -/

/-- `q tanh (q h) / ρ`, the reciprocal of the inviscid modal mass. -/
def sharpTraceConstant (p : Point) (k : Frequency) : ℝ :=
  waveNumber k * Real.tanh (waveNumber k * p.1.depth) / p.1.density

private theorem tanh_pos {x : ℝ} (positive : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr positive) (Real.cosh_pos x)

theorem sharpTraceConstant_pos (p : Point) (k : Frequency) : 0 < sharpTraceConstant p k :=
  div_pos (mul_pos (waveNumber_pos k) (tanh_pos (mul_pos (waveNumber_pos k) p.2.depth)))
    p.2.density

/-- The deep-water constant dominates. -/
theorem sharpTraceConstant_le (p : Point) (k : Frequency) :
    sharpTraceConstant p k ≤ waveNumber k / p.1.density := by
  unfold sharpTraceConstant
  apply div_le_div_of_nonneg_right ?_ p.2.density.le
  nlinarith [Real.tanh_lt_one (waveNumber k * p.1.depth), waveNumber_pos k]

private theorem scalar_mass_norm_sq (p : Point) (k : Frequency) (v : ScalarH p k) :
    ‖v‖ ^ 2 = p.1.density * p.1.depth * ‖K ((massCoordinates p k).symm v 0)‖ ^ 2 +
      (p.1.density / (waveNumber k ^ 2 * p.1.depth)) * ‖(massCoordinates p k).symm v 0‖ ^ 2 +
      p.1.density * p.1.depth * ‖(massCoordinates p k).symm v 1‖ ^ 2 := by
  have identity := massMap_norm_sq p k ((massCoordinates p k).symm v)
  rw [← massCoordinates_norm, ContinuousLinearEquiv.apply_symm_apply] at identity
  exact identity

private theorem scalar_trace_sharp (p : Point) (k : Frequency) (v : ScalarH p k) :
    (scalarTrace p k v) ^ 2 ≤ sharpTraceConstant p k * ‖v‖ ^ 2 := by
  let d := (massCoordinates p k).symm v 0
  have rho := p.2.density
  have depth := p.2.depth
  have wave := waveNumber_pos k
  have alpha : 0 < waveNumber k * p.1.depth := mul_pos wave depth
  have tanhPos := tanh_pos alpha
  have sharp := trace_sharp alpha d
  have mass := scalar_mass_norm_sq p k v
  have transverse : 0 ≤ p.1.density * p.1.depth * ‖(massCoordinates p k).symm v 1‖ ^ 2 := by
    positivity
  have lower : p.1.density / (waveNumber k ^ 2 * p.1.depth) *
      (‖d‖ ^ 2 + (waveNumber k * p.1.depth) ^ 2 * ‖K d‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    have expand : p.1.density / (waveNumber k ^ 2 * p.1.depth) *
        (‖d‖ ^ 2 + (waveNumber k * p.1.depth) ^ 2 * ‖K d‖ ^ 2) =
          p.1.density * p.1.depth * ‖K d‖ ^ 2 +
            p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖d‖ ^ 2 := by
      field_simp [wave.ne', depth.ne']
      ring
    rw [expand, mass]
    change _ ≤ p.1.density * p.1.depth * ‖K d‖ ^ 2 +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖d‖ ^ 2 + _
    linarith
  change (trace d) ^ 2 ≤ _
  have traceBound : (trace d) ^ 2 ≤ Real.tanh (waveNumber k * p.1.depth) /
      (waveNumber k * p.1.depth) * (‖d‖ ^ 2 + (waveNumber k * p.1.depth) ^ 2 * ‖K d‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ alpha]
    linarith
  have factor : sharpTraceConstant p k * (p.1.density / (waveNumber k ^ 2 * p.1.depth)) =
      Real.tanh (waveNumber k * p.1.depth) / (waveNumber k * p.1.depth) := by
    unfold sharpTraceConstant
    field_simp [wave.ne', depth.ne', rho.ne']
  have scaled := mul_le_mul_of_nonneg_left lower (sharpTraceConstant_pos p k).le
  rw [← mul_assoc, factor] at scaled
  exact traceBound.trans scaled

/-- The normal trace is controlled in kinetic energy at the finite-depth constant. -/
theorem normalTrace_sharp_norm_sq_le (p : Point) (k : Frequency) (v : H p k) :
    ‖normalTrace p k v‖ ^ 2 ≤ sharpTraceConstant p k * ‖v‖ ^ 2 := by
  have first := scalar_trace_sharp p k (v 0)
  have second := scalar_trace_sharp p k (v 1)
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖scalarTrace p k (v 0)‖ ^ 2 + ‖scalarTrace p k (v 1)‖ ^ 2 ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

end
end Navier.Semantics.FreeSurfaceModeSharpTrace
