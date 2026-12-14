import Mathlib.Analysis.Normed.Module.FiniteDimension
import Navier.SourceAwareSchurReturnHypotheses

/-! Quantitative inversion from a finite left defect. -/

namespace Navier.Analysis

set_option autoImplicit false

/-- Finite dimension makes injectivity sufficient. The estimate uses the same
approximation in both the defect and the numerator. -/
theorem finite_inverse_of_left_defect {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (J A : S →L[ℝ] S)
    {δ a : ℝ} (gap : δ < 1) (defect : ‖ContinuousLinearMap.id ℝ S - A.comp J‖ ≤ δ)
    (bound : ‖A‖ ≤ a) :
    ∃ core : S ≃L[ℝ] S, core.toContinuousLinearMap = J ∧
      ‖core.symm.toContinuousLinearMap‖ ≤ a / (1 - δ) := by
  have bij := SourceAwareSchurReturnHypotheses.core_bijective A J (defect.trans_lt gap)
  let core := (LinearEquiv.ofBijective J.toLinearMap bij).toContinuousLinearEquiv
  have eq : core.toContinuousLinearMap = J := by ext x; rfl
  have pos := sub_pos.mpr gap
  refine ⟨core, eq, core.symm.toContinuousLinearMap.opNorm_le_bound
    (div_nonneg ((norm_nonneg _).trans bound) pos.le) fun y => ?_⟩
  let x := core.symm y
  have hxy : J x = y := by rw [← eq]; exact core.apply_symm_apply y
  have err : ‖x - A y‖ ≤ δ * ‖x‖ := by
    simpa [hxy] using ((ContinuousLinearMap.id ℝ S - A.comp J).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right defect (norm_nonneg x))
  change ‖x‖ ≤ a / (1 - δ) * ‖y‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ pos).mpr
  have applied := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg y))
  linarith only [norm_le_norm_sub_add x (A y), err, applied]

end Navier.Analysis

/-- info: 'Navier.Analysis.finite_inverse_of_left_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.finite_inverse_of_left_defect
