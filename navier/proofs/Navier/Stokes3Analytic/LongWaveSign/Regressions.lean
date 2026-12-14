import Navier.Stokes3Analytic.LongWaveSign.Perturbation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Sign fixtures covering nonnormal, nonreal, mixed, and threshold matrices. -/

namespace Navier.Stokes3Analytic.LongWaveSign.Regressions

open scoped Matrix Matrix.Norms.L2Operator

private def pointBox (a b c d : ℚ) : EntryBox :=
  ⟨.singleton a, .singleton b, .singleton c, .singleton d⟩

private def nonnormalLeading : Matrix (Fin 2) (Fin 2) ℝ := !![1, 200; 0, 1]

private noncomputable def offDiagonalError : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1 / 100, 0]

private theorem offDiagonalError_norm : ‖offDiagonalError‖ = 1 / 100 := by
  apply le_antisymm
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have hv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) offDiagonalError v =
        PiLp.single 2 1 ((1 / 100 : ℝ) * v 0) := by
      ext i
      fin_cases i <;> simp [offDiagonalError, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv, PiLp.norm_single, norm_mul, Real.norm_eq_abs (1 / 100 : ℝ), abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 0) (by norm_num)
  · simpa [offDiagonalError] using abs_entry_le_opNorm offDiagonalError 1 0

/-- Changing a single off-diagonal entry by `1/100` flips the slow sign and certifies a
strict growth coefficient of `2/5`, though both diffusion matrices have the same diagonal. -/
theorem nonnormal_fixture {τ : ℝ} (hτ : τ ≠ 0) :
    ‖offDiagonalError‖ = 1 / 100 ∧
      (∀ i : Fin 2, (nonnormalLeading + offDiagonalError) i i = nonnormalLeading i i) ∧
      (∀ z, IsEigenvalue ((-(τ ^ 2)) • nonnormalLeading) z → z.re < 0) ∧
      ∃ z : ℝ, (2 / 5) * τ ^ 2 < z ∧
        IsEigenvalue ((-(τ ^ 2)) • (nonnormalLeading + offDiagonalError)) (z : ℂ) := by
  have hDecay : (pointBox 1 200 0 1).classify = .decay := by decide +kernel
  have hLeading : (pointBox 1 200 0 1).Contains nonnormalLeading := by
    norm_num [nonnormalLeading, pointBox, EntryBox.Contains, RationalInterval.Contains,
      RationalInterval.singleton]
  have hGrowth : (pointBox (7 / 5) 200 (1 / 100) (7 / 5)).classify = .oppositeSigns := by decide +kernel
  have hPerturbed : (pointBox (7 / 5) 200 (1 / 100) (7 / 5)).Contains
      (nonnormalLeading + offDiagonalError + (2 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    norm_num [nonnormalLeading, offDiagonalError, pointBox, EntryBox.Contains,
      RationalInterval.Contains, RationalInterval.singleton, Matrix.one_apply]
  refine ⟨offDiagonalError_norm, ?_, decay_of_classify hτ hLeading hDecay,
    growthRate_of_classify hτ hPerturbed hGrowth⟩
  intro i
  fin_cases i <;> norm_num [nonnormalLeading, offDiagonalError]

private def mixedBox : EntryBox :=
  ⟨.singleton 1, .singleton 200, ⟨0, 1 / 100, by decide +kernel⟩, .singleton 1⟩

theorem mixed_box_fixture :
    mixedBox.Contains nonnormalLeading ∧ mixedBox.Contains (nonnormalLeading + offDiagonalError) ∧
      mixedBox.detLower = -1 ∧ mixedBox.detUpper = 1 ∧ mixedBox.classify = .inconclusive := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
    norm_num [mixedBox, nonnormalLeading, offDiagonalError, EntryBox.Contains,
      RationalInterval.Contains, RationalInterval.singleton]

private def conjugateDiffusion : Matrix (Fin 2) (Fin 2) ℝ := !![2, -3; 3, 2]

theorem conjugate_pair_fixture {τ : ℝ} (hτ : τ ≠ 0) :
    IsEigenvalue conjugateDiffusion (2 + 3 * Complex.I) ∧
      IsEigenvalue conjugateDiffusion (2 - 3 * Complex.I) ∧
      ∀ z, IsEigenvalue ((-(τ ^ 2)) • conjugateDiffusion) z → z.re < -τ ^ 2 := by
  have hDecay : (pointBox 1 (-3) 3 1).classify = .decay := by decide +kernel
  have hJ : (pointBox 1 (-3) 3 1).Contains
      (conjugateDiffusion - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    norm_num [conjugateDiffusion, pointBox, EntryBox.Contains, RationalInterval.Contains,
      RationalInterval.singleton, Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [isEigenvalue_iff_product]
    apply Complex.ext <;>
      norm_num [conjugateDiffusion, Matrix.trace_fin_two_of, Matrix.det_fin_two_of,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
  · rw [isEigenvalue_iff_product]
    apply Complex.ext <;>
      norm_num [conjugateDiffusion, Matrix.trace_fin_two_of, Matrix.det_fin_two_of,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
  · simpa only [neg_mul, one_mul] using decayRate_of_classify hτ hJ hDecay

/-- Zero determinant, zero real part with positive determinant, and negative trace with positive
determinant pass neither the strict decay test nor the opposite-sign test. -/
theorem threshold_and_other_growth_fixtures :
    (pointBox 0 0 0 1).classify = .inconclusive ∧
      (pointBox 0 (-1) 1 0).classify = .inconclusive ∧
      (pointBox (-1) (-1) 1 (-1)).classify = .inconclusive := by decide +kernel

theorem rejects_reversed_bounds : RationalInterval.ofBounds? 2 1 = none := by decide +kernel

private noncomputable def toleranceCenter : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 20, 0; 0, 1 / 20]

/-- The report's `1/100` total tolerance around `(1/20) I` certifies a `1/40` decay coefficient. -/
theorem tolerance_fixture {τ ε_D C_R : ℝ} {D M R : Matrix (Fin 2) (Fin 2) ℝ}
    (hτ : τ ≠ 0) (hM : M = (-(τ ^ 2)) • D + R)
    (hD : ‖D - toleranceCenter‖ ≤ ε_D) (hR : ‖R‖ ≤ C_R * |τ| ^ 4)
    (hbudget : ε_D + C_R * τ ^ 2 ≤ 1 / 100) :
    ∀ z, IsEigenvalue M z → z.re < -(1 / 40) * τ ^ 2 := by
  let B := pointBox (1 / 40) 0 0 (1 / 40)
  have hδ : 0 ≤ (1 / 100 : ℚ) := by decide +kernel
  have hB : B.Contains (toleranceCenter + (-(1 / 40) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    norm_num [B, toleranceCenter, pointBox, EntryBox.Contains, RationalInterval.Contains,
      RationalInterval.singleton, Matrix.one_apply]
  have htotal : ε_D + C_R * τ ^ 2 ≤ ((1 / 100 : ℚ) : ℝ) := by
    simpa using hbudget
  have hJ := EntryBox.contains_pad_normalized_shift hδ hτ hM hD hR hB htotal
  have h : (B.pad (1 / 100) hδ).classify = .decay := by
    change ((pointBox (1 / 40) 0 0 (1 / 40)).pad (1 / 100) (by decide +kernel)).classify =
      .decay
    decide +kernel
  intro z hz
  rw [generator_eq_smul_normalizedDiffusion M hτ] at hz
  exact decayRate_of_classify hτ (by simpa only [neg_smul, sub_eq_add_neg] using hJ) h z hz

end Navier.Stokes3Analytic.LongWaveSign.Regressions
