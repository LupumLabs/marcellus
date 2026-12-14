import Navier.Stokes3Analytic.TransientGain.Equilibrium.Residual
import Navier.Stokes3Analytic.TransientGain.Equilibrium.SensitivityL2
import Navier.Stokes3Analytic.TransientGain.Equilibrium.SmallTrial

/-! Attach the 32-row polynomial to the selected exact equilibrium with the complete steady residual. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

noncomputable section

def smallTrialCoefficients : Coeff := fun l => imaginaryRow (rowReal (smallTrial l))

private theorem smallTrialCoefficients_eq_zero {l : Mode} (hl : l ∉ smallTrialSupport) :
    smallTrialCoefficients l = 0 := by
  rw [smallTrialCoefficients, smallTrial_eq_zero hl]
  ext j
  simp [imaginaryRow_apply, rowReal]

theorem smallTrial_polynomial : EquilibriumPolynomial smallTrialCoefficients := by
  refine ⟨⟨smallTrialSupport, fun _ => smallTrialCoefficients_eq_zero⟩, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact smallTrialCoefficients_eq_zero (fun hm => hl (smallTrialSupport_primitive hm))
  · exact smallTrialCoefficients_eq_zero (fun hm => smallTrialSupport_ne_zero hm rfl)
  · intro l j
    simp [smallTrialCoefficients, smallTrial_neg, imaginaryRow_apply, rowReal, map_mul]
  · intro l
    change Bilinear.dot equilibriumLengths l (imaginaryRow (rowReal (smallTrial l))) = 0
    have h := congrArg (fun q : ℚ => (q : ℝ)) (smallTrial_solenoidal l)
    simp only [rowDot, Rat.cast_sum, Rat.cast_intCast, Rat.cast_mul, Rat.cast_zero] at h
    simp only [dot_imaginaryRow, ordinaryNormalReal, rowDot, rowReal, h,
      mul_zero, Complex.ofReal_zero]

private theorem ordinaryNormalReal_dot_word (l : Mode) (v : Mode) (q : ℝ) :
    rowDot (ordinaryNormalReal l) (fun j => (v j : ℝ) / q) =
      ((rowDot (ordinaryNormal l) v : ℤ) : ℝ) / q := by
  simp only [rowDot, ordinaryNormalReal, ← mul_div_assoc, ← Finset.sum_div, Int.cast_sum, Int.cast_mul]

private theorem smallTrial_flux_real (l : Mode) (j : Fin 3) :
    (∑ m ∈ smallTrialSupport, rowDot (ordinaryNormalReal l) (rowReal (smallTrial (l - m))) *
      rowReal (smallTrial m) j) =
      (smallTrialFluxWords l j : ℝ) / (smallTrialDenominator : ℝ) ^ 2 := by
  have hrow (m : Mode) : rowReal (smallTrial m) =
      fun j => (smallTrialWords m j : ℝ) / (smallTrialDenominator : ℝ) := by
    funext j
    simp only [rowReal, smallTrial, Rat.cast_div, Rat.cast_intCast]
  simp only [smallTrialFluxWords, Int.cast_sum, Finset.sum_div, Int.cast_mul, hrow,
    ordinaryNormalReal_dot_word, div_mul_div_comm, pow_two]

/-- Each complex residual row is the checked quadratic in `π`, with coefficients
from the full unshifted convolution and the specified force. -/
theorem smallTrial_residual_at (l : Mode) :
    steadyResidual smallTrialCoefficients l =
      imaginaryRow (fun j => Real.pi ^ 2 * rowReal (smallTrialAlphaQ l) j +
        Real.pi * rowReal (smallTrialBetaQ l) j) := by
  have hzero : ∀ l ∉ smallTrialSupport, rowReal (smallTrial l) = 0 := by
    intro m hm
    rw [smallTrial_eq_zero hm]
    exact funext fun j => by simp [rowReal]
  change steadyResidual (fun m => imaginaryRow (rowReal (smallTrial m))) l = _
  rw [steadyResidual_imaginaryRow_finite _ _ hzero smallTrial_polynomial.solenoidal l]
  congr 1
  funext j
  have hf : (fun k => ∑ m ∈ smallTrialSupport,
      rowDot (ordinaryNormalReal l) (rowReal (smallTrial (l - m))) * rowReal (smallTrial m) k) =
      fun k => (smallTrialFluxWords l k : ℝ) / (smallTrialDenominator : ℝ) ^ 2 :=
    funext (smallTrial_flux_real l)
  dsimp only
  rw [hf, smallTrial_flux_real l j, ordinaryNormalReal_dot_word, kappa_norm_sq_eq_ordinaryNormal]
  simp only [smallTrialAlphaQ, smallTrialBetaQ, ordinaryNormalReal, rowReal, Rat.cast_intCast,
    Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  simp only [rowDot, ordinaryNormalReal, Int.cast_sum, Int.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- All possible outputs are covered, including the quadratic products outside the trial. -/
theorem smallTrial_residual_eq_zero {l : Mode} (hl : l ∉ smallResidualSupport) :
    steadyResidual smallTrialCoefficients l = 0 := by
  have ht : l ∉ smallTrialSupport := fun h => hl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hg : l ∉ witnessSupport := fun h => hl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hm (m : Mode) (h : m ∈ smallTrialSupport) : l - m ∉ smallTrialSupport := by
    intro he
    exact hl (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(l - m, m), Finset.mem_product.mpr ⟨he, h⟩, sub_add_cancel _ _⟩))
  have hz : smallTrialFluxWords l = 0 := by
    funext j
    unfold smallTrialFluxWords
    apply Finset.sum_eq_zero
    intro m h
    simp [smallTrialWords_eq_zero (hm m h), rowDot]
  rw [smallTrial_residual_at]
  convert imaginaryRow_zero using 2
  funext j
  simp [smallTrialAlphaQ, smallTrialBetaQ, hz, smallTrial_eq_zero ht, seedAmplitudes,
    seedNumerator_eq_zero hg, rowReal, rowDot]

private theorem pi_quadratic_approx (a b : ℝ) :
    |Real.pi ^ 2 * a + Real.pi * b| ≤
      |(smallResidualPiQ : ℝ) ^ 2 * a + (smallResidualPiQ : ℝ) * b| + (8 * |a| + |b|) / 100000000 := by
  let p : ℝ := smallResidualPiQ
  have hp : p = 314159265 / 100000000 := by norm_num [p, smallResidualPiQ]
  have hd : |Real.pi - p| ≤ 1 / 100000000 := by
    rw [abs_le, hp]
    constructor
    · linarith only [Real.pi_gt_d20]
    · linarith only [Real.pi_lt_d20]
  have hsum : |Real.pi + p| ≤ 8 := by
    rw [abs_le, hp]
    constructor
    · linarith only [Real.pi_pos]
    · linarith only [Real.pi_lt_d2]
  have he : |(Real.pi + p) * a + b| ≤ 8 * |a| + |b| := by
    calc
      _ ≤ |(Real.pi + p) * a| + |b| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)) le_rfl
  calc
    _ = |(p ^ 2 * a + p * b) + (Real.pi - p) * ((Real.pi + p) * a + b)| := by congr 1; ring
    _ ≤ |p ^ 2 * a + p * b| + |(Real.pi - p) * ((Real.pi + p) * a + b)| := abs_add_le _ _
    _ ≤ |p ^ 2 * a + p * b| + (1 / 100000000) * (8 * |a| + |b|) := by
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul hd he (abs_nonneg _) (by norm_num))
    _ = _ := by dsimp [p]; ring

private theorem smallResidual_abs_le (l : Mode) (j : Fin 3) :
    |Real.pi ^ 2 * rowReal (smallTrialAlphaQ l) j + Real.pi * rowReal (smallTrialBetaQ l) j| ≤
      (smallResidualQuantized l j : ℝ) / (smallResidualQuantum : ℝ) := by
  let a := smallTrialAlphaQ l j
  let b := smallTrialBetaQ l j
  let p := smallResidualPiQ
  let m := |p ^ 2 * a + p * b| + (8 * |a| + |b|) / 100000000
  let q : ℚ := (smallResidualQuantum : ℚ) * m
  have hceil : q ≤ (smallResidualQuantized l j : ℚ) := by
    change q ≤ (⌈q⌉.toNat : ℚ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg (by dsimp [q, m]; positivity))]
    exact Int.le_ceil q
  have hcast := (Rat.cast_le (K := ℝ)).mpr hceil
  have hm : (m : ℝ) ≤ (smallResidualQuantized l j : ℝ) / (smallResidualQuantum : ℝ) := by
    apply (le_div_iff₀ (by norm_num [smallResidualQuantum])).mpr
    simp only [q, Rat.cast_mul, Rat.cast_natCast] at hcast
    simpa only [mul_comm] using hcast
  refine (pi_quadratic_approx (a : ℝ) (b : ℝ)).trans ?_
  simpa only [m, p, Rat.cast_add, Rat.cast_sub, Rat.cast_abs, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using hm

theorem smallTrial_residualL2_le : steadyResidualL2 smallTrialCoefficients ≤ (17 / 1000 : ℝ) := by
  apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 17 / 1000)).mpr
  rw [tsum_eq_sum (s := smallResidualSupport)]
  · simp only [smallTrial_residual_at, imaginaryRow_norm_sq]
    calc
      _ ≤ ∑ l ∈ smallResidualSupport, ∑ j, ((smallResidualQuantized l j : ℝ) / (smallResidualQuantum : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (smallResidual_abs_le l j) 2
      _ = ((∑ l ∈ smallResidualSupport, ∑ j, (smallResidualQuantized l j) ^ 2 : ℕ) : ℝ) /
          (smallResidualQuantum : ℝ) ^ 2 := by simp only [div_pow, Finset.sum_div, Nat.cast_sum, Nat.cast_pow]
      _ ≤ _ := by
        have hnum : ((∑ l ∈ smallResidualSupport, ∑ j, (smallResidualQuantized l j) ^ 2 : ℕ) : ℝ) ≤
            ((1700000^2 : ℕ) : ℝ) := Nat.cast_le.mpr smallResidualQuantized_sum_le
        exact (div_le_div_of_nonneg_right hnum
          (by positivity)).trans (by norm_num [smallResidualQuantum])
  · intro l hl
    simp [smallTrial_residual_eq_zero hl]

theorem smallTrial_l2_error (base : SelectedEquilibrium) (attach : ResidualAttachment base) :
    coefficientL2 (base.coefficients - smallTrialCoefficients) ≤ 8 * (17 / 1000 : ℝ) :=
  (attach.l2_le smallTrialCoefficients smallTrial_polynomial).trans
    (mul_le_mul_of_nonneg_left smallTrial_residualL2_le (by norm_num))

private theorem euclideanNorm_le_sum {K : Type*} [RCLike K] (v : EuclideanSpace K (Fin 3)) :
    ‖v‖ ≤ ∑ j, ‖v j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

private def smallTrialH0UpperQ : ℚ :=
  (63 / 300) * ∑ l ∈ smallTrialSupport, (∑ j, |(ordinaryNormal l j : ℚ)|) * ∑ j, |smallTrial l j|

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem smallTrialH0UpperQ_le : smallTrialH0UpperQ ≤ 12 := by
  decide +kernel

theorem smallTrial_H0_le : H 0 equilibriumLengths smallTrialCoefficients ≤ 12 := by
  have hk (l : Mode) : ‖kappa equilibriumLengths l‖ ≤ (63 / 300 : ℝ) * ∑ j, |(ordinaryNormal l j : ℝ)| := by
    calc
      _ ≤ ∑ j, ‖kappa equilibriumLengths l j‖ := euclideanNorm_le_sum _
      _ = (Real.pi / 15) * ∑ j, |(ordinaryNormal l j : ℝ)| := by
        simp only [kappa_eq_ordinaryNormal, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 15)), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2])
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hy (l : Mode) : ‖smallTrialCoefficients l‖ ≤ ∑ j, |rowReal (smallTrial l) j| := by
    simpa [smallTrialCoefficients, imaginaryRow_apply, Real.norm_eq_abs] using
      euclideanNorm_le_sum (smallTrialCoefficients l)
  rw [H, tsum_eq_sum (s := smallTrialSupport)]
  · calc
      _ ≤ ∑ l ∈ smallTrialSupport, ((63 / 300 : ℝ) * ∑ j, |(ordinaryNormal l j : ℝ)|) *
          ∑ j, |rowReal (smallTrial l) j| := by
        simp only [weight, zero_mul, Real.exp_zero, one_mul]
        refine Finset.sum_le_sum fun l _ => mul_le_mul (hk l) (hy l) (norm_nonneg _) ?_
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (smallTrialH0UpperQ : ℝ) := by
        simp only [smallTrialH0UpperQ, rowReal, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Rat.cast_intCast,
          Rat.cast_div, Rat.cast_ofNat]
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ ≤ _ := by
        simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr smallTrialH0UpperQ_le
  · intro l hl
    simp [smallTrialCoefficients_eq_zero hl]

/-- The supplied unweighted Wiener attachment evaluated at this same certified trial. -/
theorem smallTrial_wiener_error (base : SelectedEquilibrium) (attach : ResidualAttachment base) :
    normRho 0 equilibriumLengths (base.coefficients - smallTrialCoefficients) ≤ 378 := by
  have hf : 100 * (1 + 112 * (67 / 60) + 8 * H 0 equilibriumLengths smallTrialCoefficients) ≤
      (100 * (1 + 112 * (67 / 60) + 8 * 12) : ℝ) := by linarith [smallTrial_H0_le]
  calc
    _ ≤ _ := attach.wiener_le smallTrialCoefficients smallTrial_polynomial
    _ ≤ (100 * (1 + 112 * (67 / 60) + 8 * 12) : ℝ) * steadyResidualL2 smallTrialCoefficients :=
      mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)
    _ ≤ (100 * (1 + 112 * (67 / 60) + 8 * 12) : ℝ) * (17 / 1000) :=
      mul_le_mul_of_nonneg_left smallTrial_residualL2_le (by norm_num)
    _ ≤ _ := by norm_num

theorem smallTrial_form_gt : (44 / 1000 : ℝ) < trialForm smallTrial := by
  rw [trialForm, sparseForm_eq_convectionCoeff, convectionCoeff_eq_cast,
    witnessGradientSq_eq, witnessGradientSqQ_eq]
  have hc : (1557 / 100000 : ℝ) < (smallTrialConvectionCoefficient : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr smallTrialConvectionCoefficient_gt
  have hp := mul_lt_mul_of_pos_left hc Real.pi_pos
  have hlow := mul_lt_mul_of_pos_right Real.pi_gt_d2 (show (0 : ℝ) < 1557 / 100000 by norm_num)
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2)
    (show (0 : ℝ) ≤ (2987698733 / 307200000000) / 20 by norm_num)
  change (44 / 1000 : ℝ) < Real.pi * (smallTrialConvectionCoefficient : ℝ) - _
  push_cast
  nlinarith only [hp, hlow, hu]

private theorem smallTrial_difference_summable (base : SelectedEquilibrium) :
    Summable fun l => ‖(base.coefficients - smallTrialCoefficients) l‖ := by
  have hs : InX 0 equilibriumLengths smallTrialCoefficients := by
    unfold InX
    exact summable_of_ne_finset_zero (s := smallTrialSupport) fun _ h => by
      simp [smallTrialCoefficients_eq_zero h]
  simpa [InX, weight] using base.inX.sub hs

private theorem smallTrial_difference_sq_summable (base : SelectedEquilibrium) :
    Summable fun l => ‖(base.coefficients - smallTrialCoefficients) l‖ ^ 2 := by
  have hm : Memℓp (base.coefficients - smallTrialCoefficients) 1 := by
    apply memℓp_gen
    simpa using smallTrial_difference_summable base
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (hm.of_exponent_ge (by norm_num : (1 : ENNReal) ≤ 2)).summable (by norm_num)

theorem selectedEquilibrium_form_error (base : SelectedEquilibrium) (attach : ResidualAttachment base) :
    |sparseForm base.amplitudes - trialForm smallTrial| ≤ (7 / 25 : ℝ) * (8 * (17 / 1000)) := by
  have hcoeff : (fun l => imaginaryRow (base.amplitudes l - rowReal (smallTrial l))) =
      base.coefficients - smallTrialCoefficients := by
    funext l
    rw [imaginaryRow_sub, ← base.coefficients_eq_imaginaryRow]
    rfl
  have hsum : Summable fun l => ‖imaginaryRow (base.amplitudes l - rowReal (smallTrial l))‖ ^ 2 := by
    have h (l : Mode) : imaginaryRow (base.amplitudes l - rowReal (smallTrial l)) =
        (base.coefficients - smallTrialCoefficients) l := congrFun hcoeff l
    simpa only [h] using smallTrial_difference_sq_summable base
  have hb := (Rat.cast_le (K := ℝ)).mpr convectionCovector_square
  push_cast at hb
  have hcov : Real.pi ^ 2 * (∑ l ∈ witnessDifferences, ∑ j, (rowReal (convectionRowQ l) j) ^ 2) ≤
      (7 / 25 : ℝ) ^ 2 := by
    have hpi : Real.pi ≤ (63 / 20 : ℝ) := Real.pi_lt_d2.le.trans (by norm_num)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Real.pi_pos.le hpi 2)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    simpa only [rowReal] using hb
  have he := sparseForm_error_l2 base.amplitudes (fun l => rowReal (smallTrial l))
    (7 / 25) (by norm_num) hcov hsum
  change |sparseForm base.amplitudes - trialForm smallTrial| ≤ _ at he
  rw [hcoeff] at he
  exact he.trans (mul_le_mul_of_nonneg_left (smallTrial_l2_error base attach) (by norm_num))

theorem selectedEquilibrium_form_gt (base : SelectedEquilibrium) (attach : ResidualAttachment base) :
    (592 / 100000 : ℝ) < sparseForm base.amplitudes := by
  have hform := smallTrial_form_gt
  have herr := (abs_le.mp (selectedEquilibrium_form_error base attach)).1
  linarith only [hform, herr]

/-- The exact equilibrium has a strictly positive normalized witness rate with a
margin of `0.01` per unit of physical time. -/
theorem selectedEquilibrium_form_margin (base : SelectedEquilibrium) (attach : ResidualAttachment base) :
    (1 / 100 : ℝ) * witnessNormSq < 2 * sparseForm base.amplitudes := by
  rw [witnessNormSq_eq, witnessNormSqQ_eq]
  push_cast
  linarith only [selectedEquilibrium_form_gt base attach]

end

/-- info: 'Navier.Stokes3Analytic.TransientGain.selectedEquilibrium_form_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedEquilibrium_form_margin

end Navier.Stokes3Analytic.TransientGain
