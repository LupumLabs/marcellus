import Navier.Stokes3Analytic.GevreyTransport
import Navier.Stokes3Analytic.Physical

/-! A projected spectral counterexample to dropping the centre Gevrey weight. -/

namespace Navier.Stokes3Analytic.GevreyTransportRegressions

open Bilinear GevreyTransport Physical

private noncomputable def cube : Lengths :=
  ⟨fun _ => 2 * Real.pi, fun _ => by positivity⟩

private def centreMode : Mode := ![4, 0, 0]
private def inputMode : Mode := ![0, 1, 0]
private def outputMode : Mode := centreMode + inputMode

private def basis (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  PiLp.single 2 i 1

private noncomputable def pair (k : Mode) (i : Fin 3) : Coeff :=
  fun m => if m = k ∨ m = -k then basis i else 0

private theorem wave (m : Mode) (i : Fin 3) : kappa cube m i = (m i : ℝ) := by
  rw [kappa_apply]
  change 2 * Real.pi * (m i : ℝ) / (2 * Real.pi) = _
  field_simp

private theorem input_norm : ‖kappa cube inputMode‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_three, wave, inputMode, Matrix.cons_val_two]

private theorem centre_norm : ‖kappa cube centreMode‖ = 4 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_three, wave, centreMode, Matrix.cons_val_two]
  rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem output_norm_ge : (4 : ℝ) ≤ ‖kappa cube outputMode‖ := by
  have h := norm_kappa_apply_le cube outputMode (0 : Fin 3)
  simpa [wave, outputMode, centreMode, inputMode] using h

private theorem output_nonzero : outputMode ≠ 0 := by
  intro h
  have hz := congrFun h (0 : Fin 3)
  norm_num [outputMode, centreMode, inputMode] at hz

private theorem basis_norm (i : Fin 3) : ‖basis i‖ = 1 := by
  rw [basis, PiLp.norm_single, norm_one]

private theorem projection_preserves (a : ℂ) :
    leray cube outputMode (a • basis 2) = a • basis 2 := by
  ext i
  rw [leray_apply cube output_nonzero]
  have orth : dot cube outputMode (a • basis 2) = 0 := by
    simp [dot, PiLp.smul_apply, wave, outputMode, centreMode, inputMode, basis, Matrix.cons_val_two, PiLp.single_apply]
  rw [orth]
  simp

private theorem raw_term :
    term cube (pair centreMode 1) (pair inputMode 2) outputMode inputMode = Complex.I • basis 2 := by
  have hp : pair inputMode 2 inputMode = basis 2 := by simp [pair]
  have hj : pair centreMode 1 (outputMode - inputMode) = basis 1 := by simp [pair, outputMode]
  rw [term, hp, hj]
  have d : dot cube inputMode (basis 1) = 1 := by simp [dot, wave, inputMode, basis, PiLp.single_apply]
  rw [d, one_smul]

private theorem exp_gap : 4 * Real.exp 1 < Real.exp 4 - Real.exp 1 := by
  have half : (5 / 2 : ℝ) < Real.exp (3 / 2) := by
    linarith [Real.add_one_lt_exp (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
  have square := mul_lt_mul' half.le half (by norm_num) (Real.exp_pos _)
  rw [← Real.exp_add, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num] at square
  have e3 : (5 : ℝ) < Real.exp 3 := by linarith
  have h := mul_lt_mul_of_pos_left e3 (Real.exp_pos 1)
  rw [← Real.exp_add, show (1 : ℝ) + 3 = 4 by norm_num] at h
  linarith

private theorem centre_ne_neg : centreMode ≠ -centreMode := by
  intro h
  have h0 := congrFun h (0 : Fin 3)
  norm_num [centreMode] at h0

private theorem negative_center_absent : pair inputMode 2 (outputMode - -centreMode) = 0 := by
  have n₁ : outputMode - -centreMode ≠ inputMode := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num [outputMode, centreMode, inputMode] at h0
  have n₂ : outputMode - -centreMode ≠ -inputMode := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num [outputMode, centreMode, inputMode] at h0
  exact if_neg (not_or.mpr ⟨n₁, n₂⟩)

private theorem pair_isReal (k : Mode) (i : Fin 3) : IsReal (pair k i) := by
  intro m n
  have mirror : (-m = k ∨ -m = -k) ↔ (m = k ∨ m = -k) := by
    rw [neg_eq_iff_eq_neg, neg_inj, or_comm]
  simp only [pair, mirror]
  split
  · simp [basis, PiLp.single_apply, apply_ite]
  · simp

private theorem pair_solenoidal {k : Mode} {i : Fin 3} (orth : k i = 0) :
    Solenoidal cube (pair k i) := by
  intro m
  change dot cube m (pair k i m) = 0
  by_cases hm : m = k ∨ m = -k
  · have mi : m i = 0 := by rcases hm with rfl | rfl <;> simp [orth]
    simp [pair, hm, dot, wave, basis, PiLp.single_apply, mi]
  · simp [pair, hm, dot]

private def centreModes : Finset Mode := {centreMode, -centreMode}

private theorem pair_support (k : Mode) (i : Fin 3) (m : Mode)
    (outside : m ∉ ({k, -k} : Finset Mode)) : pair k i m = 0 := by
  simpa [pair] using (if_neg outside : (if m ∈ ({k, -k} : Finset Mode) then basis i else 0) = 0)

private theorem input_weight {K : ℝ} (cap : 5 ≤ K) : cappedWeight 1 K cube inputMode = Real.exp 1 := by
  simp [cappedWeight, input_norm, min_eq_left (show (1 : ℝ) ≤ K by linarith)]

private theorem output_weight_ge {K : ℝ} (cap : 5 ≤ K) :
    Real.exp 4 ≤ cappedWeight 1 K cube outputMode := by
  simp only [cappedWeight, one_mul, Real.exp_le_exp]
  exact le_min output_norm_ge (by linarith)

private theorem comparison {K : ℝ} (cap : 5 ≤ K) :
    (∑ m ∈ centreModes, (‖kappa cube m‖ * ‖pair centreMode 1 m‖) *
      (‖kappa cube (outputMode - m)‖ * cappedWeight 1 K cube (outputMode - m) * ‖pair inputMode 2 (outputMode - m)‖)) <
      ‖commutator 1 K cube (pair centreMode 1) (pair inputMode 2) outputMode‖ := by
  have index : outputMode - centreMode = inputMode := by simp [outputMode]
  have weight_gap : 4 * Real.exp 1 < cappedWeight 1 K cube outputMode - Real.exp 1 :=
    exp_gap.trans_le (sub_le_sub_right (output_weight_ge cap) _)
  have nonneg : 0 ≤ cappedWeight 1 K cube outputMode - Real.exp 1 :=
    (mul_nonneg (by norm_num) (Real.exp_pos 1).le).trans weight_gap.le
  have zero_term : term cube (pair centreMode 1) (pair inputMode 2) outputMode (outputMode - -centreMode) = 0 := by
    rw [term, negative_center_absent]
    simp
  rw [commutator_eq_leray_sum 1 K centreModes (pair_support centreMode 1) outputMode]
  rw [centreModes, Finset.sum_pair centre_ne_neg, Finset.sum_pair centre_ne_neg, index]
  rw [raw_term, zero_term, smul_zero, add_zero, input_weight cap, smul_smul, projection_preserves]
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonneg,
    Complex.norm_I, basis_norm, mul_one, mul_one]
  rw [negative_center_absent]
  simpa [pair, centre_norm, input_norm, basis_norm] using weight_gap

/-- The projected finite-cap commutator can violate the proposed estimate with the unweighted
centre moment even for real, solenoidal, finitely supported coefficients on a cubic torus. -/
theorem unweighted_centre_moment_fails :
    ∃ (L : Lengths) (z e : Coeff) (s t : Finset Mode) (l : Mode),
      IsReal z ∧ IsReal e ∧ Solenoidal L z ∧ Solenoidal L e ∧
      (∀ m ∉ s, z m = 0) ∧ (∀ m ∉ t, e m = 0) ∧
      ∀ K : ℝ, 5 ≤ K →
        (∑ m ∈ s, (‖kappa L m‖ * ‖z m‖) *
          (‖kappa L (l - m)‖ * cappedWeight 1 K L (l - m) * ‖e (l - m)‖)) <
          ‖commutator 1 K L z e l‖ := by
  refine ⟨cube, pair centreMode 1, pair inputMode 2, centreModes, {inputMode, -inputMode}, outputMode, pair_isReal _ _, pair_isReal _ _,
    pair_solenoidal (k := centreMode) (i := 1) ?_, pair_solenoidal (k := inputMode) (i := 2) ?_, pair_support centreMode 1,
    pair_support inputMode 2,
    fun _ cap => comparison cap⟩
  · rfl
  · rfl

end Navier.Stokes3Analytic.GevreyTransportRegressions

/-- info: 'Navier.Stokes3Analytic.GevreyTransportRegressions.unweighted_centre_moment_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.GevreyTransportRegressions.unweighted_centre_moment_fails
