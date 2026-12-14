import Navier.Stokes3Analytic.Observation.HeatHighBand
import Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions

/-! Concrete complete-source, retained-history, cutoff, and singular-lag controls. -/

namespace Navier.Stokes3Analytic.Observation.HeatHighBandRegressions

open Set MeasureTheory Bilinear Mild Local Trace Pressure
open HeatIntegral HeatTerminal HeatRow HeatSignedCollar HeatMixedColumn HeatMixedColumnTime HeatHighBand
open Reference.FinitePath HeatSignedCollarRegressions HeatSignedCollarPhysicalRegressions
open HeatMixedColumnRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

theorem zero_heat_all (L : Lengths) (nu : ℝ) (z : Coeff) : S nu 0 L z = z := by
  funext l
  simp [S, heat]

theorem cutoff_boundary : highWeight periods 1 mode = 0 ∧ highWeight periods 0 mode = 1 := by
  norm_num [highWeight, mode, kappa_periods, EuclideanSpace.norm_eq,
    Fin.sum_univ_three, Matrix.cons_val_two]

theorem tail_peak_boundary : tailKernel 1 1 (1 / 2) = Real.exp (-(1 / 2)) := by
  norm_num [tailKernel]

/-- The actual diagonal row mass satisfies a strictly smaller allowance. -/
theorem strict_quadratic_allowance :
    rowMass ⊤ periods phaseRow (S 0 0 periods (B periods velocity3 velocity3)) ≤
        (phaseDerivative + 1) * (interactingMass 1 + 1) ^ 2 / 2 ∧
      (phaseDerivative + 1) * (interactingMass 1 + 1) ^ 2 / 2 <
        (phaseDerivative + 1) * (interactingMass 1 + 1) ^ 2 := by
  have knonneg : 0 ≤ phaseDerivative + 1 := by linarith [phaseDerivative_nonneg]
  have check : MultiplierBound ⊤ periods phaseRow 0 0 0 1 (phaseDerivative + 1) := by
    intro l hl hz
    exact (finite_row_multiplier (L := periods) phaseRow_finite (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 0) 1 l hl hz).trans (by
        simp only [weight_zero, mul_one]
        change phaseDerivative ≤ phaseDerivative + 1
        linarith)
  have radius : normRho 0 periods velocity3 ≤ interactingMass 1 + 1 := by
    simp only [interactingMass, Complex.ofReal_one, one_smul]
    linarith
  refine ⟨(HeatQuadraticPair.quadratic_rowMass_half (h := phaseRow) (nu := 0) (lag := 0)
    (K := phaseDerivative + 1) (r := interactingMass 1 + 1) velocity3_solenoidal
    (inX velocity3_finite 0 periods) knonneg check radius).2, ?_⟩
  have positiveK : 0 < phaseDerivative + 1 := by linarith [phaseDerivative_nonneg]
  have positiveR : 0 < interactingMass 1 + 1 := by
    have nonneg : 0 ≤ interactingMass 1 := normRho_nonneg 0 periods ((1 : ℂ) • velocity3)
    linarith
  have positive := mul_pos positiveK (sq_pos_of_pos positiveR)
  linarith

theorem nonlinear_output : output ∉ carrier3 ∧
    B periods velocity3 velocity3 output 2 = 2 * Complex.I := by
  refine ⟨by decide, ?_⟩
  rw [B, Reference.Residual.convolve_eq_sum velocity3_finite]
  norm_num [carrier3, velocity3, term, dot, leray, PiLp.inner_apply, kappaC,
    kappa_periods, output, ex, ey, ez, Reference.Residual.complexVector,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.empty_eq]
  ring

/-- A standalone Duhamel source control. The constant candidate velocity is
not asserted to solve Navier-Stokes. Its zero reference has zero actual defect. -/
def candidateSource : ℝ → Coeff := HeatReference.nonlinear periods (fun _ => velocity3) (zeroPiece periods).value

theorem candidateSource_eq : candidateSource = fun _ => -B periods velocity3 velocity3 := by
  funext t
  have h := Error.B_error (ρ := 0) le_rfl velocity3_solenoidal
    (show Solenoidal periods (0 : Coeff) from fun _ => by simp)
    (inX velocity3_finite 0 periods) (by simp [InX])
  have zeroB : B periods (0 : Coeff) 0 = 0 := by funext l; exact B_zero_left periods 0 l
  simpa only [candidateSource, zeroPiece, HeatReference.nonlinear, zeroB, zero_sub] using h.symm

theorem candidate_defect_zero : (zeroPiece periods).defect 0 0 = 0 := by
  funext t l
  simp [FinitePiece.defect, zeroPiece, Reference.Residual.actual,
    Reference.Residual.diagonal, B_zero_left]

theorem complete_high_source_generation :
    IsReal velocity3 ∧ (zeroPiece periods).defect 0 0 = 0 ∧
      (heatIntegral 0 periods 3 0 3 candidateSource) output 2 = -6 * Complex.I ∧
      0 < mass periods 1 (heatIntegral 0 periods 3 0 3 candidateSource) := by
  have integral : heatIntegral 0 periods 3 0 3 candidateSource =
      (3 : ℂ) • (-B periods velocity3 velocity3) := by
    ext l j
    simp only [candidateSource_eq, heatIntegral, zero_heat, intervalIntegral.integral_const,
      Pi.smul_apply, Pi.neg_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    norm_num
  have coefficient : (heatIntegral 0 periods 3 0 3 candidateSource) output 2 = -6 * Complex.I := by
    rw [integral]
    simp only [Pi.smul_apply, Pi.neg_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      nonlinear_output.2]
    ring
  refine ⟨velocity3_real, candidate_defect_zero, coefficient, ?_⟩
  have finite : InX 0 periods (heatIntegral 0 periods 3 0 3 candidateSource) := by
    rw [integral]
    simpa only [smul_neg, neg_smul] using
      inX ((Reference.Residual.B_onCarrier velocity3_finite velocity3_finite periods).smul (-(3 : ℂ))) 0 periods
  have one := (mass_summable (F := 1) finite).le_tsum output
    (fun l _ => mul_nonneg (highWeight_nonneg periods 1 l) (norm_nonneg _))
  have high : highWeight periods 1 output = 1 := by
    norm_num [highWeight, output, ex, ey, kappa_periods, EuclideanSpace.norm_eq,
      Fin.sum_univ_three, Matrix.cons_val_two]
  rw [high, one_mul] at one
  have nonzero : (heatIntegral 0 periods 3 0 3 candidateSource) output ≠ 0 := by
    intro zero
    have h := congrArg (fun z : HeatMixedColumn.Vector => z 2) zero
    rw [coefficient] at h
    norm_num at h
  exact (norm_pos_iff.mpr nonzero).trans_le one

theorem high_high_low_retained :
    2 < ‖kappa periods highMode‖ ∧ 2 < ‖kappa periods returnInput‖ ∧
      ‖kappa periods ey‖ ≤ 2 ∧
      (B periods highReference returnError + B periods returnError highReference) ey 2 = 10 * Complex.I := by
  refine ⟨?_, ?_, ?_, high_high_return.2.2.2⟩
  · norm_num [highMode, kappa_periods, EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · norm_num [returnInput, kappa_periods, EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · norm_num [ey, kappa_periods, EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two]

theorem simultaneous_band_prices : bandPrice 10 3 2 5 = 29 ∧
    bandPrice 10 3 2 5 < (10 : ℝ) * 2 + 3 * 5 ∧
    bandPrice 10 3 2 5 < (10 : ℝ) * 5 ∧ bandPrice 10 30 2 5 = 50 ∧
    bandPrice 10 3 5 2 = 50 ∧ bandPrice 10 0 2 5 = 20 ∧
    bandPrice 0 3 2 5 = 0 ∧ bandPrice 10 3 2 2 = 20 := by norm_num [bandPrice]

theorem mass_complex_shear (k : ℂ) : mass periods 0 (k • testShear) = 2 * ‖k‖ := by
  rw [mass, tsum_eq_sum (s := {mode, -mode}) fun l hl => by simp [shear_finite l hl]]
  norm_num [highWeight, testShear, HeatSignedCollarRegressions.shear, mode, kappa_periods,
    EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two, norm_smul]
  ring

theorem mass_scaled_shear (k : ℝ) : mass periods 0 ((k : ℂ) • testShear) = 2 * |k| := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using mass_complex_shear (k : ℂ)

/-- Three original slabs, including both interior seams and the explicit final trace. -/
def seamHistory : History periods 3 3 where
  node i := i
  monotone := by intro i j h; change (i : ℝ) ≤ (j : ℝ); exact_mod_cast h
  initial := by norm_num
  terminal := by norm_num
  piece i := stationary (if i = 0 then 1 else if i = 1 then 2 else 4)

theorem seamHistory_debts :
    mass periods 0 (0 - (seamHistory.piece 3).value 3) = 8 ∧
      mass periods 0 (0 - (seamHistory.piece 0).value 0) = 2 ∧
      (∑ i ∈ Finset.range 3, mass periods 0 (seamHistory.jump i)) = 6 := by
  have jump0 : seamHistory.jump 0 = (1 : ℂ) • testShear := by
    change (2 : ℂ) • testShear - (1 : ℂ) • testShear = _
    module
  have jump1 : seamHistory.jump 1 = (2 : ℂ) • testShear := by
    change (4 : ℂ) • testShear - (2 : ℂ) • testShear = _
    module
  have jump2 : seamHistory.jump 2 = 0 := by
    change (4 : ℂ) • testShear - (4 : ℂ) • testShear = _
    exact sub_self _
  constructor
  · rw [zero_sub, mass_neg]
    change mass periods 0 ((4 : ℂ) • testShear) = 8
    rw [mass_complex_shear]
    norm_num
  constructor
  · rw [zero_sub, mass_neg]
    change mass periods 0 ((1 : ℂ) • testShear) = 2
    rw [mass_complex_shear]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [jump0, jump1, jump2, mass_complex_shear, mass_complex_shear]
    norm_num [mass]

theorem dropping_initial_or_seam_unsound :
    (∑ i ∈ Finset.range 3, mass periods 0 (seamHistory.jump i)) <
      mass periods 0 (0 - (seamHistory.piece 3).value 3) ∧
      mass periods 0 (0 - (seamHistory.piece 0).value 0) <
        mass periods 0 (0 - (seamHistory.piece 3).value 3) := by
  rw [seamHistory_debts.1, seamHistory_debts.2.1, seamHistory_debts.2.2]
  norm_num

private theorem heatIntegral_zero (nu T a b : ℝ) :
    heatIntegral nu periods T a b 0 = 0 := by
  funext l
  simp [heatIntegral, S]

private theorem mass_zero (F : ℝ) : mass periods F 0 = 0 := by
  simp [mass]

theorem stationary_nonlinear_zero (k : ℝ) :
    HeatReference.nonlinear periods (fun _ => 0) (stationary k).value = 0 := by
  funext t
  have h := Error.B_error (ρ := 0) le_rfl
    (show Solenoidal periods (0 : Coeff) from fun _ => by simp)
    ((stationary k).solenoidal t) (by simp [InX]) (inX ((stationary k).finite t) 0 periods)
  have zeroB : B periods (0 : Coeff) 0 = 0 := by
    funext l
    exact B_zero_left periods 0 l
  simpa only [zeroB, sub_zero, stationary, stationary_B_zero, HeatReference.nonlinear, Pi.zero_apply]
    using h.symm

theorem stationary_zero_viscosity_defect (k : ℝ) : (stationary k).defect 0 0 = 0 := by
  funext t l
  change (0 : HeatMixedColumn.Vector) +
    Reference.Residual.diagonal 0 periods ((k : ℂ) • testShear - 0) l +
      B periods ((k : ℂ) • testShear) ((k : ℂ) • testShear) l = 0
  rw [stationary_B_zero]
  simp [Reference.Residual.diagonal]

/-- This bound uses the actual original zero mild path on all three slabs. -/
theorem seamHistory_mass_le :
    mass periods 0 (0 - (seamHistory.piece 3).value 3) ≤ 2 + 6 := by
  have nonlinear : ∀ i, HeatReference.nonlinear periods (fun _ => 0) (seamHistory.piece i).value = 0 := by
    intro i
    exact stationary_nonlinear_zero _
  have defect : ∀ i, (seamHistory.piece i).defect 0 0 = 0 := by
    intro i
    exact stationary_zero_viscosity_defect _
  have bound := seamHistory.mass_le (nu := 0) (U := 0) (F := 0) (u := fun _ => 0)
    (N := fun _ => 0) (D := fun _ => 0)
    (J := fun i => mass periods 0 (seamHistory.jump i))
    (by norm_num) ((zeroPiece periods).pathIn 3) (fun _ _ _ => by simp)
    (fun t _ => zero_mild periods 0 t)
    (by intro i _; rw [nonlinear, heatIntegral_zero]; simp [mass])
    (by intro i _; rw [defect, heatIntegral_zero]; simp [mass])
    (by intro i _; rw [zero_heat])
  simpa only [zero_heat, seamHistory_debts.2.1, zero_add, add_zero,
    seamHistory_debts.2.2] using bound

/-- The outgoing piece contributes a seam even when it begins at terminal time. -/
def terminalHistory : History periods 1 1 where
  node i := i
  monotone := by intro i j h; change (i : ℝ) ≤ (j : ℝ); exact_mod_cast h
  initial := by norm_num
  terminal := by norm_num
  piece i := stationary (if i = 0 then 0 else 1)

theorem terminalHistory_final_seam :
    terminalHistory.jump 0 = testShear ∧
      mass periods 0 (0 - (terminalHistory.piece 1).value 1) = 2 ∧
      (∑ i ∈ Finset.range 1, mass periods 0 (terminalHistory.jump i)) = 2 := by
  have jump : terminalHistory.jump 0 = testShear := by
    simp [History.jump, seam, terminalHistory, stationary]
  refine ⟨jump, ?_, ?_⟩
  · simpa [terminalHistory, stationary, mass_neg] using mass_scaled_shear 1
  · simpa only [Finset.sum_range_one, jump, Complex.ofReal_one, one_smul, abs_one, mul_one] using
      mass_scaled_shear 1

theorem terminalHistory_mass_le :
    mass periods 0 (0 - (terminalHistory.piece 1).value 1) ≤ mass periods 0 (terminalHistory.jump 0) := by
  have nonlinear : ∀ i, HeatReference.nonlinear periods (fun _ => 0) (terminalHistory.piece i).value = 0 :=
    fun _ => stationary_nonlinear_zero _
  have defect : ∀ i, (terminalHistory.piece i).defect 0 0 = 0 :=
    fun _ => stationary_zero_viscosity_defect _
  have bound := terminalHistory.mass_le (nu := 0) (U := 0) (F := 0) (u := fun _ => 0)
    (N := fun _ => 0) (D := fun _ => 0) (J := fun i => mass periods 0 (terminalHistory.jump i))
    (by norm_num) ((zeroPiece periods).pathIn 1) (fun _ _ _ => by simp)
    (fun t _ => zero_mild periods 0 t)
    (by intro i _; rw [nonlinear, heatIntegral_zero]; simp [mass])
    (by intro i _; rw [defect, heatIntegral_zero]; simp [mass])
    (by intro i _; rw [zero_heat])
  have incoming : (0 : Coeff) - (terminalHistory.piece 0).value 0 = 0 := by
    simp [terminalHistory, stationary]
  rw [zero_heat, incoming, mass_zero, zero_add] at bound
  simpa only [Finset.sum_range_one, zero_add, add_zero] using bound

/-- The empty history still has its explicit piece-zero trace. -/
def emptyHistory : History periods 0 0 where
  node := fun _ => 0
  monotone := monotone_const
  initial := rfl
  terminal := rfl
  piece := fun _ => stationary 1

theorem emptyHistory_mass_le :
    mass periods 0 (0 - (emptyHistory.piece 0).value 0) ≤
      mass periods 0 (0 - (emptyHistory.piece 0).value 0) ∧
      mass periods 0 (0 - (emptyHistory.piece 0).value 0) = 2 := by
  constructor
  · simpa only [zero_heat, Finset.range_zero, Finset.sum_empty, add_zero] using
      emptyHistory.mass_le (nu := 0) (U := 0) (F := 0) (u := fun _ => 0)
        (N := fun _ => 0) (D := fun _ => 0) (J := fun _ => 0)
        (by norm_num) ((zeroPiece periods).pathIn 0) (fun _ _ _ => by simp)
        (fun t _ => zero_mild periods 0 t)
        (by intro i hi; omega) (by intro i hi; omega) (by intro i hi; omega)
  · simpa only [emptyHistory, stationary, Complex.ofReal_one, one_smul, zero_sub,
      mass_neg, abs_one, mul_one] using mass_scaled_shear 1

/-- A linear high-frequency reference with its actual derivative. -/
def rampPiece : FinitePiece periods where
  carrier := {mode, -mode}
  value := fun t l => t • testShear l
  rate := fun _ => testShear
  finite := by intro t l hl; simp [shear_finite l hl]
  finite_rate := fun _ => shear_finite
  derivative := by
    intro t l
    simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (testShear l)
  continuous_rate := fun _ => continuous_const
  solenoidal := by
    intro t l
    change dot periods l (t • testShear l) = 0
    rw [← Reference.Residual.ofReal_smul, Reference.Residual.dot_complex_smul]
    exact mul_eq_zero_of_right _ (shear_solenoidal periods l)

theorem rampPiece_B_zero (t : ℝ) : B periods (rampPiece.value t) (rampPiece.value t) = 0 := by
  have same : rampPiece.value t = (t : ℂ) • testShear := by
    funext l
    exact (Reference.Residual.ofReal_smul _ _).symm
  rw [same]
  exact stationary_B_zero t t

theorem rampPiece_actual_defect : rampPiece.defect 0 0 = fun _ => testShear := by
  funext t l
  change testShear l + Reference.Residual.diagonal 0 periods (rampPiece.value t - 0) l +
    B periods (rampPiece.value t) (rampPiece.value t) l = testShear l
  simp [rampPiece_B_zero, Reference.Residual.diagonal]

theorem rampPiece_nonlinear_zero :
    HeatReference.nonlinear periods (fun _ => 0) rampPiece.value = 0 := by
  funext t
  have h := Error.B_error (ρ := 0) le_rfl
    (show Solenoidal periods (0 : Coeff) from fun _ => by simp)
    (rampPiece.solenoidal t) (by simp [InX]) (inX (rampPiece.finite t) 0 periods)
  have zeroB : B periods (0 : Coeff) 0 = 0 := by
    funext l
    exact B_zero_left periods 0 l
  simpa only [zeroB, sub_zero, rampPiece_B_zero, HeatReference.nonlinear, Pi.zero_apply] using h.symm

def rampHistory : History periods 3 3 where
  node i := i
  monotone := by intro i j h; change (i : ℝ) ≤ (j : ℝ); exact_mod_cast h
  initial := by norm_num
  terminal := by norm_num
  piece := fun _ => rampPiece

theorem rampPiece_defect_integral (a b T : ℝ) :
    heatIntegral 0 periods T a b (rampPiece.defect 0 0) =
      ((b - a : ℝ) : ℂ) • testShear := by
  funext l
  simp only [rampPiece_actual_defect, heatIntegral, zero_heat, intervalIntegral.integral_const,
    Pi.smul_apply, Reference.Residual.ofReal_smul]

/-- Initial and seam debts vanish; the complete high actual defect creates all error. -/
theorem dropping_high_defect_unsound :
    mass periods 0 (0 - (rampHistory.piece 0).value 0) = 0 ∧
      (∑ i ∈ Finset.range 3, mass periods 0 (rampHistory.jump i)) = 0 ∧
      mass periods 0 (0 - (rampHistory.piece 3).value 3) = 6 ∧
      mass periods 0 (heatIntegral 0 periods 3 0 3 (rampPiece.defect 0 0)) = 6 := by
  refine ⟨by simp [rampHistory, rampPiece, mass], ?_, ?_, ?_⟩
  · simp [History.jump, seam, rampHistory, mass]
  · have same : (0 : Coeff) - (rampHistory.piece 3).value 3 = -((3 : ℂ) • testShear) := by
      ext l j
      simp [rampHistory, rampPiece, PiLp.smul_apply, smul_eq_mul]
    rw [same, mass_neg, mass_complex_shear]
    norm_num
  · rw [rampPiece_defect_integral, mass_scaled_shear]
    norm_num

theorem rampHistory_mass_le :
    mass periods 0 (0 - (rampHistory.piece 3).value 3) ≤
      ∑ i ∈ Finset.range 3,
        mass periods 0 (heatIntegral 0 periods 3 (rampHistory.node i)
          (rampHistory.node (i + 1)) (rampPiece.defect 0 0)) := by
  have bound := rampHistory.mass_le (nu := 0) (U := 0) (F := 0) (u := fun _ => 0)
    (N := fun _ => 0)
    (D := fun i => mass periods 0 (heatIntegral 0 periods 3 (rampHistory.node i)
      (rampHistory.node (i + 1)) (rampPiece.defect 0 0))) (J := fun _ => 0)
    (by norm_num) ((zeroPiece periods).pathIn 3) (fun _ _ _ => by simp)
    (fun t _ => zero_mild periods 0 t)
    (by intro i _; dsimp only [rampHistory]; rw [rampPiece_nonlinear_zero, heatIntegral_zero]; simp [mass])
    (by
      intro i _
      refine ⟨?_, le_rfl⟩
      dsimp only [rampHistory]
      rw [rampPiece_defect_integral]
      exact mass_summable (inX (shear_finite.smul _) 0 periods))
    (by intro i _; simp [History.jump, seam, rampHistory, S, mass])
  have incoming : (0 : Coeff) - (rampHistory.piece 0).value 0 = 0 := by
    ext l j
    simp [rampHistory, rampPiece]
  rw [zero_heat, incoming, mass_zero, zero_add] at bound
  simpa only [zero_add, add_zero] using bound

theorem heat_shear_scalar (nu lag : ℝ) :
    S nu lag periods testShear = (Real.exp (-(nu * lag)) : ℂ) • testShear := by
  funext l
  by_cases member : l = mode ∨ l = -mode
  · rcases member with rfl | rfl <;>
      norm_num [S, heat, kappa_periods, mode, EuclideanSpace.norm_eq,
        Fin.sum_univ_three, Matrix.cons_val_two]
  · have zero : testShear l = 0 := by
      simp [testShear, HeatSignedCollarRegressions.shear, member]
    simp [S, zero]

theorem mass_heat_shear (nu lag : ℝ) :
    mass periods 0 (S nu lag periods testShear) = 2 * Real.exp (-(nu * lag)) := by
  rw [heat_shear_scalar, mass_scaled_shear, abs_of_pos (Real.exp_pos _)]

theorem positive_cutoff_damping :
    mass periods (1 / 2) (S 1 2 periods testShear) ≤
      Real.exp (-(1 / 2)) * mass periods (1 / 2) testShear := by
  have bound := mass_heat_le (L := periods) (F := 1 / 2) (nu := 1) (lag := 2) (z := testShear)
    (by norm_num) (by norm_num) (by norm_num) (inX shear_finite 0 periods)
  convert bound using 1
  norm_num

def heatHistory : History periods 3 3 where
  node i := i
  monotone := by intro i j h; change (i : ℝ) ≤ (j : ℝ); exact_mod_cast h
  initial := by norm_num
  terminal := by norm_num
  piece i := if i = 0 then zeroPiece periods else heatPiece periods 1 1

/-- The reference born at time one is still transported for two units at time three. -/
theorem heatHistory_original_clock :
    heatHistory.jump 0 = testShear ∧
      mass periods 0 (0 - (heatHistory.piece 3).value 3) = 2 * Real.exp (-2) ∧
      mass periods 0 (0 - (heatHistory.piece 3).value 3) < 2 * Real.exp (-1) := by
  have jump : heatHistory.jump 0 = testShear := by
    simp [History.jump, seam, heatHistory, zeroPiece, heatPiece, heat]
  have terminal : mass periods 0 (0 - (heatHistory.piece 3).value 3) = 2 * Real.exp (-2) := by
    norm_num only [heatHistory, Nat.reduceEqDiff, if_false, zero_sub, mass_neg,
      heatPiece_value, show (3 : ℝ) - 1 = 2 by norm_num, mass_heat_shear, one_mul]
  refine ⟨jump, terminal, ?_⟩
  rw [terminal]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)

theorem heatHistory_mass_le :
    mass periods 0 (0 - (heatHistory.piece 3).value 3) ≤
      ∑ i ∈ Finset.range 3,
        mass periods 0 (S 1 (3 - heatHistory.node (i + 1)) periods (heatHistory.jump i)) := by
  have nonlinear : ∀ i, HeatReference.nonlinear periods (fun _ => 0) (heatHistory.piece i).value = 0 := by
    intro i
    by_cases initial : i = 0
    · funext t l
      simp [heatHistory, initial, HeatReference.nonlinear, zeroPiece, B_zero_left]
    · simpa only [heatHistory, if_neg initial] using heatPiece_nonlinear_zero periods 1 1
  have defect : ∀ i, (heatHistory.piece i).defect 1 0 = 0 := by
    intro i
    by_cases initial : i = 0
    · funext t l
      simp [heatHistory, initial, FinitePiece.defect, Reference.Residual.actual,
        Reference.Residual.diagonal, zeroPiece, B_zero_left]
    · simpa only [heatHistory, if_neg initial] using heatPiece_defect_zero periods 1 1
  have bound := heatHistory.mass_le (nu := 1) (U := 0) (F := 0) (u := fun _ => 0)
    (N := fun _ => 0) (D := fun _ => 0)
    (J := fun i => mass periods 0 (S 1 (3 - heatHistory.node (i + 1)) periods (heatHistory.jump i)))
    (by norm_num) ((zeroPiece periods).pathIn 3) (fun _ _ _ => by simp)
    (fun t _ => zero_mild periods 1 t)
    (by intro i _; rw [nonlinear, heatIntegral_zero]; simp [mass])
    (by intro i _; rw [defect, heatIntegral_zero]; simp [mass]) (by intro i _; exact le_rfl)
  have incoming : (0 : Coeff) - (heatHistory.piece 0).value 0 = 0 := by
    simp [heatHistory, zeroPiece]
  have transported : S 1 3 periods ((0 : Coeff) - (heatHistory.piece 0).value 0) = 0 := by
    rw [incoming]
    funext l
    simp [S]
  rw [transported, mass_zero, zero_add] at bound
  simpa only [zero_add] using bound

/-- Suppliers may assign an unusable value at the single zero-lag endpoint. -/
def endpointKernel : ℝ → ℝ := Function.update (smoothingKernel 1) 0 (-1)

theorem endpointKernel_valid : TailKernel 1 1 endpointKernel where
  nonneg := by
    intro lag time
    simpa only [endpointKernel, Function.update_of_ne (ne_of_gt time)] using
      (smoothingKernel_valid (F := 1) (by norm_num : (0 : ℝ) < 1)).nonneg lag time
  bound := by
    intro lag time q high
    simpa only [endpointKernel, Function.update_of_ne (ne_of_gt time)] using
      (smoothingKernel_valid (F := 1) (by norm_num : (0 : ℝ) < 1)).bound lag time q high

theorem endpointMajorant_integrable : IntervalIntegrable (fun t =>
    endpointKernel (1 - t) * (interactingMass 1 * interactingMass 1 + interactingMass 1 ^ 2 / 2))
      volume 0 1 := by
  have power : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have reflected : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    simpa using (power.comp_sub_left 1).symm
  have base := (reflected.const_mul ((2 * Real.exp 1) ^ (-(1 / 2 : ℝ)))).mul_const
    (interactingMass 1 * interactingMass 1 + interactingMass 1 ^ 2 / 2)
  apply base.congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne 1), ae_restrict_mem measurableSet_uIoc] with t unequal inside
  have upper : t ≤ 1 := (show t ∈ Ioc 0 1 by
    simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using inside).2
  have lag : 0 ≤ 1 - t := sub_nonneg.mpr upper
  have nonzero : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm unequal)
  simp only [endpointKernel, Function.update_of_ne nonzero, smoothingKernel, mul_one,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1) lag, neg_div]

theorem endpoint_actual_source_nonzero :
    HeatReference.nonlinear periods (fun _ => 0)
      (HeatMixedColumnRegressions.interactingPiece 1).value 1 output 2 = 2 * Complex.I := by
  simp only [interacting_source, one_mul, Complex.ofReal_one, one_smul, nonlinear_output.2]

/-- A nonzero actual reference source is controlled although zero lag has no bound. -/
theorem endpoint_nonlinear_integral_control :
    endpointKernel 0 < (1 : ℝ) * Real.exp (-(1 * 1 ^ 2 * 0)) ∧
      Summable (fun l => highWeight periods 1 l *
        ‖heatIntegral 1 periods 1 0 1
          (HeatReference.nonlinear periods (fun _ => 0) (HeatMixedColumnRegressions.interactingPiece 1).value) l‖) ∧
      mass periods 1 (heatIntegral 1 periods 1 0 1
        (HeatReference.nonlinear periods (fun _ => 0) (HeatMixedColumnRegressions.interactingPiece 1).value)) ≤
        ∫ t in (0 : ℝ)..1, endpointKernel (1 - t) *
          (interactingMass 1 * interactingMass 1 + interactingMass 1 ^ 2 / 2) := by
  refine ⟨by norm_num [endpointKernel], ?_⟩
  exact nonlinear_integral_mass_le (V := fun _ => interactingMass 1) (r := fun _ => interactingMass 1)
    (HeatMixedColumnRegressions.interactingPiece 1)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
    ((zeroPiece periods).pathIn 1) (fun _ _ _ => by simp) endpointKernel_valid
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => by
      simp only [HeatMixedColumnRegressions.interactingPiece, zero_sub, normRho, Pi.neg_apply, norm_neg, interactingMass]
      exact le_rfl) endpointMajorant_integrable

end
end Navier.Stokes3Analytic.Observation.HeatHighBandRegressions

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.strict_quadratic_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.strict_quadratic_allowance

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.complete_high_source_generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.complete_high_source_generation

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.seamHistory_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.seamHistory_mass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.terminalHistory_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.terminalHistory_mass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.emptyHistory_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.emptyHistory_mass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.dropping_high_defect_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.dropping_high_defect_unsound

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.rampHistory_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.rampHistory_mass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.positive_cutoff_damping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.positive_cutoff_damping

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.heatHistory_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.heatHistory_mass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.endpoint_nonlinear_integral_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBandRegressions.endpoint_nonlinear_integral_control
