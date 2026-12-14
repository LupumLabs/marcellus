import Navier.Stokes3Analytic.Observation.HeatMixedColumnTime
import Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions

/-! Static complex-column controls and an actual integrated collar fixture. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions

open Set MeasureTheory Bilinear Mild Local Trace Pressure
open HeatIntegral HeatTerminal HeatRow HeatSignedCollar HeatMixedColumn HeatMixedColumnTime
open Reference.FinitePath HeatSignedCollarRegressions

open HeatSignedCollarPhysicalRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

abbrev testShear : Coeff := HeatSignedCollarRegressions.shear

private theorem empty_int_eq_zero : (![] : Fin 0 → ℤ) = 0 := Subsingleton.elim _ _
private theorem fin0_ne2 : (0 : Fin 3) ≠ 2 := by decide
private theorem fin1_ne2 : (1 : Fin 3) ≠ 2 := by decide

def diagonal : Mode := ex - ey
def rowCarrier : Finset Mode := {output, diagonal, -output, -diagonal}

/-- Imaginary odd Fourier row. Both complex phases survive the bilinear contraction. -/
def phaseRow : Coeff := fun l =>
  if l = output ∨ l = diagonal then
    (-Complex.I) • EuclideanSpace.single (2 : Fin 3) 1
  else if l = -output ∨ l = -diagonal then
    Complex.I • EuclideanSpace.single (2 : Fin 3) 1
  else 0

theorem phaseRow_finite : OnCarrier rowCarrier phaseRow := by
  intro l outside
  have off : ¬ (l = output ∨ l = diagonal) ∧
      ¬ (l = -output ∨ l = -diagonal) := by
    simpa only [rowCarrier, Finset.mem_insert, Finset.mem_singleton, not_or, and_assoc] using outside
  simp [phaseRow, off.1, off.2]

theorem phaseRow_real : IsReal phaseRow := by
  intro l i
  have flip (m : Mode) : -l = m ↔ l = -m := neg_eq_iff_eq_neg
  by_cases hp : l = output ∨ l = diagonal
  · rcases hp with rfl | rfl <;> fin_cases i <;>
      simp [phaseRow, output, diagonal, ex, ey, Matrix.empty_eq]
  by_cases hn : l = -output ∨ l = -diagonal
  · rcases hn with rfl | rfl <;> fin_cases i <;>
      simp [phaseRow, output, diagonal, ex, ey, Matrix.empty_eq]
  simp [phaseRow, flip, neg_neg, hp, hn]

theorem phaseRow_solenoidal : Solenoidal periods phaseRow := by
  intro l
  unfold phaseRow
  split_ifs with positive negative
  · rcases positive with rfl | rfl <;>
      simp [kappa_periods, output, diagonal, ex, ey, Matrix.cons_val_two]
  · rcases negative with rfl | rfl <;>
      simp [kappa_periods, output, diagonal, ex, ey, Matrix.cons_val_two]
  · simp

/-- A complete 3D reference and a real conjugate error give a nonzero signed pairing. -/
theorem actual_signed_pairing :
    pairing phaseRow (S 0 0 periods
      (B periods velocity3 velocity3 +
        B periods velocity3 velocity3)) = 8 := by
  rw [pairing, tsum_eq_sum (s := rowCarrier) (fun l hl => by
    simp [phaseRow_finite l hl])]
  simp only [S, heat, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul,
    Pi.add_apply, B, Reference.Residual.convolve_eq_sum velocity3_finite]
  norm_num [rowCarrier, phaseRow, contract, carrier3, velocity3, term, dot,
    leray, PiLp.inner_apply, kappaC, kappa_periods, output, diagonal,
    ex, ey, ez, Reference.Residual.complexVector,
    Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Matrix.cons_val_two, Matrix.empty_eq]
  ring_nf
  norm_num [Complex.I_sq]

/-- A genuinely complex result detects an erroneous conjugate transpose. -/
theorem complex_signed_pairing :
    pairing ((1 + Complex.I) • phaseRow) (S 0 0 periods
      (B periods velocity3 velocity3 +
        B periods velocity3 velocity3)) = 8 + 8 * Complex.I := by
  have scale (h z : Coeff) (c : ℂ) : pairing (c • h) z = c * pairing h z := by
    simp only [pairing, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, tsum_mul_left]
  rw [scale, actual_signed_pairing]
  ring

theorem column_at_ex :
    column periods phaseRow velocity3 0 0 carrier3 ex =
      (2 : ℂ) • EuclideanSpace.single (2 : Fin 3) 1 := by
  ext i
  fin_cases i <;>
    norm_num [column, shift, dampedRow, phaseRow, contract, heat, carrier3,
      velocity3, dot, leray, PiLp.inner_apply, kappaC, kappa_periods,
      output, diagonal, ex, ey, ez,
      Reference.Residual.complexVector, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq,
      Matrix.cons_val_two, empty_int_eq_zero, fin0_ne2, fin1_ne2, Fin.ext_iff]

theorem projected_shifts_at_ex :
    leray periods ex
      (shift periods phaseRow velocity3 0 0 ex ey) =
      Reference.Residual.complexVector ![0, 1, 1] ∧
    leray periods ex
      (shift periods phaseRow velocity3 0 0 ex (-ey)) =
      Reference.Residual.complexVector ![0, -1, 1] := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [shift, dampedRow, phaseRow, contract, heat, velocity3, dot, leray,
      PiLp.inner_apply, kappaC, kappa_periods, output, diagonal,
      ex, ey, ez, Reference.Residual.complexVector,
      Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Matrix.cons_val_two,
      empty_int_eq_zero, fin0_ne2, fin1_ne2, Fin.ext_iff]

/-- The complete sum has strict cancellation after each shift has already been projected. -/
theorem strict_shift_cancellation :
    ‖column periods phaseRow velocity3 0 0 carrier3 ex‖ <
      ‖leray periods ex
        (shift periods phaseRow velocity3 0 0 ex ey)‖ +
      ‖leray periods ex
        (shift periods phaseRow velocity3 0 0 ex (-ey))‖ := by
  rw [column_at_ex, projected_shifts_at_ex.1, projected_shifts_at_ex.2]
  have a : ‖Reference.Residual.complexVector ![0, (1 : ℝ), 1]‖ ^ 2 = 2 := by
    norm_num [EuclideanSpace.norm_sq_eq, Reference.Residual.complexVector,
      Fin.sum_univ_three, Matrix.cons_val_two]
  have b : ‖Reference.Residual.complexVector ![0, (-1 : ℝ), 1]‖ ^ 2 = 2 := by
    norm_num [EuclideanSpace.norm_sq_eq, Reference.Residual.complexVector,
      Fin.sum_univ_three, Matrix.cons_val_two]
  have na := norm_nonneg (Reference.Residual.complexVector ![0, (1 : ℝ), 1])
  have nb := norm_nonneg (Reference.Residual.complexVector ![0, (-1 : ℝ), 1])
  have lowera : 1 < ‖Reference.Residual.complexVector ![0, (1 : ℝ), 1]‖ := by nlinarith
  have lowerb : 1 < ‖Reference.Residual.complexVector ![0, (-1 : ℝ), 1]‖ := by nlinarith
  have norm_two : ‖(2 : ℂ) • EuclideanSpace.single (2 : Fin 3) (1 : ℂ)‖ = 2 := by
    norm_num [norm_smul]
  rw [norm_two]
  linarith

theorem strict_complete_shift_triangle :
    ‖column periods phaseRow velocity3 0 0 carrier3 ex‖ <
      ∑ m ∈ carrier3, ‖leray periods ex (shift periods phaseRow velocity3 0 0 ex m)‖ := by
  have subset : ({ey, -ey} : Finset Mode) ⊆ carrier3 := by decide
  have triangle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun m => ‖leray periods ex (shift periods phaseRow velocity3 0 0 ex m)‖)
    subset (fun _ _ _ => norm_nonneg _)
  have distinct : ey ≠ -ey := by decide
  simp only [Finset.sum_pair distinct] at triangle
  exact strict_shift_cancellation.trans_le triangle

/-- The input mean is removed; a reference shift with zero output also vanishes. -/
theorem honest_zero_modes (L : Lengths) (h v : Coeff) (nu lag : ℝ) (J : Finset Mode) (m : Mode) :
    column L h v nu lag J 0 = 0 ∧ shift L h v nu lag (-m) m = 0 := by
  constructor
  · simp [column, leray]
  · simp [shift, dampedRow, leray, contract, dot, kappaC, kappa_zero]

/-- An explicitly proved nonzero stationary solution with its original constant force. -/
def stationary (k : ℝ) : FinitePiece periods where
  carrier := {mode, -mode}
  value := fun _ => (k : ℂ) • testShear
  rate := fun _ => 0
  finite := fun _ => shear_finite.smul (k : ℂ)
  finite_rate := fun _ => onCarrier_zero _
  derivative := fun t _ => hasDerivAt_const t _
  continuous_rate := fun _ => continuous_const
  solenoidal := by
    intro t l
    change dot periods l (((k : ℂ) • testShear) l) = 0
    rw [dot_eq_inner, Pi.smul_apply, inner_smul_right, ← dot_eq_inner]
    simp only [show dot periods l (testShear l) = 0 from shear_solenoidal periods l, mul_zero]

theorem stationary_B_zero (x y : ℝ) :
    B periods ((x : ℂ) • testShear) ((y : ℂ) • testShear) = 0 := by
  funext l
  have term_zero (m : Mode) :
      term periods ((x : ℂ) • testShear) ((y : ℂ) • testShear) l m = 0 := by
    by_cases hm : m = mode ∨ m = -mode
    · rcases hm with rfl | rfl <;>
        simp [term, dot, testShear, HeatSignedCollarRegressions.shear, kappa_apply, mode]
    · simp [term, testShear, HeatSignedCollarRegressions.shear, hm]
  simp only [B, convolve, term_zero, tsum_zero]
  simp [leray]

theorem stationary_defect_zero (nu : ℝ) : (stationary 1).defect nu testShear = 0 := by
  funext t l
  change (0 : HeatMixedColumn.Vector) +
    Reference.Residual.diagonal nu periods ((1 : ℂ) • testShear - testShear) l +
      B periods ((1 : ℂ) • testShear) ((1 : ℂ) • testShear) l = 0
  have zeroB : B periods testShear testShear = 0 := by simpa using stationary_B_zero 1 1
  simp [zeroB, Reference.Residual.diagonal]

theorem stationary_mild (nu t : ℝ) (time : 0 ≤ t) :
    testShear = mild nu periods testShear (Reference.Residual.forcing nu periods testShear) (fun _ => testShear) t := by
  have evolution := (stationary 1).reference_duhamel nu testShear 0 t
  funext l
  have coeff := evolution l 0 ⟨le_rfl, time⟩ t ⟨time, le_rfl⟩ time
  have zeroB : B periods testShear testShear = 0 := by simpa using stationary_B_zero 1 1
  simp only [stationary_defect_zero, Pi.zero_apply, add_zero] at coeff
  simpa [stationary, stationary_defect_zero, zeroB, mild, free, S, Local.forcing,
    Mild.duhamel] using coeff

theorem shear_norm : normRho 0 periods testShear = 2 := by
  rw [normRho_eq_sum shear_finite]
  norm_num [weight_zero, testShear, HeatSignedCollarRegressions.shear, mode, norm_smul]

/-- A finite row supplies a complete-output multiplier, for every nonnegative lag. -/
theorem shear_multiplier (nu lag : ℝ) (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (p : ℕ) :
    MultiplierBound ⊤ periods testShear 0 nu lag p 1 := by
  intro l _ _
  by_cases hl : l = mode ∨ l = -mode
  · rcases hl with rfl | rfl
    all_goals
      norm_num [testShear, HeatSignedCollarRegressions.shear, leray, PiLp.inner_apply,
        kappaC, kappa_periods, mode,
        weight_zero, EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two,
        heat_neg]
      exact heat_le_one viscosity time periods _
  · have zero : testShear l = 0 := by
      ext i
      simp [testShear, HeatSignedCollarRegressions.shear, hl]
    simp [zero, leray, weight_zero]

theorem positiveCoeff_le {L : Lengths} {h v : Coeff} {nu lag K : ℝ} {J : Finset Mode}
    (finite : OnCarrier J v) (bound : DerivativeBound L h nu lag K) (j : Mode) :
    HeatMixedProjected.projectedCoeff ⊤ L h 0 nu lag (fun m => ‖v m‖) J j ≤
      K * normRho 0 L v := by
  classical
  rw [HeatMixedProjected.projectedCoeff, normRho_eq_sum finite]
  simp only [weight_zero, one_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  have term := mul_le_mul_of_nonneg_left (bound (j + m)) (norm_nonneg (v m))
  simpa [HeatMixedProjected.projectedTerm, weight_zero, rowWeight, dampedRow, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (heat_pos _ _ _ _).le,
    mul_assoc, mul_comm, mul_left_comm] using term

theorem completeColumn_le {L : Lengths} {h v : Coeff} {nu lag K : ℝ} {J : Finset Mode}
    (finite : OnCarrier J v) (bound : DerivativeBound L h nu lag K) (j : Mode) :
    ‖column L h v nu lag J j‖ ≤ 2 * K * normRho 0 L v := by
  calc
    _ ≤ ‖∑ m ∈ J, shift L h v nu lag j m‖ := norm_leray_le _ _ _
    _ ≤ ∑ m ∈ J, ‖shift L h v nu lag j m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ J, 2 * K * ‖v m‖ := Finset.sum_le_sum fun m _ => norm_shift_le bound j m
    _ = _ := by rw [normRho_eq_sum finite]; simp only [weight_zero, one_mul, Finset.mul_sum]

theorem finite_row_multiplier {L : Lengths} {h : Coeff} {J : Finset Mode}
    (finite : OnCarrier J h) {nu lag : ℝ} (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (p : ℕ) :
    MultiplierBound ⊤ L h 0 nu lag p (∑ l ∈ J, ‖h l‖ * ‖kappa L l‖ ^ p) := by
  intro l _ _
  rw [weight_zero, mul_one]
  by_cases hl : l ∈ J
  · calc
      _ ≤ (‖h l‖ * ‖kappa L l‖ ^ p) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (norm_leray_le L l _) (pow_nonneg (norm_nonneg _) p))
        (heat_le_one viscosity time L l) (heat_pos _ _ _ _).le (by positivity)
      _ ≤ _ := by simpa only [mul_one] using
        Finset.single_le_sum (fun m _ => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) p)) hl
  · simp only [finite l hl, leray, inner_zero_right, zero_div, zero_smul, sub_zero,
      ite_self, norm_zero, zero_mul]
    exact Finset.sum_nonneg fun m _ => by positivity

/-- The concrete exact-column identity is exercised with a complete legality supplier. -/
theorem actual_complete_column_pairing :
    pairing (column periods phaseRow velocity3 0 0 carrier3) velocity3 = 8 := by
  have check := finite_row_multiplier (L := periods) phaseRow_finite (nu := 0) (lag := 0)
    (by norm_num) (by norm_num) 1
  have nonneg : 0 ≤ ∑ l ∈ rowCarrier, ‖phaseRow l‖ * ‖kappa periods l‖ ^ 1 :=
    Finset.sum_nonneg fun l _ => by positivity
  rw [← mixed_pairing_eq velocity3_solenoidal velocity3_solenoidal velocity3_mean
    velocity3_finite (inX velocity3_finite 0 periods) (derivativeBound_of_multiplier nonneg check)]
  exact actual_signed_pairing

def errorRadius (k : ℝ) : ℝ := normRho 0 periods (testShear - (k : ℂ) • testShear)
def referenceMass (k : ℝ) : ℝ := normRho 0 periods ((k : ℂ) • testShear)

def stationaryLegality (k b c : ℝ) (finish : c ≤ 2) :
    RowCell ⊤ testShear 1 2 b c (fun _ => testShear) (stationary k) where
  radius := fun _ => errorRadius k
  mixedPrice := fun _ => referenceMass k
  derivativePrice := fun _ => 1
  amplitude := fun _ m => ‖((k : ℂ) • testShear) m‖
  radius_bound := Filter.Eventually.of_forall fun _ => le_rfl
  mean := Filter.Eventually.of_forall fun _ => by
    change testShear 0 - (k : ℂ) • testShear 0 = 0
    simp only [show testShear 0 = 0 from shear_meanZero, smul_zero, sub_zero]
  supported := Filter.Eventually.of_forall fun _ l outside => False.elim (outside (by trivial))
  amplitudes := Filter.Eventually.of_forall fun _ _ _ => le_rfl
  mixed_nonneg := Filter.Eventually.of_forall fun _ => normRho_nonneg _ _ _
  derivative_nonneg := Filter.Eventually.of_forall fun _ => by norm_num
  mixed := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht j _ _
    have db := derivativeBound_of_multiplier (by norm_num : (0 : ℝ) ≤ 1)
      (shear_multiplier 1 (2 - t) (by norm_num) (sub_nonneg.mpr (ht.2.trans finish)) 1)
    simpa only [one_mul, stationary, referenceMass] using positiveCoeff_le ((stationary k).finite t) db j
  derivative := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    exact shear_multiplier 1 (2 - t) (by norm_num) (sub_nonneg.mpr (ht.2.trans finish)) 1
  integrable := intervalIntegrable_const

def stationaryCell (k b c : ℝ) (finish : c ≤ 2) :
    ColumnCell ⊤ testShear 1 2 b c (fun _ => testShear) (stationary k) where
  legality := stationaryLegality k b c finish
  columnPrice := fun _ => 2 * referenceMass k
  supported := Filter.Eventually.of_forall fun _ l outside => False.elim (outside (by trivial))
  column_nonneg := Filter.Eventually.of_forall fun _ => by positivity [normRho_nonneg 0 periods ((k : ℂ) • testShear)]
  column_bound := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht j _ _
    have db := derivativeBound_of_multiplier (by norm_num : (0 : ℝ) ≤ 1)
      (shear_multiplier 1 (2 - t) (by norm_num) (sub_nonneg.mpr (ht.2.trans finish)) 1)
    simpa only [mul_one, referenceMass, stationary] using completeColumn_le ((stationary k).finite t) db j
  integrable := by
    change IntervalIntegrable (fun _ : ℝ => 2 * referenceMass k * errorRadius k + 1 * errorRadius k ^ 2) volume b c
    exact intervalIntegrable_const

theorem referenceMass_values : referenceMass 0 = 0 ∧ referenceMass 2 = 4 := by
  constructor
  · simp [referenceMass, normRho]
  · have plain : (∑' l, ‖testShear l‖) = 2 := by
      simpa only [normRho, weight_zero, one_mul] using shear_norm
    simp only [referenceMass, normRho, weight_zero, one_mul, Pi.smul_apply, norm_smul,
      tsum_mul_left, plain]
    norm_num

theorem errorRadius_values : errorRadius 0 = 2 ∧ errorRadius 2 = 2 := by
  constructor
  · simpa only [errorRadius, Complex.ofReal_zero, zero_smul, sub_zero] using shear_norm
  · have difference : testShear - (2 : ℂ) • testShear = -testShear := by module
    rw [errorRadius, Complex.ofReal_ofNat, difference]
    simpa only [normRho, Pi.neg_apply, norm_neg] using shear_norm

theorem stationary_nonlinear_zero (k : ℝ) :
    HeatReference.nonlinear periods (fun _ => testShear) (stationary k).value = 0 := by
  have difference : testShear - (k : ℂ) • testShear = ((1 - k : ℝ) : ℂ) • testShear := by
    push_cast
    module
  funext t
  simp only [HeatReference.nonlinear, stationary, difference, stationary_B_zero, zero_add,
    neg_zero, Pi.zero_apply]

/-- Strict times, a nonzero original solution, inherited error, nonzero seam and row.
Both legality and signed suppliers are constructed over every input and output mode. -/
theorem integrated_collar_bound :
    ‖pairing testShear (testShear - (stationary 2).value 2 -
      correction 1 testShear 0 1 2 (stationary 0) (stationary 2))‖ ≤ 26 := by
  have path : PathIn 0 periods 2 (fun _ => testShear) := by
    simpa only [stationary, Complex.ofReal_one, one_smul] using (stationary 1).pathIn 2
  have incoming : normRho 0 periods (testShear - (stationary 0).value 0) ≤ 2 := by
    simpa only [stationary, Complex.ofReal_zero, zero_smul, sub_zero] using shear_norm.le
  have mean : MeanZero (testShear - (stationary 0).value 0) := by
    simpa only [stationary, Complex.ofReal_zero, zero_smul, sub_zero] using shear_meanZero
  obtain ⟨_, bound⟩ := remainder_pairing_le (stationary 0) (stationary 2)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    path (fun _ _ => shear_solenoidal periods) (fun t ht => stationary_mild 1 t ht.1)
    incoming mean (by norm_num : (0 : ℝ) ≤ 1)
    (shear_multiplier 1 (2 - 0) (by norm_num) (by norm_num) 0)
    (stationaryCell 0 0 1 (by norm_num)) (stationaryCell 2 1 2 le_rfl)
  convert bound using 1
  norm_num [ColumnCell.majorant, stationaryCell, stationaryLegality,
    referenceMass_values.1, referenceMass_values.2, errorRadius_values.1, errorRadius_values.2,
    zero_mul, one_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]

theorem integrated_remainder_eq :
    testShear - (stationary 2).value 2 -
      correction 1 testShear 0 1 2 (stationary 0) (stationary 2) =
        S 1 2 periods testShear := by
  have path : PathIn 0 periods 2 (fun _ => testShear) := by
    simpa only [stationary, Complex.ofReal_one, one_smul] using (stationary 1).pathIn 2
  have identity := two_piece_error_eq (U := testShear) (nu := 1) (stationary 0) (stationary 2)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    path (fun _ _ => shear_solenoidal periods) (fun t ht => stationary_mild 1 t ht.1)
  rw [stationary_nonlinear_zero 0, stationary_nonlinear_zero 2] at identity
  have iz (b c : ℝ) : heatIntegral 1 periods 2 b c 0 = 0 := by
    funext l
    simp [heatIntegral, S]
  rw [iz, iz, add_zero, add_zero] at identity
  simpa [stationary] using identity

theorem pairing_shear_heat (nu lag : ℝ) :
    pairing testShear (S nu lag periods testShear) =
      2 * (heat nu lag periods mode : ℂ) := by
  rw [pairing, tsum_eq_sum (s := {mode, -mode}) (fun l hl => by
    simp [show testShear l = 0 from shear_finite l hl])]
  norm_num [testShear, HeatSignedCollarRegressions.shear, S, heat, mode,
    kappa_periods, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.empty_eq, Fin.ext_iff]
  ring

/-- This is an actual nonzero integrated observation, not only a nonzero row definition. -/
theorem integrated_nonzero_witness :
    (testShear - (stationary 0).value 0 ≠ 0) ∧
      seam (stationary 0) (stationary 2) 1 ≠ 0 ∧
      0 < (pairing testShear (testShear - (stationary 2).value 2 -
        correction 1 testShear 0 1 2 (stationary 0) (stationary 2))).re := by
  refine ⟨by simpa only [stationary, Complex.ofReal_zero, zero_smul, sub_zero] using shear_nonzero, ?_, ?_⟩
  · change (2 : ℂ) • testShear - (0 : ℂ) • testShear ≠ 0
    simp only [zero_smul, sub_zero]
    exact smul_ne_zero (by norm_num) shear_nonzero
  · rw [integrated_remainder_eq, pairing_shear_heat]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_ofNat]
    exact mul_pos (by norm_num) (heat_pos 1 2 periods mode)

theorem integrated_centre_nonzero :
    (stationary 2).value 2 + correction 1 testShear 0 1 2 (stationary 0) (stationary 2) ≠ 0 := by
  have centre : (stationary 2).value 2 +
      correction 1 testShear 0 1 2 (stationary 0) (stationary 2) =
      testShear - S 1 2 periods testShear := by
    ext l i
    have coord := congrArg (fun z : Coeff => z l i) integrated_remainder_eq
    simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply] at coord ⊢
    linear_combination -coord
  rw [centre]
  intro zero
  have coord := congrArg (fun z : Coeff => (z mode 1).re) zero
  have decay : heat 1 2 periods mode < 1 := by
    norm_num [heat, EuclideanSpace.norm_sq_eq, kappa_periods, mode,
      Fin.sum_univ_three, Matrix.cons_val_two]
  have coord' : 1 - heat 1 2 periods mode = 0 := by
    simpa [testShear, HeatSignedCollarRegressions.shear, S, mode] using coord
  linarith

def highMode : Mode := ![10, 0, 0]
def returnInput : Mode := ![-10, 1, 0]

def highReference : Coeff := fun l =>
  if l = highMode ∨ l = -highMode then Reference.Residual.complexVector ![0, 1, 1] else 0

def returnError : Coeff := fun l =>
  if l = returnInput ∨ l = -returnInput then Reference.Residual.complexVector ![1, 10, 0] else 0

theorem highReference_finite : OnCarrier {highMode, -highMode} highReference := by
  intro l outside
  have off : ¬ (l = highMode ∨ l = -highMode) := by simpa using outside
  simp [highReference, off]

theorem highReference_solenoidal : Solenoidal periods highReference := by
  intro l
  unfold highReference
  split_ifs with h
  · rcases h with rfl | rfl <;>
      simp [kappa_periods, highMode, Reference.Residual.complexVector,
        Fin.sum_univ_three, Matrix.cons_val_two]
  · simp

theorem returnError_solenoidal : Solenoidal periods returnError := by
  intro l
  unfold returnError
  split_ifs with h
  · rcases h with rfl | rfl <;>
      simp [kappa_periods, returnInput, Reference.Residual.complexVector,
        Fin.sum_univ_three, Matrix.cons_val_two]
  · simp

/-- High input and reference modes return to a small shifted output outside the reference. -/
theorem high_high_return :
    returnInput + highMode = ey ∧ ey ∉ ({highMode, -highMode} : Finset Mode) ∧
      ‖kappa periods ey‖ < ‖kappa periods highMode‖ ∧
      (B periods highReference returnError + B periods returnError highReference) ey 2 =
        10 * Complex.I := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · norm_num [EuclideanSpace.norm_eq, kappa_periods, ey, highMode,
      Fin.sum_univ_three, Matrix.cons_val_two]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · rw [HeatMixedProjected.mixed_eq_projected_sum highReference_finite]
    norm_num [highReference, returnError, highMode, returnInput, ey, term, dot,
      leray, PiLp.inner_apply, kappaC, kappa_periods, Reference.Residual.complexVector,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.empty_eq]
    ring

theorem pair_real (m : Mode) (w : Fin 3 → ℝ) :
    IsReal (fun l => if l = m ∨ l = -m then Reference.Residual.complexVector w else 0) := by
  intro l i
  have flip : (-l = m ∨ -l = -m) ↔ (l = m ∨ l = -m) := by
    simp only [neg_eq_iff_eq_neg, neg_neg, or_comm]
  simp only [flip]
  split_ifs <;> simp [Reference.Residual.complexVector]

theorem high_pairs_real : IsReal highReference ∧ IsReal returnError :=
  ⟨pair_real highMode _, pair_real returnInput _⟩

def staticMixed : Coeff := B periods velocity3 velocity3 + B periods velocity3 velocity3
def absolutePrice : ℝ := ∑ l ∈ rowCarrier, ‖contract (phaseRow l) (staticMixed l)‖

/-- The endpoint value is deliberately unusable; the interior envelope is singular but integrable. -/
def singularMajorant : ℝ → ℝ :=
  Function.update (fun t : ℝ => absolutePrice + (1 - t) ^ (-(1 / 2 : ℝ))) 1 0

theorem singularMajorant_integrable : IntervalIntegrable singularMajorant volume 0 1 := by
  have power : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have reflected : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    simpa using (power.comp_sub_left 1).symm
  have base : IntervalIntegrable (fun t : ℝ => absolutePrice + (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegrable_const (c := absolutePrice)).add reflected
  have equal : (fun t : ℝ => absolutePrice + (1 - t) ^ (-(1 / 2 : ℝ))) =ᵐ[volume] singularMajorant := by
    filter_upwards [volume.ae_ne 1] with t ht
    simp [singularMajorant, ht]
  exact base.congr_ae (ae_restrict_of_ae equal)

theorem zero_heat (L : Lengths) (lag : ℝ) (z : Coeff) : S 0 lag L z = z := by
  funext l
  simp [S, heat]

theorem staticMixed_pairing : pairing phaseRow staticMixed = 8 := by
  simpa only [zero_heat, staticMixed] using actual_signed_pairing

/-- Standalone time operator test with nonzero signed source. This does not assert
that the constant interacting reference is a Navier-Stokes solution. -/
theorem terminal_singular_panel :
    singularMajorant 1 < ‖pairing phaseRow (S 0 (1 - 1) periods staticMixed)‖ ∧
      Summable (fun l => contract (phaseRow l) (heatIntegral 0 periods 1 0 1 (fun _ => staticMixed) l)) ∧
      pairing phaseRow (heatIntegral 0 periods 1 0 1 (fun _ => staticMixed)) = 8 ∧
      ‖pairing phaseRow (heatIntegral 0 periods 1 0 1 (fun _ => staticMixed))‖ ≤
        ∫ t in (0 : ℝ)..1, singularMajorant t := by
  have int : HeatTerminal.IntegrableOn 0 periods 1 (fun _ => staticMixed) 0 1 := by
    intro l
    simp only [zero_heat]
    exact intervalIntegrable_const
  have finite : Summable (fun l => ‖contract (phaseRow l) (staticMixed l)‖) :=
    (hasSum_sum_of_ne_finset_zero (s := rowCarrier) fun l hl => by
      simp [phaseRow_finite l hl, contract]).summable
  have total : (∑' l, ‖contract (phaseRow l) (staticMixed l)‖) = absolutePrice :=
    tsum_eq_sum fun l hl => by simp [phaseRow_finite l hl, contract]
  have absolute : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Summable (fun l => ‖contract (phaseRow l) (S 0 (1 - t) periods staticMixed l)‖) ∧
      (∑' l, ‖contract (phaseRow l) (S 0 (1 - t) periods staticMixed l)‖) ≤ singularMajorant t := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne 1), ae_restrict_mem measurableSet_Icc] with t ht inside
    simp only [S, heat, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
    refine ⟨finite, ?_⟩
    rw [total]
    simp only [singularMajorant, Function.update_of_ne ht]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr inside.2) _)
  obtain ⟨summable, identity⟩ := pairing_heatIntegral_eq (by norm_num : (0 : ℝ) ≤ 1)
    int singularMajorant_integrable absolute
  have evaluation : pairing phaseRow (heatIntegral 0 periods 1 0 1 (fun _ => staticMixed)) = 8 := by
    rw [identity]
    simp only [zero_heat, staticMixed_pairing]
    norm_num
  refine ⟨by norm_num [singularMajorant, zero_heat, staticMixed_pairing], summable, evaluation, ?_⟩
  rw [identity]
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1) _ singularMajorant_integrable
  have point : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖pairing phaseRow (S 0 (1 - t) periods staticMixed)‖ ≤ singularMajorant t := by
    filter_upwards [absolute] with t ht
    exact (norm_tsum_le_tsum_norm ht.1).trans ht.2
  exact (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self point)

/-- These references interact in all three spatial directions. The actual path
below is the original zero mild solution, not a finite nonlinear trajectory. -/
def interactingPiece (k : ℝ) : FinitePiece periods where
  carrier := carrier3
  value := fun _ => (k : ℂ) • velocity3
  rate := fun _ => 0
  finite := fun _ => velocity3_finite.smul (k : ℂ)
  finite_rate := fun _ => onCarrier_zero _
  derivative := fun t _ => hasDerivAt_const t _
  continuous_rate := fun _ => continuous_const
  solenoidal := by
    intro t l
    change dot periods l (((k : ℂ) • velocity3) l) = 0
    rw [Pi.smul_apply, Reference.Residual.dot_complex_smul]
    exact mul_eq_zero_of_right _ (velocity3_solenoidal l)

theorem B_velocity_scaled (x y : ℝ) :
    B periods ((x : ℂ) • velocity3) ((y : ℂ) • velocity3) =
      ((x * y : ℝ) : ℂ) • B periods velocity3 velocity3 := by
  have terms (l m : Mode) :
      term periods ((x : ℂ) • velocity3) ((y : ℂ) • velocity3) l m =
        ((x * y : ℝ) : ℂ) • term periods velocity3 velocity3 l m := by
    simp only [term, Pi.smul_apply, Reference.Residual.dot_complex_smul, smul_smul,
      Complex.ofReal_mul]
    congr 1
    ring
  funext l
  simp only [B, convolve, terms, tsum_const_smul'', leray_smul, Pi.smul_apply]

theorem interacting_source (k t : ℝ) :
    HeatReference.nonlinear periods (fun _ => 0) (interactingPiece k).value t =
      ((k * k : ℝ) : ℂ) • B periods velocity3 velocity3 := by
  have zeroFinite : InX 0 periods (0 : Coeff) := by simp [InX]
  have h := Error.B_error (ρ := 0) le_rfl
    (show Solenoidal periods (0 : Coeff) from fun _ => by simp)
    ((interactingPiece k).solenoidal t) zeroFinite (inX ((interactingPiece k).finite t) 0 periods)
  have zeroB : B periods (0 : Coeff) 0 = 0 := by funext l; exact B_zero_left periods 0 l
  change HeatReference.nonlinear periods (fun _ => 0) (interactingPiece k).value t = _
  rw [show HeatReference.nonlinear periods (fun _ => 0) (interactingPiece k).value t =
    B periods ((k : ℂ) • velocity3) ((k : ℂ) • velocity3) by
      simpa only [zeroB, sub_zero, interactingPiece, HeatReference.nonlinear] using h.symm]
  exact B_velocity_scaled k k

def interactingMass (k : ℝ) : ℝ := normRho 0 periods ((k : ℂ) • velocity3)
def phaseDerivative : ℝ := ∑ l ∈ rowCarrier, ‖phaseRow l‖ * ‖kappa periods l‖ ^ 1
def phaseIncoming : ℝ := ∑ l ∈ rowCarrier, ‖phaseRow l‖ * ‖kappa periods l‖ ^ 0

theorem phaseDerivative_nonneg : 0 ≤ phaseDerivative :=
  Finset.sum_nonneg fun _ _ => by positivity

def interactingLegality (k b c : ℝ) (finish : c ≤ 2) :
    RowCell ⊤ phaseRow 0 2 b c (fun _ => 0) (interactingPiece k) where
  radius := fun _ => interactingMass k
  mixedPrice := fun _ => phaseDerivative * interactingMass k
  derivativePrice := fun _ => phaseDerivative
  amplitude := fun _ m => ‖((k : ℂ) • velocity3) m‖
  radius_bound := Filter.Eventually.of_forall fun _ => by
    simp only [interactingPiece, zero_sub, normRho, Pi.neg_apply, norm_neg, interactingMass]
    exact le_rfl
  mean := Filter.Eventually.of_forall fun _ => by
    change (0 : HeatMixedColumn.Vector) - (k : ℂ) • velocity3 0 = 0
    simp only [show velocity3 0 = 0 from velocity3_mean, smul_zero, sub_zero]
  supported := Filter.Eventually.of_forall fun _ l outside => False.elim (outside (by trivial))
  amplitudes := Filter.Eventually.of_forall fun _ _ _ => le_rfl
  mixed_nonneg := Filter.Eventually.of_forall fun _ =>
    mul_nonneg phaseDerivative_nonneg (normRho_nonneg _ _ _)
  derivative_nonneg := Filter.Eventually.of_forall fun _ => phaseDerivative_nonneg
  mixed := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht j _ _
    exact positiveCoeff_le ((interactingPiece k).finite t)
      (derivativeBound_of_multiplier phaseDerivative_nonneg
        (finite_row_multiplier phaseRow_finite (by norm_num : (0 : ℝ) ≤ 0)
          (sub_nonneg.mpr (ht.2.trans finish)) 1)) j
  derivative := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    exact finite_row_multiplier phaseRow_finite (by norm_num : (0 : ℝ) ≤ 0)
      (sub_nonneg.mpr (ht.2.trans finish)) 1
  integrable := intervalIntegrable_const

def interactingCell (k b c : ℝ) (finish : c ≤ 2) :
    ColumnCell ⊤ phaseRow 0 2 b c (fun _ => 0) (interactingPiece k) where
  legality := interactingLegality k b c finish
  columnPrice := fun _ => 2 * phaseDerivative * interactingMass k
  supported := Filter.Eventually.of_forall fun _ l outside => False.elim (outside (by trivial))
  column_nonneg := Filter.Eventually.of_forall fun _ => by
    positivity [phaseDerivative_nonneg, normRho_nonneg 0 periods ((k : ℂ) • velocity3)]
  column_bound := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht j _ _
    exact completeColumn_le ((interactingPiece k).finite t)
      (derivativeBound_of_multiplier phaseDerivative_nonneg
        (finite_row_multiplier phaseRow_finite (by norm_num : (0 : ℝ) ≤ 0)
          (sub_nonneg.mpr (ht.2.trans finish)) 1)) j
  integrable := by
    change IntervalIntegrable (fun _ : ℝ =>
      2 * phaseDerivative * interactingMass k * interactingMass k +
        phaseDerivative * interactingMass k ^ 2) volume b c
    exact intervalIntegrable_const

theorem zeroPath : PathIn 0 periods 2 (fun _ => (0 : Coeff)) :=
  (zeroPiece periods).pathIn 2

def interactingSharp (k b c : ℝ) (start : 0 ≤ b) (finish : c ≤ 2) :
    SharpCell phaseRow 0 2 b c (fun _ => 0) (interactingPiece k) :=
  (interactingCell k b c finish).toSharp start finish zeroPath (fun _ _ _ => by simp)
    (by
      change IntervalIntegrable (fun _ : ℝ =>
        2 * phaseDerivative * interactingMass k * interactingMass k +
          phaseDerivative * interactingMass k ^ 2 / 2) volume b c
      exact intervalIntegrable_const)

theorem interacting_quadratic_pairing : pairing phaseRow (B periods velocity3 velocity3) = 4 := by
  have finite : Summable (fun l => contract (phaseRow l) (B periods velocity3 velocity3 l)) :=
    (hasSum_sum_of_ne_finset_zero (s := rowCarrier) fun l hl => by
      simp [phaseRow_finite l hl, contract]).summable
  have value := actual_signed_pairing
  rw [zero_heat, pairing_add finite finite] at value
  linear_combination value / 2

theorem interacting_reference_pairing : pairing phaseRow velocity3 = 0 := by
  rw [pairing, tsum_eq_sum (s := carrier3) fun l hl => by simp [velocity3_finite l hl]]
  norm_num [carrier3, phaseRow, velocity3, output, diagonal, ex, ey, ez, contract,
    Matrix.empty_eq]

/-- Both mixed orders and the quadratic term are nonzero on this actual path. -/
theorem interacting_orders_nonzero :
    pairing phaseRow (B periods (0 - velocity3) (0 - velocity3)) = 4 ∧
      pairing phaseRow (B periods velocity3 (0 - velocity3) +
        B periods (0 - velocity3) velocity3) = -8 := by
  have negField : (0 : Coeff) - velocity3 = ((-1 : ℝ) : ℂ) • velocity3 := by simp
  rw [negField]
  constructor
  · simpa only [B_velocity_scaled, neg_mul_neg, one_mul, Complex.ofReal_one, one_smul] using
      interacting_quadratic_pairing
  · have left : B periods velocity3 (((-1 : ℝ) : ℂ) • velocity3) =
        (-1 : ℂ) • B periods velocity3 velocity3 := by
      simpa only [one_mul, Complex.ofReal_one, one_smul, Complex.ofReal_neg] using B_velocity_scaled 1 (-1)
    have right : B periods (((-1 : ℝ) : ℂ) • velocity3) velocity3 =
        (-1 : ℂ) • B periods velocity3 velocity3 := by
      simpa only [mul_one, Complex.ofReal_one, one_smul, Complex.ofReal_neg] using B_velocity_scaled (-1) 1
    rw [left, right]
    simpa only [neg_smul, one_smul, ← neg_add, pairing_neg, zero_heat] using
      congrArg Neg.neg actual_signed_pairing

/-- Nonzero signed observation after integrating the actual nonlinear source
on two strict physical slabs with incoming error and a nonzero seam. -/
theorem interacting_integrated_identity :
    pairing phaseRow (0 - (interactingPiece (-1)).value 2 -
      correction 0 0 0 1 2 (interactingPiece 1) (interactingPiece (-1))) = 8 := by
  have identity := two_piece_error_eq (U := 0) (nu := 0) (interactingPiece 1) (interactingPiece (-1))
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    zeroPath (fun _ _ _ => by simp) (fun t _ => zero_mild periods 0 t)
  have source (k : ℝ) (a b : ℝ) :
      heatIntegral 0 periods 2 a b (HeatReference.nonlinear periods (fun _ => 0) (interactingPiece k).value) =
        ((b - a : ℝ) : ℂ) • (((k * k : ℝ) : ℂ) • B periods velocity3 velocity3) := by
    funext l
    simp only [heatIntegral, interacting_source, zero_heat, intervalIntegral.integral_const,
      Pi.smul_apply, Reference.Residual.ofReal_smul]
  rw [source, source] at identity
  have incoming : (0 : Coeff) - (interactingPiece 1).value 0 = -velocity3 := by simp [interactingPiece]
  rw [incoming] at identity
  norm_num only [Complex.ofReal_one, one_smul, neg_mul_neg, one_mul, sub_self, neg_neg] at identity
  have finite : Summable (fun l => contract (phaseRow l) (B periods velocity3 velocity3 l)) :=
    (hasSum_sum_of_ne_finset_zero (s := rowCarrier) fun l hl => by
      simp [phaseRow_finite l hl, contract]).summable
  have incomingFinite : Summable (fun l => contract (phaseRow l) ((-velocity3 : Coeff) l)) :=
    (hasSum_sum_of_ne_finset_zero (s := rowCarrier) fun l hl => by
      simp [phaseRow_finite l hl, contract]).summable
  have sumFinite : Summable (fun l => contract (phaseRow l)
      ((-velocity3 + B periods velocity3 velocity3) l)) := by
    simpa only [Pi.add_apply, contract_add_right] using incomingFinite.add finite
  rw [identity, zero_heat, pairing_add sumFinite finite,
    pairing_add (x := (-velocity3 : Coeff)) (y := B periods velocity3 velocity3) incomingFinite finite, pairing_neg, interacting_reference_pairing,
    interacting_quadratic_pairing]
  norm_num

/-- The complete legality supplier and sharp quadratic price are instantiated
on the same original zero path and the same two interacting references. -/
theorem interacting_integrated_bound :
    ‖pairing phaseRow (0 - (interactingPiece (-1)).value 2 -
      correction 0 0 0 1 2 (interactingPiece 1) (interactingPiece (-1)))‖ ≤
      phaseIncoming * interactingMass 1 +
        (∫ t in (0 : ℝ)..1, (interactingSharp 1 0 1 (by norm_num) (by norm_num)).majorant t) +
        ∫ t in (1 : ℝ)..2, (interactingSharp (-1) 1 2 (by norm_num) le_rfl).majorant t := by
  apply (sharp_remainder_pairing_le (U := 0) (nu := 0) (K := phaseIncoming) (r := interactingMass 1) (interactingPiece 1) (interactingPiece (-1))
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    zeroPath (fun _ _ _ => by simp) (fun t _ => zero_mild periods 0 t)
    (by simp [interactingPiece, interactingMass, normRho])
    (by
      change (0 : HeatMixedColumn.Vector) - ((1 : ℝ) : ℂ) • velocity3 0 = 0
      rw [show velocity3 0 = 0 from velocity3_mean]
      simp)
    (Finset.sum_nonneg fun _ _ => by positivity)
    (finite_row_multiplier phaseRow_finite (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2 - 0) 0)
    (interactingSharp 1 0 1 (by norm_num) (by norm_num))
    (interactingSharp (-1) 1 2 (by norm_num) le_rfl)).2

theorem interacting_incoming_and_seam_nonzero :
    (0 : Coeff) - (interactingPiece 1).value 0 ≠ 0 ∧
      seam (interactingPiece 1) (interactingPiece (-1)) 1 ≠ 0 := by
  have nonzero : velocity3 ≠ 0 := by
    intro zero
    have value := congrArg (fun z : Coeff => z ex 1) zero
    norm_num [velocity3, ex, ey, ez, Reference.Residual.complexVector] at value
  constructor
  · simpa only [interactingPiece, Complex.ofReal_one, one_smul, zero_sub, neg_ne_zero] using nonzero
  · have identity : seam (interactingPiece 1) (interactingPiece (-1)) 1 =
        (-2 : ℂ) • velocity3 := by
      simp only [seam, interactingPiece, Complex.ofReal_neg, Complex.ofReal_one]
      module
    rw [identity]
    exact smul_ne_zero (by norm_num) nonzero

/-- This source belongs to the actual zero mild path and the interacting reference. -/
theorem interacting_source_pairing (t : ℝ) :
    pairing phaseRow (HeatReference.nonlinear periods (fun _ => 0) (interactingPiece 1).value t) = 4 ∧
      pairing phaseRow (HeatReference.nonlinear periods (fun _ => 0) (interactingPiece (-1)).value t) = 4 := by
  constructor <;>
    simpa only [interacting_source, neg_mul_neg, one_mul, Complex.ofReal_one, one_smul] using
      interacting_quadratic_pairing


end
end Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.actual_signed_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.actual_signed_pairing

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.complex_signed_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.complex_signed_pairing

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.actual_complete_column_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.actual_complete_column_pairing

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.strict_complete_shift_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.strict_complete_shift_triangle

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.stationary_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.stationary_mild

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.integrated_collar_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.integrated_collar_bound

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.integrated_nonzero_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.integrated_nonzero_witness

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.integrated_centre_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.integrated_centre_nonzero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.high_high_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.high_high_return

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.terminal_singular_panel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.terminal_singular_panel

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_orders_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_orders_nonzero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_integrated_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_integrated_identity

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_integrated_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_integrated_bound

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_incoming_and_seam_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_incoming_and_seam_nonzero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_source_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnRegressions.interacting_source_pairing
