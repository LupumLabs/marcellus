import Navier.Stokes3Analytic.Observation.HeatMixedColumnExterior
import Navier.Stokes3Analytic.Observation.HeatHighBandDecaySupplierRegressions

/-! Actual complete-column, cutoff, shifted-output, and separate-reference controls. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions

open Set MeasureTheory Bilinear Mild Local Trace Pressure
open HeatIntegral HeatRow HeatMixedColumn HeatMixedProjected HeatMixedColumnExterior HeatHighBand
open HeatSignedCollar Reference.FinitePath HeatSignedCollarRegressions HeatSignedCollarPhysicalRegressions
open HeatMixedColumnRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

private theorem phase_legality : DerivativeBound periods phaseRow 0 0 phaseDerivative :=
  derivativeBound_of_multiplier phaseDerivative_nonneg
    (finite_row_multiplier (L := periods) phaseRow_finite (by norm_num) (by norm_num) 1)

def algebraPrice : ℝ := phaseDerivative * normRho 0 periods velocity3

theorem complete_column_budget (j : Mode) :
    ‖column periods phaseRow velocity3 0 0 carrier3 j‖ ≤ algebraPrice :=
  (column_le_projectedCoeff (fun _ _ => le_rfl) j).trans
    (positiveCoeff_le velocity3_finite phase_legality j)

theorem no_extra_factor_two : algebraPrice < 2 * algebraPrice := by
  have bound := complete_column_budget ex
  rw [column_at_ex] at bound
  have value : ‖(2 : ℂ) • EuclideanSpace.single (2 : Fin 3) (1 : ℂ)‖ = 2 := by
    norm_num [norm_smul]
  rw [value] at bound
  linarith

/-- Static full-operator control on actual real 3D coefficients, without a trajectory claim. -/
theorem actual_pairing_budget :
    pairing phaseRow (S 0 0 periods (B periods velocity3 velocity3 + B periods velocity3 velocity3)) = 8 ∧
      ‖pairing phaseRow (S 0 0 periods (B periods velocity3 velocity3 + B periods velocity3 velocity3))‖ ≤
        algebraPrice * normRho 0 periods velocity3 := by
  refine ⟨actual_signed_pairing, ?_⟩
  exact mixed_pairing_le_projected (Λ := ⊤) (amp := fun m => ‖velocity3 m‖)
    velocity3_solenoidal velocity3_solenoidal velocity3_mean
    (by intro _ outside; exact False.elim (outside (by trivial)))
    velocity3_finite (inX velocity3_finite 0 periods) phase_legality (fun _ _ => le_rfl)
    (fun j _ _ => positiveCoeff_le velocity3_finite phase_legality j)

theorem zero_input_bound : ‖column periods phaseRow velocity3 1 1 carrier3 0‖ ≤
    projectedCoeff ⊤ periods phaseRow 0 1 1 (fun m => ‖velocity3 m‖) carrier3 0 :=
  column_le_projectedCoeff (fun _ _ => le_rfl) 0

theorem shifted_zero (nu lag : ℝ) :
    shift periods phaseRow velocity3 nu lag (-ex) ex = 0 ∧
      projectedTerm ⊤ periods phaseRow 0 nu lag (fun m => ‖velocity3 m‖) (-ex) ex = 0 := by
  constructor
  · exact (honest_zero_modes periods phaseRow velocity3 nu lag carrier3 ex).2
  · simp [projectedTerm, rowWeight, leray, kappa_zero]

def boundaryInput : Mode := ![2, 0, 0]

theorem cutoff_equality_is_interior : ‖kappa periods boundaryInput‖ = 2 ∧
    highWeight periods 2 boundaryInput = 0 := by
  have frequency : ‖kappa periods boundaryInput‖ = 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    norm_num [EuclideanSpace.norm_sq_eq, kappa_periods, boundaryInput,
      Fin.sum_univ_three, Matrix.cons_val_two]
  exact ⟨frequency, by simp [highWeight, frequency]⟩

theorem complete_interior_exterior_cover :
    ∀ j ∈ (⊤ : AddSubgroup Mode), j ≠ 0 → ‖column periods phaseRow velocity3 0 0 carrier3 j‖ ≤
      max algebraPrice algebraPrice :=
  column_bound_of_interior_exterior (F := 2)
    (fun j _ _ _ => complete_column_budget j) (fun j _ _ _ => complete_column_budget j)

def corridorInput : Mode := ![2, 1, 0]

theorem carrier_frequency (m : Mode) (member : m ∈ carrier3) : ‖kappa periods m‖ = 1 := by
  simp only [carrier3, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [kappa_periods, EuclideanSpace.norm_eq, ex, ey, ez,
      Fin.sum_univ_three, Matrix.cons_val_two]

theorem low_shifted_output :
    2 < ‖kappa periods corridorInput‖ ∧
      ‖kappa periods (corridorInput + -ex)‖ < 2 ∧
      2 - ‖kappa periods (-ex)‖ < ‖kappa periods (corridorInput + -ex)‖ ∧
      corridorInput + -ex = output ∧ output ∉ carrier3 := by
  have input_sq : ‖kappa periods corridorInput‖ ^ 2 = 5 := by
    norm_num [EuclideanSpace.norm_sq_eq, kappa_periods, corridorInput,
      Fin.sum_univ_three, Matrix.cons_val_two]
  have output_sq : ‖kappa periods (corridorInput + -ex)‖ ^ 2 = 2 := by
    norm_num [EuclideanSpace.norm_sq_eq, kappa_periods, corridorInput, ex,
      Fin.sum_univ_three, Matrix.cons_val_two]
  have outside : 2 < ‖kappa periods corridorInput‖ := by
    nlinarith [norm_nonneg (kappa periods corridorInput)]
  refine ⟨outside, ?_, shifted_frequency_lt outside, by decide, by decide⟩
  nlinarith [norm_nonneg (kappa periods (corridorInput + -ex))]

theorem corridor_column : column periods phaseRow velocity3 1 1 carrier3 corridorInput =
    (Real.exp (-2) : ℂ) • Reference.Residual.complexVector ![-(1 / 5), 2 / 5, 1] := by
  ext i
  fin_cases i <;>
    norm_num [column, shift, dampedRow, phaseRow, contract, heat, carrier3, velocity3,
      dot, leray, PiLp.inner_apply, kappaC, kappa_periods, corridorInput,
      output, HeatMixedColumnRegressions.diagonal, ex, ey, ez, Reference.Residual.complexVector,
      Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Matrix.cons_val_two, Matrix.empty_eq]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq, Fin.ext_iff]

theorem corridor_column_nonzero : column periods phaseRow velocity3 1 1 carrier3 corridorInput ≠ 0 := by
  rw [corridor_column]
  apply smul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  intro zero
  have coord := congrArg (fun z : HeatMixedColumn.Vector => z 2) zero
  norm_num [Reference.Residual.complexVector, Matrix.cons_val_two] at coord

theorem corridor_projected_budget :
    ‖column periods phaseRow velocity3 1 1 carrier3 corridorInput‖ ≤
      projectedCoeff ⊤ periods phaseRow 0 1 1 (fun m => ‖velocity3 m‖) carrier3 corridorInput :=
  column_le_projectedCoeff (fun _ _ => le_rfl) corridorInput

def frozen : Coeff := (2 : ℂ) • velocity3

theorem frozen_solenoidal : Solenoidal periods frozen := by
  intro l
  change dot periods l ((2 : ℂ) • velocity3 l) = 0
  rw [Reference.Residual.dot_complex_smul]
  exact mul_eq_zero_of_right _ (velocity3_solenoidal l)

theorem frozen_finite : OnCarrier carrier3 frozen := velocity3_finite.smul (2 : ℂ)

theorem frozen_source_distinct : frozen ≠ velocity3 ∧ H 0 periods frozen = 2 * H 0 periods velocity3 := by
  constructor
  · intro same
    have coord := congrArg (fun z : Coeff => z ex 1) same
    norm_num [frozen, velocity3, ex, Reference.Residual.complexVector] at coord
  · unfold H
    rw [← tsum_mul_left]
    apply tsum_congr
    intro l
    simp only [frozen, Pi.smul_apply, norm_smul]
    norm_num
    ring

theorem pressure_zero_edges :
    (∀ l, leray periods l (rowPress periods patch 0 patch.axis l) = 0) ∧
      ‖kappa periods 0‖ * ‖leray periods 0 (rowPress periods patch frozen patch.axis 0)‖ ≤
        2 * patch.area * H 0 periods frozen := by
  constructor
  · intro l
    simp [rowPress, dot, leray]
  · exact HeatMixedPressureGeometry.projected_rowPress_derivative_le periods patch
      frozen_solenoidal (inX frozen_finite 0 periods) (inH frozen_finite 0 periods) patch.axis 0

theorem frozen_finite_min :
    ‖leray periods corridorInput (rowPress periods patch frozen patch.axis corridorInput)‖ ≤
      2 * patch.area * (∑ m ∈ carrier3,
        ‖frozen m‖ * min 1 (‖kappa periods m‖ / ‖kappa periods corridorInput‖)) :=
  HeatMixedPressureGeometry.projected_rowPress_le_finset periods patch frozen_solenoidal frozen_finite
    patch.axis (by decide : corridorInput ≠ 0)

abbrev shiftKernel : Mode → ℝ → ℝ := fun _ => HeatHighBandDecaySupplierRegressions.priceKernel

private theorem shift_kernels (m : Mode) (member : m ∈ carrier3) :
    TailKernel 1 (2 - ‖kappa periods m‖) (shiftKernel m) := by
  rw [carrier_frequency m member]
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num]
  exact HeatHighBandDecaySupplierRegressions.complete_kernel

def normalDv : ℝ := 4 * 1 * Real.sqrt (patch.span 0 ^ 2 + patch.span 1 ^ 2)

def physicalPrice (lag : ℝ) : ℝ :=
  exteriorPrice periods patch frozen 1 2 normalDv lag (fun m => ‖velocity3 m‖) shiftKernel carrier3

theorem physical_exterior {j : Mode} (outside : 2 < ‖kappa periods j‖) :
    ‖column periods (row 1 periods patch frozen patch.axis) velocity3 1 1 carrier3 j‖ ≤ physicalPrice 1 :=
  normal_column_exterior_generic patch (by norm_num) (by norm_num)
    frozen_solenoidal (inX frozen_finite 0 periods) (inH frozen_finite 0 periods)
    (fun _ _ => le_rfl) (fun m hm => by rw [carrier_frequency m hm]; norm_num)
    shift_kernels outside

/-- This is the actual BandCell.high premise, retaining the original time T minus t. -/
theorem physical_high_ae :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 3), ∀ j ∈ (⊤ : AddSubgroup Mode), j ≠ 0 → 2 < ‖kappa periods j‖ →
      ‖column periods (row 1 periods patch frozen patch.axis)
        ((HeatMixedColumnRegressions.interactingPiece 1).value t) 1 (3 - t) carrier3 j‖ ≤ physicalPrice (3 - t) := by
  exact normal_exterior_high_ae (Λ := ⊤) (nu := 1) (F := 2) (Dv := normalDv) (T := 3) (b := 0) (c := 3)
    (amp := fun _ m => ‖velocity3 m‖) (k := shiftKernel) patch (HeatMixedColumnRegressions.interactingPiece 1)
    (by norm_num) le_rfl frozen_solenoidal (inX frozen_finite 0 periods) (inH frozen_finite 0 periods)
    (fun l => norm_leray_rowVisc_normal_le periods patch l (by norm_num))
    (Filter.Eventually.of_forall fun _ _ _ => by
      simp only [HeatMixedColumnRegressions.interactingPiece, Complex.ofReal_one, one_smul, le_refl])
    (fun m hm => by rw [carrier_frequency m hm]; norm_num) shift_kernels

/-- The singular and crossing supplier is integrable; no pointwise zero-lag cap is inserted. -/
theorem physical_price_integrable : IntervalIntegrable (fun t => physicalPrice (3 - t)) volume 0 3 := by
  have reflected : IntervalIntegrable
      (fun t => HeatHighBandDecaySupplierRegressions.priceKernel (3 - t)) volume 0 3 := by
    simpa only [sub_self, sub_zero] using
      ((HeatHighBandDecaySupplier.kernel_intervalIntegrable
        (nu := 1) (F := 1) (tau := 1) (D := 1 / 2) (t := 3)
        (by norm_num) (by norm_num) (by norm_num)).comp_sub_left 3).symm
  unfold physicalPrice exteriorPrice
  rw [show (fun t => ∑ m ∈ carrier3, ‖velocity3 m‖ *
      (normalDv * shiftKernel m (3 - t) + 2 * patch.area * H 0 periods frozen *
        Real.exp (-(1 * (3 - t) * (2 - ‖kappa periods m‖) ^ 2)))) =
      ∑ m ∈ carrier3, fun t => ‖velocity3 m‖ *
        (normalDv * shiftKernel m (3 - t) + 2 * patch.area * H 0 periods frozen *
          Real.exp (-(1 * (3 - t) * (2 - ‖kappa periods m‖) ^ 2))) from by
      funext t
      simp only [Finset.sum_apply]]
  apply IntervalIntegrable.sum
  intro m _
  have pressure : Continuous (fun t : ℝ => Real.exp (-(1 * (3 - t) * (2 - ‖kappa periods m‖) ^ 2))) := by
    fun_prop
  exact ((reflected.const_mul normalDv).add
    ((pressure.intervalIntegrable _ _).const_mul (2 * patch.area * H 0 periods frozen))).const_mul ‖velocity3 m‖

end
end Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.complete_column_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.complete_column_budget

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.no_extra_factor_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.no_extra_factor_two

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.actual_pairing_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.actual_pairing_budget

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.zero_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.zero_input_bound

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.shifted_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.shifted_zero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.cutoff_equality_is_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.cutoff_equality_is_interior

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.complete_interior_exterior_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.complete_interior_exterior_cover

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.low_shifted_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.low_shifted_output

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.corridor_column_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.corridor_column_nonzero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.frozen_source_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.frozen_source_distinct

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.pressure_zero_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.pressure_zero_edges

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.frozen_finite_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.frozen_finite_min

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.physical_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.physical_exterior

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.physical_high_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.physical_high_ae

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.physical_price_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions.physical_price_integrable
