import Navier.Stokes3Analytic.Observation.HeatMixedViscousCeiling
import Navier.Stokes3Analytic.Observation.HeatMixedColumnExteriorRegressions

/-! Literal physical rows and independent finite source and frozen references. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions

open Set MeasureTheory Bilinear Pressure Trace
open HeatMixedViscousCeiling HeatMixedColumn HeatMixedColumnExterior HeatHighBand
open Reference.FinitePath HeatSignedCollar

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

abbrev ex := HeatSignedCollarPhysicalRegressions.ex
abbrev ey := HeatSignedCollarPhysicalRegressions.ey
abbrev ez := HeatSignedCollarPhysicalRegressions.ez
abbrev carrier := HeatSignedCollarPhysicalRegressions.carrier3
abbrev source := HeatSignedCollarPhysicalRegressions.velocity3

def detector : Patch := patch true (1 / 7) ![1 / 11, 1 / 13]

theorem detector_geometry : detector.span = ![4 / 5, 6 / 5] ∧ detector.area = 24 / 25 :=
  physical_spans _ _ _

theorem zero_mode : leray periods 0 (rowVisc (1 / 20) periods detector 0 0) = 0 := by
  simp [leray]

theorem pure_axis_controls (n : ℤ) :
    leray periods ![n, 0, 0] (rowVisc (1 / 20) periods detector 0 ![n, 0, 0]) = 0 ∧
      leray periods ![0, n, 0] (rowVisc (1 / 20) periods detector 0 ![0, n, 0]) = 0 ∧
      leray periods ![0, 0, n] (rowVisc (1 / 20) periods detector 0 ![0, 0, n]) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply norm_eq_zero.mp
  all_goals rw [show detector = patch true (1 / 7) ![1 / 11, 1 / 13] from rfl, physical_normal_norm]
  all_goals norm_num [transverse, kappa_apply, periods, Matrix.cons_val_two]

theorem translation_and_orientation_norm (p q : Bool) (x y : ℝ)
    (s t : Fin 2 → ℝ) (l : Mode) :
    ‖leray periods l (rowVisc (1 / 20) periods (patch p x s) 0 l)‖ =
      ‖leray periods l (rowVisc (1 / 20) periods (patch q y t) 0 l)‖ := by
  rw [physical_normal_norm, physical_normal_norm]

theorem normal_reversal (plane : ℝ) (start : Fin 2 → ℝ) (l : Mode) :
    leray periods l (rowVisc (1 / 20) periods (patch false plane start) 0 l) =
      -leray periods l (rowVisc (1 / 20) periods (patch true plane start) 0 l) := by
  have integral : patchIntegral periods (patch false plane start) l =
      patchIntegral periods (patch true plane start) l := rfl
  simp only [rowVisc, integral, leray_smul]
  have sign_false : (patch false plane start).sign = -1 := rfl
  have sign_true : (patch true plane start).sign = 1 := rfl
  rw [sign_false, sign_true, neg_one_mul, one_mul, neg_smul]
  rfl

theorem negative_mode_control (l : Mode) :
    ‖leray periods (-l) (rowVisc (1 / 20) periods detector 0 (-l))‖ =
      ‖leray periods l (rowVisc (1 / 20) periods detector 0 l)‖ := by
  have even : transverse (-l) = transverse l := by
    simp only [transverse, Pi.neg_apply, Int.cast_neg, mul_neg, neg_div, neg_sq, Real.sinc_neg]
  rw [show detector = patch true (1 / 7) ![1 / 11, 1 / 13] from rfl,
    physical_normal_norm, physical_normal_norm, even, kappa_neg, norm_neg]
  simp

theorem literal_row_nonzero :
    leray periods (sharpMode 0) (rowVisc (1 / 20) periods detector 0 (sharpMode 0)) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [show detector = patch true (1 / 7) ![1 / 11, 1 / 13] from rfl, sharpMode_norm]
  have normal : 0 < |kappa periods (sharpMode 0) 0| := by
    norm_num [kappa_apply, periods, sharpMode, abs_of_pos Real.pi_pos]
  have wave : 0 < ‖kappa periods (sharpMode 0)‖ :=
    norm_pos_iff.mpr fun h => sharpMode_nonzero 0 ((Pressure.kappa_eq_zero_iff periods _).mp h)
  exact mul_pos Dstar_pos (div_pos normal wave)

theorem source_finite : OnCarrier carrier source := HeatSignedCollarPhysicalRegressions.velocity3_finite

theorem source_real : IsReal source := HeatSignedCollarPhysicalRegressions.velocity3_real

theorem source_solenoidal : Solenoidal periods source := by
  intro l
  change dot periods l (source l) = 0
  unfold source HeatSignedCollarPhysicalRegressions.velocity3
  split_ifs with hx hy hz
  · rcases hx with rfl | rfl <;>
      norm_num [dot, kappa_apply, periods, HeatSignedCollarPhysicalRegressions.ex,
        Reference.Residual.complexVector, Fin.sum_univ_three, Matrix.cons_val_two]
  · rcases hy with rfl | rfl <;>
      norm_num [dot, kappa_apply, periods, HeatSignedCollarPhysicalRegressions.ey,
        Reference.Residual.complexVector, Fin.sum_univ_three, Matrix.cons_val_two]
  · rcases hz with rfl | rfl <;>
      norm_num [dot, kappa_apply, periods, HeatSignedCollarPhysicalRegressions.ez,
        Reference.Residual.complexVector, Fin.sum_univ_three, Matrix.cons_val_two]
  · simp [dot]

def frozen : Coeff := (2 : ℂ) • source

theorem frozen_finite : OnCarrier carrier frozen := source_finite.smul _

theorem frozen_solenoidal : Solenoidal periods frozen := by
  intro l
  change dot periods l ((2 : ℂ) • source l) = 0
  rw [Reference.Residual.dot_complex_smul]
  exact mul_eq_zero_of_right _ (source_solenoidal l)

theorem frozen_real : IsReal frozen := by
  intro l i
  change (2 : ℂ) * source (-l) i = (starRingEnd ℂ) ((2 : ℂ) * source l i)
  rw [source_real l i, map_mul, map_ofNat]

theorem frozen_source_distinct : frozen ≠ source ∧ H 0 periods frozen = 2 * H 0 periods source := by
  constructor
  · intro same
    have coord := congrArg (fun z : Coeff => z ex 1) same
    norm_num [frozen, source, ex, HeatSignedCollarPhysicalRegressions.velocity3,
      HeatSignedCollarPhysicalRegressions.ex, HeatSignedCollarPhysicalRegressions.ey,
      HeatSignedCollarPhysicalRegressions.ez, Reference.Residual.complexVector] at coord
  · unfold H
    rw [← tsum_mul_left]
    apply tsum_congr
    intro l
    simp only [frozen, Pi.smul_apply, norm_smul]
    norm_num
    ring

def sourcePiece : FinitePiece periods where
  carrier := carrier
  value := fun _ => source
  rate := fun _ => 0
  finite := fun _ => source_finite
  finite_rate := fun _ => onCarrier_zero _
  derivative := fun t _ => hasDerivAt_const t _
  continuous_rate := fun _ => continuous_const
  solenoidal := fun _ => source_solenoidal

theorem carrier_below_four (m : Mode) (member : m ∈ carrier) : ‖kappa periods m‖ < 4 := by
  have bound : ‖kappa periods m‖ ^ 2 ≤ Real.pi ^ 2 := by
    simp only [carrier, HeatSignedCollarPhysicalRegressions.carrier3,
      Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [EuclideanSpace.norm_sq_eq, kappa_apply, periods,
        HeatSignedCollarPhysicalRegressions.ex, HeatSignedCollarPhysicalRegressions.ey,
        HeatSignedCollarPhysicalRegressions.ez, Fin.sum_univ_three, Matrix.cons_val_two]
    all_goals rw [abs_of_pos Real.pi_pos]
    all_goals nlinarith [sq_nonneg Real.pi]
  nlinarith [Real.pi_lt_four, Real.pi_pos, norm_nonneg (kappa periods m)]

abbrev shiftKernel : Mode → ℝ → ℝ := fun _ => smoothingKernel (1 / 20)

def price (lag : ℝ) : ℝ :=
  exteriorPrice periods detector frozen (1 / 20) 4 Dstar lag (fun m => ‖source m‖) shiftKernel carrier

def genericPrice (lag : ℝ) : ℝ :=
  exteriorPrice periods detector frozen (1 / 20) 4 (2 * Real.sqrt 13 / 25) lag
    (fun m => ‖source m‖) shiftKernel carrier

/-- Static actual 3D coefficient control; no nonlinear trajectory is asserted. -/
theorem actual_exterior {lag : ℝ} (time : 0 < lag) {j : Mode} (outside : 4 < ‖kappa periods j‖) :
    ‖column periods (row (1 / 20) periods detector frozen 0) source (1 / 20) lag carrier j‖ ≤ price lag :=
  HeatMixedViscousCeiling.normal_column_exterior true (1 / 7) ![1 / 11, 1 / 13] time
    frozen_solenoidal (inX frozen_finite 0 periods) (inH frozen_finite 0 periods)
    (fun _ _ => le_rfl) carrier_below_four (fun _ _ => smoothingKernel_valid (by norm_num)) outside

/-- This is the actual BandCell.high premise, including the original terminal seam time. -/
theorem actual_high_ae :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 3), ∀ j ∈ (⊤ : AddSubgroup Mode),
      j ≠ 0 → 4 < ‖kappa periods j‖ →
        ‖column periods (row (1 / 20) periods detector frozen 0)
          (sourcePiece.value t) (1 / 20) (3 - t) carrier j‖ ≤ price (3 - t) :=
  HeatMixedViscousCeiling.normal_exterior_high_ae (Λ := ⊤) (F := 4) (T := 3) (b := 0) (c := 3)
    (amp := fun _ m => ‖source m‖) (k := shiftKernel) true (1 / 7) ![1 / 11, 1 / 13] sourcePiece le_rfl
    frozen_solenoidal (inX frozen_finite 0 periods) (inH frozen_finite 0 periods)
    (Filter.Eventually.of_forall fun _ _ _ => le_rfl) carrier_below_four
    (fun _ _ => smoothingKernel_valid (by norm_num))

theorem price_strict_improvement : price 1 < genericPrice 1 := by
  have positive : 0 < smoothingKernel (1 / 20) 1 := by
    unfold smoothingKernel
    exact Real.rpow_pos_of_pos (by positivity) _
  have gain := mul_lt_mul_of_pos_right strict_improvement positive
  have source_positive : 0 < ‖source ex‖ := by
    apply norm_pos_iff.mpr
    intro zero
    have coord := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) zero
    norm_num [source, ex, HeatSignedCollarPhysicalRegressions.velocity3,
      HeatSignedCollarPhysicalRegressions.ex, Reference.Residual.complexVector] at coord
  unfold price genericPrice exteriorPrice
  apply Finset.sum_lt_sum
  · intro m _
    exact mul_le_mul_of_nonneg_left (add_le_add gain.le le_rfl) (norm_nonneg _)
  · refine ⟨ex, by decide, ?_⟩
    exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le gain le_rfl) source_positive

/-- Zero lag is used only through the integrable supplier, without a pointwise promise. -/
theorem price_intervalIntegrable : IntervalIntegrable (fun t => price (3 - t)) volume 0 3 := by
  have reflected : IntervalIntegrable (fun t => smoothingKernel (1 / 20) (3 - t)) volume 0 3 := by
    simpa only [sub_self, sub_zero] using
      ((HeatHighBandDecaySupplier.smoothing_intervalIntegrable
        (nu := 1 / 20) (t := 3) (by norm_num) (by norm_num)).comp_sub_left 3).symm
  unfold price exteriorPrice
  rw [show (fun t => ∑ m ∈ carrier, ‖source m‖ *
      (Dstar * shiftKernel m (3 - t) + 2 * detector.area * H 0 periods frozen *
        Real.exp (-((1 / 20) * (3 - t) * (4 - ‖kappa periods m‖) ^ 2)))) =
      ∑ m ∈ carrier, fun t => ‖source m‖ *
        (Dstar * shiftKernel m (3 - t) + 2 * detector.area * H 0 periods frozen *
          Real.exp (-((1 / 20) * (3 - t) * (4 - ‖kappa periods m‖) ^ 2))) from by
      funext t
      simp only [Finset.sum_apply]]
  apply IntervalIntegrable.sum
  intro m _
  have pressure : Continuous (fun t : ℝ =>
      Real.exp (-((1 / 20) * (3 - t) * (4 - ‖kappa periods m‖) ^ 2))) := by fun_prop
  exact ((reflected.const_mul Dstar).add
    ((pressure.intervalIntegrable _ _).const_mul (2 * detector.area * H 0 periods frozen))).const_mul ‖source m‖

end
end Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.detector_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.detector_geometry

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.zero_mode

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.pure_axis_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.pure_axis_controls

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.translation_and_orientation_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.translation_and_orientation_norm

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.normal_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.normal_reversal

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.negative_mode_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.negative_mode_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.literal_row_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.literal_row_nonzero

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.source_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.source_solenoidal

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.frozen_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.frozen_real

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.frozen_source_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.frozen_source_distinct

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.carrier_below_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.carrier_below_four

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.actual_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.actual_exterior

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.actual_high_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.actual_high_ae

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.price_strict_improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.price_strict_improvement

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.price_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedViscousCeilingRegressions.price_intervalIntegrable
