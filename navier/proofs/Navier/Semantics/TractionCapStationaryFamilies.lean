import Navier.Semantics.TractionCapStationaryFamilyMoments

/-! Four fixed stationary families on the same centered area and common tube.

The closed family selects an exact candidate, restoring force, constant pressure
and actual-area Cartesian load together. Complete slope-ball caps cover every
admitted two-component unknown slope. Candidate cancellation is never promoted
to a symmetry or equation for the unknown solution.
-/

namespace Navier.Semantics.TractionCapStationaryFamilies

open Set MeasureTheory TractionCapBoundary TractionCapStationaryMoments
open TractionCapStationaryFamilyMoments
open TractionCapStationary (maxSlope)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

inductive Family where
  | transverseShear
  | mixedSigned
  | upwardNormal
  | upwardMixed
  deriving DecidableEq

def shearAmplitude : ℝ := 1 / 1000

def candidate : Family → Point → ℝ
  | .transverseShear => fun _ => 0
  | .mixedSigned | .upwardNormal | .upwardMixed => TractionCapStationary.candidate

def candidateSlope : Family → Point → Horizontal
  | .transverseShear => fun _ => 0
  | .mixedSigned | .upwardNormal | .upwardMixed => TractionCapStationary.candidateSlope

def restoring : Family → Point → ℝ
  | .transverseShear => fun _ => 0
  | .mixedSigned | .upwardNormal | .upwardMixed => TractionCapStationary.restoring

def pressure : Family → Point → ℝ
  | .transverseShear | .mixedSigned => fun _ => 0
  | .upwardNormal | .upwardMixed => fun _ => -1

def load : Family → Point → Cartesian
  | .transverseShear => fun x => WithLp.toLp 2 ![0, shearAmplitude * phaseCosine x, 0]
  | .mixedSigned => fun x => WithLp.toLp 2 ![shearAmplitude * phaseCosine x, 0, Real.cos (x 0)]
  | .upwardNormal => fun x => WithLp.toLp 2 ![0, 0, 1 + Real.cos (x 0)]
  | .upwardMixed => fun x => WithLp.toLp 2 ![shearAmplitude * phaseCosine x, 0, 1 + Real.cos (x 0)]

def defectCap : Family → ℝ
  | .transverseShear => 708 / 10 ^ 6
  | .mixedSigned => 829 / 10 ^ 6
  | .upwardNormal => 251 / 10 ^ 6
  | .upwardMixed => 909 / 10 ^ 6

def jacobianUpper : ℝ := 1 + TractionCapStationary.jacobianExcess
def shearEnvelope : ℝ := jacobianUpper ^ 2 * shearAmplitude ^ 2 / 2
def upwardEnvelope : ℝ := TractionCapStationary.rationalCapSquared + maxSlope ^ 2 +
  TractionCapStationary.jacobianExcess ^ 2

def envelope : Family → ℝ
  | .transverseShear => shearEnvelope
  | .mixedSigned => TractionCapStationary.rationalCapSquared + shearEnvelope +
      2 * maxSlope * jacobianUpper * shearAmplitude * mixedMomentUpper
  | .upwardNormal => upwardEnvelope
  | .upwardMixed => upwardEnvelope + shearEnvelope +
      2 * maxSlope * jacobianUpper * shearAmplitude * upwardMomentUpper

theorem shearAmplitude_pos : 0 < shearAmplitude := by norm_num [shearAmplitude]

theorem defectCap_pos (family : Family) : 0 < defectCap family := by
  cases family <;> norm_num [defectCap]

theorem hasDerivAt_candidate_coordinate (family : Family) (x : Point) (i : Fin 2) :
    HasDerivAt (fun u : ℝ => candidate family (Function.update x i u))
      (candidateSlope family x i) (x i) := by
  cases family
  · simpa [candidate, candidateSlope] using! hasDerivAt_const (x i) (0 : ℝ)
  all_goals exact TractionCapStationary.hasDerivAt_candidate_coordinate x i

private theorem cosine_restoring_meaning (x : Point) :
    TractionCapStationary.restoring x =
      TractionCapStationary.density * TractionCapStationary.gravity * TractionCapStationary.candidate x -
        TractionCapStationary.surfaceTension *
          ∑ i : Fin 2, deriv (fun u : ℝ =>
            ((jacobian (TractionCapStationary.candidateSlope (Function.update x i u)))⁻¹ •
              TractionCapStationary.candidateSlope (Function.update x i u)) i) (x i) := by
  rw [TractionCapStationary.restoring, TractionCapStationary.curvature]
  simp_rw [TractionCapStationary.graphFluxVector_normalized_slope]

/-- The restoring field is the actual nonlinear graph-flux divergence of the
selected exact candidate. The flat-shear curvature is exactly zero. -/
theorem restoring_meaning (family : Family) (x : Point) :
    restoring family x = TractionCapStationary.density * TractionCapStationary.gravity * candidate family x -
      TractionCapStationary.surfaceTension *
        ∑ i : Fin 2, deriv (fun u : ℝ =>
          ((jacobian (candidateSlope family (Function.update x i u)))⁻¹ •
            candidateSlope family (Function.update x i u)) i) (x i) := by
  cases family
  · simp [restoring, candidate, candidateSlope]
  all_goals exact cosine_restoring_meaning x

theorem candidate_admitted (family : Family) (x : Point) :
    (-2 * TractionCapStationary.amplitude ≤ candidate family x ∧
      candidate family x ≤ 2 * TractionCapStationary.amplitude) ∧
      ‖candidateSlope family x‖ ≤ maxSlope := by
  cases family
  · have ha := TractionCapStationary.amplitude_pos
    have hM := TractionCapStationary.maxSlope_pos
    simp only [candidate, candidateSlope, norm_zero]
    constructor
    · constructor <;> linarith
    · exact hM.le
  all_goals exact ⟨TractionCapStationary.candidate_height_tube x,
    TractionCapStationary.candidateSlope_admitted x⟩

theorem restoring_continuous (family : Family) : Continuous (restoring family) := by
  cases family
  · exact continuous_const
  all_goals exact TractionCapStationary.restoring_continuous

theorem pressure_constant (family : Family) (x y : Point) : pressure family x = pressure family y := by
  cases family <;> rfl

theorem pressure_continuous (family : Family) : Continuous (pressure family) := by
  cases family <;> exact continuous_const

theorem load_continuous (family : Family) : Continuous (load family) := by
  have hp := phaseCosine_continuous
  cases family <;> unfold load <;> fun_prop

theorem cap_integrable (family : Family) : Integrable
    (fun x => capSquared maxSlope (restoring family x - pressure family x) (load family x)) area := by
  have hr := restoring_continuous family
  have hp := pressure_continuous family
  have hl := load_continuous family
  apply continuous_integrable
  unfold capSquared horizontal
  fun_prop

private theorem first_axis_norm (s : ℝ) : ‖(WithLp.toLp 2 ![s, 0] : Horizontal)‖ = |s| := by
  have square : ‖(WithLp.toLp 2 ![s, 0] : Horizontal)‖ ^ 2 = s ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![s, 0] : Horizontal), abs_nonneg s, sq_abs s]

private theorem second_axis_norm (s : ℝ) : ‖(WithLp.toLp 2 ![0, s] : Horizontal)‖ = |s| := by
  have square : ‖(WithLp.toLp 2 ![0, s] : Horizontal)‖ ^ 2 = s ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, s] : Horizontal), abs_nonneg s, sq_abs s]

private def normalLoad (v : ℝ) : Cartesian := WithLp.toLp 2 ![0, 0, v]
private def longitudinalLoad (s v : ℝ) : Cartesian := WithLp.toLp 2 ![s, 0, v]

private theorem normal_cap (b v : ℝ) : capSquared maxSlope b (normalLoad v) =
    maxSlope ^ 2 * b ^ 2 + (b - radiusJacobian maxSlope * v) ^ 2 := by
  have horizontal_zero : horizontal (normalLoad v) = 0 := by ext i; fin_cases i <;> simp [horizontal, normalLoad]
  rw [capSquared, horizontal_zero]
  simp [normalLoad, mul_pow, sq_abs]

private theorem longitudinal_cap (b s v : ℝ) : capSquared maxSlope b (longitudinalLoad s v) =
    capSquared maxSlope b (normalLoad v) + radiusJacobian maxSlope ^ 2 * s ^ 2 +
      2 * maxSlope * radiusJacobian maxSlope * |b| * |s| := by
  have horizontal_value : horizontal (longitudinalLoad s v) = WithLp.toLp 2 ![s, 0] := by
    ext i
    fin_cases i <;> simp [horizontal, longitudinalLoad]
  rw [capSquared, horizontal_value, first_axis_norm, normal_cap]
  simp [longitudinalLoad, add_sq, mul_pow, sq_abs]
  ring

private theorem integral_shear_addition (b v : Point → ℝ) (hb : Continuous b) (hv : Continuous v) :
    (∫ x, capSquared maxSlope (b x) (longitudinalLoad (shearAmplitude * phaseCosine x) (v x)) ∂area) =
      (∫ x, capSquared maxSlope (b x) (normalLoad (v x)) ∂area) +
        radiusJacobian maxSlope ^ 2 * shearAmplitude ^ 2 / 2 +
        (2 * maxSlope * radiusJacobian maxSlope * shearAmplitude) *
          ∫ x, |b x| * |phaseCosine x| ∂area := by
  have hp := phaseCosine_continuous
  have normal_cont : Continuous (fun x => capSquared maxSlope (b x) (normalLoad (v x))) := by
    simp_rw [normal_cap]
    fun_prop
  have identity : (fun x => capSquared maxSlope (b x)
      (longitudinalLoad (shearAmplitude * phaseCosine x) (v x))) =
      (fun x => capSquared maxSlope (b x) (normalLoad (v x)) +
        (radiusJacobian maxSlope ^ 2 * shearAmplitude ^ 2) * phaseCosine x ^ 2 +
        (2 * maxSlope * radiusJacobian maxSlope * shearAmplitude) * (|b x| * |phaseCosine x|)) := by
    funext x
    rw [longitudinal_cap, abs_mul, abs_of_nonneg shearAmplitude_pos.le]
    ring
  rw [identity, integral_add (continuous_integrable (by fun_prop)) (continuous_integrable (by fun_prop)),
    integral_add (continuous_integrable normal_cont) (continuous_integrable (by fun_prop)),
    integral_const_mul, integral_const_mul, phaseCosine_square_mean]
  ring

theorem upward_normal_cap_integral :
    (∫ x, capSquared maxSlope (restoring .upwardNormal x - pressure .upwardNormal x)
      (load .upwardNormal x) ∂area) =
      (∫ x, capSquared maxSlope (TractionCapStationary.restoring x) (TractionCapStationary.load x) ∂area) +
        maxSlope ^ 2 + (radiusJacobian maxSlope - 1) ^ 2 := by
  have hr := TractionCapStationary.restoring_continuous
  have normal_cont : Continuous (fun x => capSquared maxSlope (TractionCapStationary.restoring x)
      (TractionCapStationary.load x)) := by
    simp_rw [TractionCapStationary.signed_normal_capSquared]
    fun_prop
  have identity : (fun x => capSquared maxSlope (restoring .upwardNormal x - pressure .upwardNormal x)
      (load .upwardNormal x)) =
      (fun x => capSquared maxSlope (TractionCapStationary.restoring x) (TractionCapStationary.load x) +
        (2 * (maxSlope ^ 2 - (radiusJacobian maxSlope - 1))) * TractionCapStationary.restoring x +
        (2 * (radiusJacobian maxSlope - 1) * radiusJacobian maxSlope) * Real.cos (x 0) +
        maxSlope ^ 2 + (radiusJacobian maxSlope - 1) ^ 2) := by
    funext x
    simp only [restoring, pressure, sub_neg_eq_add, load]
    change capSquared maxSlope (TractionCapStationary.restoring x + 1) (normalLoad (1 + Real.cos (x 0))) = _
    rw [normal_cap, TractionCapStationary.signed_normal_capSquared]
    ring
  rw [identity,
    integral_add (continuous_integrable (by fun_prop)) (integrable_const _),
    integral_add (continuous_integrable (by fun_prop)) (integrable_const _),
    integral_add (continuous_integrable (by fun_prop)) (continuous_integrable (by fun_prop)),
    integral_add (continuous_integrable normal_cont) (continuous_integrable (by fun_prop))]
  simp [integral_const_mul, restoring_mean_zero, cosine_mean_zero]

private theorem jacobian_square_upper : radiusJacobian maxSlope ^ 2 ≤ jacobianUpper ^ 2 := by
  have h := TractionCapStationary.radiusJacobian_le_quadratic maxSlope
  exact pow_le_pow_left₀ (radiusJacobian_nonneg _) h 2

private theorem shear_term_upper : radiusJacobian maxSlope ^ 2 * shearAmplitude ^ 2 / 2 ≤ shearEnvelope := by
  have h := mul_le_mul_of_nonneg_right jacobian_square_upper (sq_nonneg shearAmplitude)
  unfold shearEnvelope
  linarith

private theorem cross_term_upper {q C : ℝ} (hq : q ≤ C) (hC : 0 ≤ C) :
    (2 * maxSlope * radiusJacobian maxSlope * shearAmplitude) * q ≤
      2 * maxSlope * jacobianUpper * shearAmplitude * C := by
  have hM := TractionCapStationary.maxSlope_pos
  have hS := shearAmplitude_pos
  have hJ := radiusJacobian_nonneg maxSlope
  have hbound : radiusJacobian maxSlope ≤ jacobianUpper :=
    TractionCapStationary.radiusJacobian_le_quadratic maxSlope
  calc
    _ ≤ (2 * maxSlope * radiusJacobian maxSlope * shearAmplitude) * C :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ _ := by
      have scaled := mul_le_mul_of_nonneg_right hbound
        (by positivity : 0 ≤ 2 * maxSlope * shearAmplitude * C)
      nlinarith only [scaled]

theorem transverse_shear_cap_bound :
    (∫ x, capSquared maxSlope (restoring .transverseShear x - pressure .transverseShear x)
      (load .transverseShear x) ∂area) ≤ shearEnvelope := by
  have identity : (fun x => capSquared maxSlope (restoring .transverseShear x - pressure .transverseShear x)
      (load .transverseShear x)) =
      (fun x => (radiusJacobian maxSlope ^ 2 * shearAmplitude ^ 2) * phaseCosine x ^ 2) := by
    funext x
    have horizontal_value : horizontal (load .transverseShear x) = WithLp.toLp 2 ![0, shearAmplitude * phaseCosine x] := by
      ext i
      fin_cases i <;> simp [horizontal, load]
    rw [capSquared, horizontal_value, second_axis_norm]
    simp [restoring, pressure, load, mul_pow, sq_abs]
    ring
  rw [identity, integral_const_mul, phaseCosine_square_mean]
  simpa only [div_eq_mul_inv, one_div, one_mul] using shear_term_upper

theorem mixed_signed_cap_bound :
    (∫ x, capSquared maxSlope (restoring .mixedSigned x - pressure .mixedSigned x)
      (load .mixedSigned x) ∂area) ≤ envelope .mixedSigned := by
  have addition := integral_shear_addition TractionCapStationary.restoring (fun x => Real.cos (x 0))
    TractionCapStationary.restoring_continuous (by fun_prop)
  have cross : (∫ x, |TractionCapStationary.restoring x| * |phaseCosine x| ∂area) ≤ mixedMomentUpper := by
    have hr := TractionCapStationary.restoring_continuous
    have hp := phaseCosine_continuous
    calc
      _ ≤ ∫ x, |Real.cos (x 0) * phaseCosine x| ∂area := by
        apply integral_mono (continuous_integrable (by fun_prop)) (continuous_integrable (by fun_prop))
        intro x
        change |TractionCapStationary.restoring x| * |phaseCosine x| ≤ |Real.cos (x 0) * phaseCosine x|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (TractionCapStationary.restoring_abs_le x) (abs_nonneg _)
      _ ≤ _ := mixed_absolute_moment_le
  have scaled := cross_term_upper cross (by norm_num [mixedMomentUpper])
  have base := TractionCapStationary.signed_normal_cap_rational
  change (∫ x, capSquared maxSlope (TractionCapStationary.restoring x)
    (normalLoad (Real.cos (x 0))) ∂area) ≤ TractionCapStationary.rationalCapSquared at base
  simp only [restoring, pressure, sub_zero, load]
  change (∫ x, capSquared maxSlope (TractionCapStationary.restoring x)
    (longitudinalLoad (shearAmplitude * phaseCosine x) (Real.cos (x 0))) ∂area) ≤ _
  rw [addition]
  change _ ≤ TractionCapStationary.rationalCapSquared + shearEnvelope +
    2 * maxSlope * jacobianUpper * shearAmplitude * mixedMomentUpper
  linarith [shear_term_upper]

theorem upward_normal_cap_bound :
    (∫ x, capSquared maxSlope (restoring .upwardNormal x - pressure .upwardNormal x)
      (load .upwardNormal x) ∂area) ≤ upwardEnvelope := by
  rw [upward_normal_cap_integral]
  have t_nonneg := sub_nonneg.mpr (one_le_radiusJacobian maxSlope)
  have t_upper : radiusJacobian maxSlope - 1 ≤ TractionCapStationary.jacobianExcess := by
    unfold TractionCapStationary.jacobianExcess
    linarith [TractionCapStationary.radiusJacobian_le_quadratic maxSlope]
  have squared := pow_le_pow_left₀ t_nonneg t_upper 2
  unfold upwardEnvelope
  linarith [TractionCapStationary.signed_normal_cap_rational]

theorem upward_mixed_cap_bound :
    (∫ x, capSquared maxSlope (restoring .upwardMixed x - pressure .upwardMixed x)
      (load .upwardMixed x) ∂area) ≤ envelope .upwardMixed := by
  have hb : Continuous (fun x : Point => TractionCapStationary.restoring x + 1) :=
    TractionCapStationary.restoring_continuous.add continuous_const
  have addition := integral_shear_addition (fun x => TractionCapStationary.restoring x + 1)
    (fun x => 1 + Real.cos (x 0)) hb (by fun_prop)
  have scaled := cross_term_upper upward_absolute_moment_le (by norm_num [upwardMomentUpper])
  simp only [restoring, pressure, sub_neg_eq_add, load]
  change (∫ x, capSquared maxSlope (TractionCapStationary.restoring x + 1)
    (longitudinalLoad (shearAmplitude * phaseCosine x) (1 + Real.cos (x 0))) ∂area) ≤ _
  rw [addition]
  change _ ≤ upwardEnvelope + shearEnvelope +
    2 * maxSlope * jacobianUpper * shearAmplitude * upwardMomentUpper
  have base := upward_normal_cap_bound
  simp only [restoring, pressure, sub_neg_eq_add, load] at base
  change (∫ x, capSquared maxSlope (TractionCapStationary.restoring x + 1)
    (normalLoad (1 + Real.cos (x 0))) ∂area) ≤ upwardEnvelope at base
  linarith [shear_term_upper]

theorem cap_le_envelope (family : Family) :
    (∫ x, capSquared maxSlope (restoring family x - pressure family x) (load family x) ∂area) ≤ envelope family := by
  cases family
  · exact transverse_shear_cap_bound
  · exact mixed_signed_cap_bound
  · exact upward_normal_cap_bound
  · exact upward_mixed_cap_bound

theorem envelope_le_defectCap (family : Family) : envelope family ≤ defectCap family ^ 2 := by
  cases family <;> norm_num [envelope, defectCap, shearEnvelope, upwardEnvelope, jacobianUpper,
    shearAmplitude, mixedMomentUpper, upwardMomentUpper, TractionCapStationary.rationalCapSquared,
    TractionCapStationary.jacobianExcess, TractionCapStationary.remainderCoefficient,
    TractionCapStationary.maxSlope, TractionCapStationary.surfaceTension, TractionCapStationary.amplitude]

theorem complete_cap (family : Family) :
    (∫ x, capSquared maxSlope (restoring family x - pressure family x) (load family x) ∂area) ≤ defectCap family ^ 2 :=
  (cap_le_envelope family).trans (envelope_le_defectCap family)

theorem all_graphs_cap (family : Family) (height : Point → ℝ) (slope : Point → Horizontal)
    (admitted : ∀ᵐ x ∂area, ‖slope x‖ ≤ maxSlope)
    (boundary_integrable : Integrable
      (fun x => ‖stationaryBoundary (restoring family x) (pressure family x) (load family x)
        (height x) (slope x)‖ ^ 2) area) :
    (∫ x, ‖stationaryBoundary (restoring family x) (pressure family x) (load family x)
      (height x) (slope x)‖ ^ 2 ∂area) ≤ defectCap family ^ 2 := by
  exact stationary_all_graphs_cap TractionCapStationary.maxSlope_pos.le
    (restoring family) (pressure family) (load family) (cap_integrable family)
    (complete_cap family) height slope admitted boundary_integrable

end

end Navier.Semantics.TractionCapStationaryFamilies

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidateSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidateSlope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.jacobianUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.jacobianUpper

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearEnvelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upwardEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upwardEnvelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.shearAmplitude_pos

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.defectCap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.defectCap_pos

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.hasDerivAt_candidate_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.hasDerivAt_candidate_coordinate

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring_meaning

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.candidate_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.candidate_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.restoring_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.restoring_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure_constant

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.pressure_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.pressure_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.load_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.load_continuous

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.cap_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.cap_integrable

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_integral

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.transverse_shear_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.mixed_signed_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upward_normal_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.upward_mixed_cap_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.cap_le_envelope

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.envelope_le_defectCap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.complete_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.complete_cap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.all_graphs_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.all_graphs_cap

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.transverseShear

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.mixedSigned

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardNormal

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.upwardMixed

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.rec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.rec

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.recOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.recOn

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.casesOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.casesOn

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusionType' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusionType

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusion' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.Family.noConfusion

/-- info: 'Navier.Semantics.TractionCapStationaryFamilies.instDecidableEqFamily' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamilies.instDecidableEqFamily
