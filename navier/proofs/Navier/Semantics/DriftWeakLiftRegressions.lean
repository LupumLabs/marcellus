import Navier.Semantics.DriftWeakLiftSmooth
import Navier.Semantics.DriftWeakLiftTime
import Navier.Semantics.DriftWeakLiftDissipation

/-! Signed, endpoint, nonlinear, and axiom regressions for the full weak lift. -/

namespace Navier.Semantics.DriftWeakLiftRegressions

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceModeFamily FreeSurfaceModeTraction FreeSurfaceCellCertificate
open DriftKernel DriftLoad DriftWeakLift
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 400000

noncomputable section

/-- Reversing the actual input slope preserves its squared anchored speed. -/
theorem squared_speed_slope_reversal (p : Point) (g : L2) :
    squareSpeed p (-g) = squareSpeed p g := by
  simp only [squareSpeed, map_neg, neg_apply, neg_neg]

/-- Real viscous work is odd and squared-speed work is even in the actual slope. -/
theorem signed_slope_reversal (p : Point) (k : Frequency) (g : L2) :
    weakLift p k (-g) = -linearLift p k g + nonlinearLift p k (squareSpeed p g) := by
  simp only [weakLift, map_neg, squared_speed_slope_reversal]

/-- Reversing the real height phase reverses all signed work. -/
theorem signed_height_reversal (p : Point) (k : Frequency) (g : L2)
    (ξ : PhaseVector) (v : V p k) :
    weakLift p k g (-ξ) v = -weakLift p k g ξ v := by simp only [map_neg, neg_apply]

/-- Zero along-wind wavenumber annihilates the entire full lift. -/
theorem zero_alpha (p : Point) (k : Frequency) (g : L2) (zero : k.wavevector 0 = 0) :
    weakLift p k g = 0 := weakLift_crosswind p k g (by simp [windWave, zero])

/-- Both nonlinear entries carry a second signed along-wind factor. -/
theorem nonlinear_alpha_squared (p : Point) (k : Frequency) (q : L2)
    (ξ : PhaseVector) (v : V p k) :
    nonlinearLift p k q ξ v = windWave k ^ 2 *
      (p.1.density / waveNumber k ^ 2 *
        inner ℝ (outer (mulP p.1.depth q) ξ) (slopeTest p k v) +
        p.1.density * p.1.depth * inner ℝ (outer (mulChi q) ξ) (valueTest p k v)) := by
  simp only [nonlinearLift, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    phaseWork_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

private theorem zero_class_value (f : L2) {F : ℝ → ℝ} (continuous : Continuous F)
    (same : f =ᵐ[unitMeasure] F) (zero : f = 0) {s : ℝ} (inside : s ∈ Icc (0 : ℝ) 1) :
    F s = 0 := by
  have classzero : f =ᵐ[unitMeasure] fun _ => 0 := by
    rw [zero]
    exact Lp.coeFn_zero ℝ (2 : ENNReal) unitMeasure
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1)
    (same.symm.trans classzero) continuous.continuousOn continuous_const.continuousOn inside

/-- The horizontal squared-speed coefficient is nonzero for the anchored
constant-slope profile, so dropping it changes the full load data. -/
theorem horizontal_squared_speed_nonzero (p : Point) :
    mulP p.1.depth (squareSpeed p one) ≠ 0 := by
  intro zero
  have same : mulP p.1.depth (squareSpeed p one) =ᵐ[unitMeasure]
      fun s => chiZ p.1.depth s * speed p one s ^ 2 := by
    filter_upwards [mulP_coe p.1.depth (squareSpeed p one), squareSpeed_coe p one] with s hp hs
    rw [hp, hs]
  have continuous : Continuous (fun s => chiZ p.1.depth s * speed p one s ^ 2) := by
    have speedContinuous := speed_continuous p one
    unfold chiZ
    fun_prop
  have value := zero_class_value _ continuous same zero (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [DriftWeakLift.speed, primitive_one (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)] at value
  have h := p.2.depth
  have positive : 0 < chiZ p.1.depth (1 / 2) * (p.1.depth * (1 / 2)) ^ 2 := by
    unfold chiZ
    positivity
  linarith

/-- The vertical squared-speed coefficient is independently nonzero for the
same anchored constant-slope profile. -/
theorem vertical_squared_speed_nonzero (p : Point) : mulChi (squareSpeed p one) ≠ 0 := by
  intro zero
  have same : mulChi (squareSpeed p one) =ᵐ[unitMeasure]
      fun s => chi s * speed p one s ^ 2 := by
    filter_upwards [mulChi_coe (squareSpeed p one), squareSpeed_coe p one] with s hp hs
    rw [hp, hs]
  have continuous : Continuous (fun s => chi s * speed p one s ^ 2) := by
    have speedContinuous := speed_continuous p one
    unfold chi
    fun_prop
  have value := zero_class_value _ continuous same zero (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simp only [chi, DriftWeakLift.speed, primitive_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num), sub_self,
    zero_pow (by decide : 3 ≠ 0), sub_zero, mul_one, one_mul] at value
  nlinarith [p.2.depth]

/-- Both nonlinear entries of the strong comparison tuple survive at nonzero
along-wind wavenumber, for one and the same input profile. -/
theorem both_squared_entries_survive (p : Point) (k : Frequency) (H : L2)
    (nonzero : windWave k ≠ 0) :
    (strongKernels p k one H).1.2 ≠ 0 ∧ (strongKernels p k one H).2.1 ≠ 0 :=
  ⟨smul_ne_zero nonzero (horizontal_squared_speed_nonzero p),
    smul_ne_zero nonzero (vertical_squared_speed_nonzero p)⟩

/-- Neither endpoint cancellation requires an endpoint value of the drift slope. -/
theorem weighted_test_has_two_zero_traces (h : ℝ) (f : L2) :
    (weightedTestH1 h f).value 0 = 0 ∧ (weightedTestH1 h f).value 1 = 0 :=
  ⟨(weightedTestH1 h f).bed, (weightedTestH1 h f).surface⟩

end
end Navier.Semantics.DriftWeakLiftRegressions

/-! Central axiom pins: only Lean's ordinary classical quotient foundations. -/

/-- info: 'Navier.Semantics.DriftWeakLift.weakLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLift.weakLift

/-- info: 'Navier.Semantics.DriftWeakLift.weakLift_eq_cVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLift.weakLift_eq_cVolume

/-- info: 'Navier.Semantics.DriftWeakLift.integral_squareSpeed_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLift.integral_squareSpeed_norm_sq_le

/-- info: 'Navier.Semantics.DriftWeakLift.weakLift_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLift.weakLift_memLp

/-- info: 'Navier.Semantics.DriftWeakLift.weakLift_height_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLift.weakLift_height_memLp

/-- info: 'Navier.Semantics.DriftWeakLift.weakLift_work_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLift.weakLift_work_integrable

/-- info: 'Navier.Semantics.DriftWeakLift.weakLift_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLift.weakLift_energy_bound

/-- info: 'Navier.Semantics.DriftWeakLiftRegressions.both_squared_entries_survive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftWeakLiftRegressions.both_squared_entries_survive
