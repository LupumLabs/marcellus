import Navier.FreeSurfaceResponseCurl.VelocityMemory.Memory
import Navier.FreeSurfaceResponseCurl.VelocityMemory.Omission

/-! Contact with the committed clock, affine ramp loads and wet frozen chart. -/

namespace Navier.FreeSurfaceResponseCurl.VelocityMemory

open Aeneas Aeneas.Std Result
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization BinaryEncoding
open Navier.FreeSurfaceResponseSource.Capture (arrayAt descriptor)
open Navier.FreeSurfaceResponseDetailSource.Commit (endpointTime)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open NavierVelocityMemorySource (initialFactorWord)
open ReciprocalGraph
open GraphWindImpulse (Trajectory)
open scoped ContDiff RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1200

noncomputable section

theorem committed_initial_factor (j : Fin 2) :
    let d := descriptor .RadauIIA
    ((initialFactorWord j).val : ℝ) = ((arrayAt d.source j).val : ℝ) / (d.scale.val : ℝ) := by
  fin_cases j
  · change ((2 : ℤ) : ℝ) = ((4 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
    norm_num
  · change ((-2 : ℤ) : ℝ) = ((-4 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
    norm_num

private theorem clock_word (bits limb exponent : ℕ) (positive : bits < 2 ^ 63)
    (decoded : decode .binary64 bits = some (limb * 2 ^ exponent)) :
    wordValue bits = (limb : ℝ) * 2 ^ exponent / 2 ^ 1074 := by
  rw [wordValue, Nat.mod_eq_of_lt positive, decoded]
  simp only [if_pos (Nat.div_eq_of_lt positive), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Receipt clock checks and the exact reference times. The measured internal
stage words represent the rounded times, with their signed error stated here. -/
theorem original_velocity_memory_clocks (b4 b5 : Trajectory)
    (joined : Continuation.ReceiptContact b4.receipt b5.receipt)
    (method4 : b4.receipt.method = .RadauIIA) (method5 : b5.receipt.method = .RadauIIA)
    (start4 : b4.receipt.start.bits.val = 0x3fd0000000000000)
    (duration4 : b4.receipt.duration.bits.val = 0x3fb0000000000000)
    (duration5 : b5.receipt.duration.bits.val = 0x3fb0000000000000)
    (early4 : (arrayAt b4.receipt.stage_times (0 : Fin 2)).bits.val = 0x3fd1555555555555)
    (late4 : (entry b4.receipt.stage_times (1 : Fin 2)).bits.val = 0x3fd4000000000000)
    (early5 : (arrayAt b5.receipt.stage_times (0 : Fin 2)).bits.val = 0x3fd5555555555555)
    (late5 : (entry b5.receipt.stage_times (1 : Fin 2)).bits.val = 0x3fd8000000000000) :
    wordValue b4.receipt.start.bits.val = 1 / 4 ∧
      (b4.duration : ℝ) = 1 / 16 ∧ (b5.duration : ℝ) = 1 / 16 ∧
      wordValue b5.receipt.start.bits.val = 5 / 16 ∧
      wordValue (arrayAt b4.receipt.stage_times (0 : Fin 2)).bits.val = 13 / 48 - 1 / (3 * 2 ^ 54) ∧
      wordValue (arrayAt b5.receipt.stage_times (0 : Fin 2)).bits.val = 1 / 3 - 1 / (3 * 2 ^ 54) ∧
      wordValue (endpointTime b5.receipt).bits.val = 3 / 8 ∧
      (∀ m, b4.endLoad m = b5.startLoad m) ∧
      ∀ m j, ((Continuation.sourceWindCell b5.receipt b5.admitted).load m j).realLoad =
        OriginalLoad.affine (b5.startLoad m).realLoad (b5.endLoad m).realLoad (if j = 0 then 1 / 3 else 1) := by
  have start5 : b5.receipt.start.bits.val = 0x3fd4000000000000 := by
    rw [← joined.clock, endpointTime, method4]
    exact late4
  have endpoint5 : (endpointTime b5.receipt).bits.val = 0x3fd8000000000000 := by
    rw [endpointTime, method5]
    exact late5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, joined.joinLoad_eq, original_radau_load b5 method5⟩
  · rw [start4, clock_word _ 4503599627370496 1020 (by decide) (by decide)]
    norm_num
  · rw [b4.duration_word, duration4, clock_word _ 4503599627370496 1018 (by decide) (by decide)]
    norm_num
  · rw [b5.duration_word, duration5, clock_word _ 4503599627370496 1018 (by decide) (by decide)]
    norm_num
  · rw [start5, clock_word _ 5629499534213120 1020 (by decide) (by decide)]
    norm_num
  · rw [early4, clock_word _ 4878899596318037 1020 (by decide) (by decide)]
    norm_num
  · rw [early5, clock_word _ 6004799503160661 1020 (by decide) (by decide)]
    norm_num
  · rw [endpoint5, clock_word _ 6755399441055744 1020 (by decide) (by decide)]
    norm_num

variable {ν ι : Type} [Fintype ν] [Fintype ι]

omit [Fintype ν] [Fintype ι] in
theorem short_wave_square_null (band : Band ι) (waves : WaveWords ι)
    (matched : ∀ i j, (waves i j).val = (band.frequency i).wavevector j) (i : PhaseIndex ι)
    (selected : NavierVelocityMemorySource.added_velocity_wave (waves i.1 0) (waves i.1 1) = ok true) :
    HeightObserver.square.weights band i = 0 := by
  rw [NavierVelocityMemorySource.added_wave_call, Result.ok.injEq, decide_eq_true_eq] at selected
  have ny : (band.frequency i.1).wavevector 1 = 4 := (matched i.1 1).symm.trans selected.2
  have sinc : Real.sinc Real.pi = 0 := by
    simp [Real.sinc_of_ne_zero Real.pi_ne_zero]
  simp [HeightObserver.weights, quarterWeights, GraphHeightUpdate.quarterMultiplier, ny, sinc]

omit [Fintype ι] in
private theorem phase_abs (p : Parameters) (band : Band ι) (m : ι) (ph : Fin 2) (x : Horizontal) :
    |phaseField p band m ph x| ≤ Real.sqrt 2 := by
  fin_cases ph
  · simpa [phaseField, phase, height_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (angle (band.frequency m).wavevector (p.fundamental • x)))
        (Real.sqrt_nonneg 2)
  · simpa [phaseField, phase, height_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (angle (band.frequency m).wavevector (p.fundamental • x)))
        (Real.sqrt_nonneg 2)

omit [Fintype ν] in
/-- The native phase-sum wet test is uniform over the entire horizontal graph. -/
theorem phase_cap_wet (p : Parameters) (band : Band ι) (a : Heights ι) (rootUpper wet : ℝ)
    (root : Real.sqrt 2 ≤ rootUpper)
    (computed : wet ≤ p.physical.1.depth - rootUpper * ∑ m, ∑ ph, |a m ph|)
    (positive : 0 < wet) (x : Horizontal) :
    wet ≤ p.physical.1.depth + surface p band a x ∧ -p.physical.1.depth < surface p band a x := by
  have cap : |surface p band a x| ≤ rootUpper * ∑ m, ∑ ph, |a m ph| := by
    rw [surface_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ph _ => ?_)
    rw [abs_mul, mul_comm rootUpper]
    exact mul_le_mul_of_nonneg_left ((phase_abs p band m ph x).trans root) (abs_nonneg _)
  have lower := (abs_le.mp cap).1
  constructor <;> linarith only [lower, computed, positive]

omit [Fintype ν] in
/-- Every reset preserves both the complete stored height and the frozen
graph built from it. Exact carry and reset advances can use the same matched
trace in `exact_frozen_graph_rows`. -/
theorem shared_frozen_geometry {κ : Type} (p : Parameters) (band : Band ι)
    (endpoint : StateWords ν κ) (prior : PhaseIndex ι → Option κ) (waves : WaveWords ν)
    (first second : Bool) :
    let carry := (sourceWords endpoint prior waves false false).decode
    let reset := (sourceWords endpoint prior waves first second).decode
    carry.snd = reset.snd ∧ frozenGeometry p band false carry.snd = frozenGeometry p band false reset.snd :=
  ⟨rfl, rfl⟩

variable [DecidableEq ν]

/-- One wet-depth check and one assembly match cover every velocity reset.
The height on outer rows is the zero extension of the entire stored endpoint. -/
theorem b5_wet_graph_contact {κ : Type} (p : Parameters) (band : Band ι)
    (endpoint : StateWords ν κ) (prior : PhaseIndex ι → Option κ) (waves : WaveWords ν)
    (trace : Trace ν (PhaseIndex ι)) (velocity : Coordinates ν → Transport.SlabVelocity)
    (rootUpper wet : ℝ) (root : Real.sqrt 2 ≤ rootUpper) (positive : 0 < wet) :
    let carry := (sourceWords endpoint prior waves false false).decode
    let ζ := frozenGeometry p band false carry.snd
    IsGraphTrace p band trace ζ velocity →
    wet ≤ p.physical.1.depth - rootUpper * ∑ m, ∑ ph, |heightPhases carry.snd m ph| →
    ∀ first second,
      let reset := (sourceWords endpoint prior waves first second).decode
      let ζreset := frozenGeometry p band false reset.snd
      IsGraphTrace p band trace ζreset velocity ∧ ∀ x, wet ≤ p.physical.1.depth + ζreset x := by
  intro carry ζ traceContact clearance first second reset ζreset
  have same : ζ = ζreset := (shared_frozen_geometry p band endpoint prior waves first second).2
  rw [← same]
  exact ⟨traceContact, fun x => (phase_cap_wet p band (heightPhases carry.snd) rootUpper wet root clearance positive x).1⟩

omit [Fintype ν] [DecidableEq ν] in
/-- On a matched graph the added weak restoring row is the negative of the
physical pressure work against an added-wave Cartesian test field. -/
theorem omitted_pressure_physical {U A : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    (p : Parameters) (band : Band ι) (blocks : Blocks U A (HeightEnergy ι))
    (graph : Horizontal → ℝ) (smooth : ContDiff ℝ ∞ graph)
    (synthesis : A → Transport.SlabVelocity) (smoothV : ∀ a, Transport.SmoothVelocity (synthesis a))
    (traceContact : ∀ a, heightPhases (blocks.addedTrace a) = projectedFlux p band graph (synthesis a))
    (stiffnessContact : ∀ η i, blocks.fullMetric.stiffness η i = phaseStiffness p band i * η i)
    (η : HeightEnergy ι) (test : A) :
    inner ℝ test (blocks.omittedPressure η) = -restoringWork p band graph (heightPhases η) (synthesis test) := by
  rw [Blocks.omittedPressure, ContinuousLinearMap.adjoint_inner_right,
    restoringWork_eq_negative_transpose p band smooth _ (smoothV test), neg_neg, ← traceContact test]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold potentialPair
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  rw [stiffnessContact]
  rfl

end
end Navier.FreeSurfaceResponseCurl.VelocityMemory
