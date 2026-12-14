import Navier.TractionCap.OpticalGeometry
import Navier.TractionCap.Regressions
import Navier.TractionCap.WorkRegressions
import Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions

/-! Actual emitted calls, checked time/radius/normalization, Inconclusive sound
bounds and a finite nonzero-perspective scene. Scalar and spatial ledgers below
are explicit mathematical admissions, not a claim of physical PDE realization.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.Work
open Navier.TractionCap.OpticalHeight Navier.TractionCap.OpticalGeometry
open Navier.Semantics.TractionCapBoundary Navier.Semantics.TractionCapStationaryMoments
open Navier.Semantics.FreeSurfaceOpticalHeight Navier.Semantics.FreeSurfacePerspectiveCamera
open Navier.Semantics.FreeSurfaceOpticalConeScene
open MeasureTheory Set

namespace Navier.TractionCap.OpticalRegressions

namespace Fixture
abbrev zeroInput : StationaryWitness := Navier.TractionCap.Regressions.zeroInput Navier.TractionCap.Regressions.zeroRatio
abbrev zeroOut : Checked := ⟨zeroInput, .Inconclusive⟩
abbrev nonzeroInput : StationaryWitness := Navier.TractionCap.WorkRegressions.nonzeroInput 2#u64
abbrev nonzeroOut : Checked := ⟨nonzeroInput, .Inconclusive⟩
end Fixture

open Fixture
open Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions (flat camera patch)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem actual_zero_source_call : free_surface.traction_cap.check_stationary zeroInput = ok (.Ok zeroOut) :=
  Navier.TractionCap.Regressions.source_tolerance_equality

theorem actual_nonzero_source_call : free_surface.traction_cap.check_stationary nonzeroInput = ok (.Ok nonzeroOut) :=
  Navier.TractionCap.WorkRegressions.source_nonzero_tolerance_equality

private theorem constant_work (w : StationaryWitness) (a : ℝ) (ha : 0 ≤ a)
    (initial : a ≤ ratioValue w.initial_radius ^ 2) :
    WorkPremises w (fun _ => a) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuousOn_const, ?_, ?_, ?_, initial⟩
  · intro t ht
    exact ha
  · intro t ht
    exact hasDerivAt_const t a
  · intro t ht
    norm_num

private theorem constant_norms (w : StationaryWitness) (a : ℝ) (ha : 0 ≤ a) :
    TraceKornPremises w (fun _ => a) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  constructor
  · intro t ht; norm_num
  · intro t ht; norm_num
  · intro t ht; norm_num
  · intro t ht; norm_num
  · intro t ht; simpa using ha
  · intro t ht; simp
  · intro t ht; norm_num
  · intro t ht; simp

private def zeroWork : WorkPremises zeroInput (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  constant_work zeroInput 0 le_rfl (sq_nonneg _)

private def zeroNorms : TraceKornPremises zeroInput (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := constant_norms _ _ le_rfl

private def zeroEvolution : EvolutionPremises zeroInput (fun _ => 0) (fun _ => 0) :=
  zeroWork.toEvolutionPremises_of_trace_korn zeroOut actual_zero_source_call zeroNorms (by intro t ht; simp)

private def zeroSpatial : TerminalSpatialPremises zeroInput (fun _ => 0)
    (fun _ => flat) flat 1 1 0 := by
  constructor
  · norm_num
  · norm_num
  · linarith [Real.pi_gt_d6]
  · exact LipschitzWith.const 0
  · exact LipschitzWith.const 0
  · intro i X
    rfl
  · intro i X
    rfl
  · simp [terminalGraph]

private theorem zeroUpper : uniformUpper zeroOut 1 1 0 = 0 := by
  norm_num [uniformUpper, Fixture.zeroOut, Fixture.zeroInput, Navier.TractionCap.Regressions.zeroInput,
    ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq]

theorem checked_zero_time_radius_parameters :
    zeroOut.witness = zeroInput ∧ ratioValue zeroOut.witness.horizon = 1 ∧
      ratioValue zeroOut.witness.radius_upper = 0 ∧
      ratioValue zeroOut.witness.«parameters».density = 1 ∧
      ratioValue zeroOut.witness.«parameters».gravity = 1 := by
  norm_num [Fixture.zeroOut, Fixture.zeroInput, Navier.TractionCap.Regressions.zeroInput,
    ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq]

theorem zero_normalized_coercivity_same_input :
    ratioValue zeroInput.«parameters».density * ratioValue zeroInput.«parameters».gravity *
      (∫ x, (terminalGraph zeroInput (fun _ => flat) (physicalPoint 1 x) - flat (physicalPoint 1 x)) ^ 2 ∂area) =
        (0 : ℝ) := by simp [terminalGraph]

theorem inconclusive_zero_uniform_height :
    zeroOut.accuracy = .Inconclusive ∧
      ∀ X, |terminalGraph zeroInput (fun _ => flat) X - flat X| ≤ uniformUpper zeroOut 1 1 0 :=
  ⟨rfl, checked_uniform_height zeroInput zeroOut actual_zero_source_call zeroEvolution zeroSpatial⟩

theorem work_route_zero_uniform_height :
    ∀ X, |terminalGraph zeroInput (fun _ => flat) X - flat X| ≤ uniformUpper zeroOut 1 1 0 :=
  checked_uniform_height_of_trace_korn zeroInput zeroOut actual_zero_source_call zeroWork zeroNorms
    (by intro t ht; simp) zeroSpatial

private def nonzeroWork : WorkPremises nonzeroInput (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  apply constant_work nonzeroInput 1 (by norm_num)
  norm_num [Fixture.nonzeroInput, Navier.TractionCap.WorkRegressions.nonzeroInput,
    ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq]

private def nonzeroNorms : TraceKornPremises nonzeroInput (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := constant_norms _ _ (by norm_num)

private def nonzeroEvolution : EvolutionPremises nonzeroInput (fun _ => 1) (fun _ => 0) :=
  nonzeroWork.toEvolutionPremises_of_trace_korn nonzeroOut actual_nonzero_source_call nonzeroNorms
    (by intro t ht; simp)

private def nonzeroSpatial : TerminalSpatialPremises nonzeroInput (fun _ => 1)
    (fun _ _ => -1) (fun _ => 0) 1 1 0 := by
  constructor
  · norm_num
  · norm_num
  · linarith [Real.pi_gt_d6]
  · exact LipschitzWith.const (-1)
  · exact LipschitzWith.const 0
  · intro i X
    rfl
  · intro i X
    rfl
  · norm_num [terminalGraph, Fixture.nonzeroInput, Navier.TractionCap.WorkRegressions.nonzeroInput,
      ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq]

theorem nonzero_checked_horizon_and_radius :
    ratioValue nonzeroOut.witness.horizon = 1 ∧ ratioValue nonzeroOut.witness.radius_upper = 2 := by
  norm_num [Fixture.nonzeroOut, Fixture.nonzeroInput, Navier.TractionCap.WorkRegressions.nonzeroInput,
    ratioValue, UScalar.ofNat, UScalar.ofNatCore_val_eq]

theorem inconclusive_nonzero_radius_stays_sound :
    nonzeroOut.accuracy = .Inconclusive ∧ Real.sqrt (1 : ℝ) ≤ ratioValue nonzeroOut.witness.radius_upper :=
  ⟨rfl, checked_radius_bound nonzeroInput nonzeroOut actual_nonzero_source_call nonzeroEvolution⟩

theorem inconclusive_nonzero_uniform_height_stays_sound :
    nonzeroOut.accuracy = .Inconclusive ∧
      ∀ X : Horizontal, |terminalGraph nonzeroInput (fun _ _ => -1) X - 0| ≤ uniformUpper nonzeroOut 1 1 0 :=
  ⟨rfl, checked_uniform_height nonzeroInput nonzeroOut actual_nonzero_source_call nonzeroEvolution nonzeroSpatial⟩

private def perspectiveCamera : CameraPremises zeroOut 1 1 0 camera flat 0 0 (1 / 4) := by
  have admitted := Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_admission
  refine ⟨admitted.lower_le_upper, admitted.lower_bound, admitted.upper_bound, ?_,
    admitted.a0_nonneg, admitted.perspective_bound, admitted.contraction⟩
  simpa only [zeroUpper, add_zero] using admitted.below_camera

private def perspectiveScene : SceneBounds camera 0
    (0 - uniformUpper zeroOut 1 1 0) (0 + uniformUpper zeroOut 1 1 0) (1 / 4) patch := by
  simpa only [zeroUpper, sub_zero, add_zero] using
    Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.finite_patch_bounds

/-- Actual checker return plus explicit independent admissions reaches a full
nonzero-perspective finite branch, even with scalar Inconclusive accuracy. -/
theorem actual_checker_nonzero_perspective_branches :
    CompleteBranch
      (actual_graph_admission zeroInput zeroOut actual_zero_source_call zeroEvolution zeroSpatial perspectiveCamera)
      patch 0 ∧
    CompleteBranch (candidate_graph_admission zeroOut zeroSpatial perspectiveCamera) patch 0 := by
  apply checked_complete_branches zeroInput zeroOut actual_zero_source_call zeroEvolution zeroSpatial
    perspectiveCamera patch perspectiveScene 0 0
  · exact hasGradientAt_const (𝕜 := ℝ) (F := Horizontal) (c := 0) (x := _)
  · exact hasGradientAt_const (𝕜 := ℝ) (F := Horizontal) (c := 0) (x := _)

theorem same_box_primary_displacement_zero :
    let actual := actual_graph_admission zeroInput zeroOut actual_zero_source_call zeroEvolution zeroSpatial perspectiveCamera
    let candidate := candidate_graph_admission zeroOut zeroSpatial perspectiveCamera
    ‖primaryPoint actual - primaryPoint candidate‖ ≤ 0 := by
  have bound := (checked_primary_displacement zeroInput zeroOut actual_zero_source_call zeroEvolution
    zeroSpatial perspectiveCamera).2.2
  simpa only [zeroUpper, mul_zero, zero_div] using bound

theorem source_branch_has_nonzero_perspective :
    ‖camera.sensor - camera.aperture‖ / camera.height = 1 / 4 :=
  Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera_nonzero_perspective

end

end Navier.TractionCap.OpticalRegressions

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.zeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.zeroInput

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.zeroOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.zeroOut

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.nonzeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.nonzeroInput

/-- info: 'Navier.TractionCap.OpticalRegressions.Fixture.nonzeroOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.Fixture.nonzeroOut

/-- info: 'Navier.TractionCap.OpticalRegressions.actual_zero_source_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.actual_zero_source_call

/-- info: 'Navier.TractionCap.OpticalRegressions.actual_nonzero_source_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.actual_nonzero_source_call

/-- info: 'Navier.TractionCap.OpticalRegressions.checked_zero_time_radius_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.checked_zero_time_radius_parameters

/-- info: 'Navier.TractionCap.OpticalRegressions.zero_normalized_coercivity_same_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.zero_normalized_coercivity_same_input

/-- info: 'Navier.TractionCap.OpticalRegressions.inconclusive_zero_uniform_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.inconclusive_zero_uniform_height

/-- info: 'Navier.TractionCap.OpticalRegressions.work_route_zero_uniform_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.work_route_zero_uniform_height

/-- info: 'Navier.TractionCap.OpticalRegressions.nonzero_checked_horizon_and_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.nonzero_checked_horizon_and_radius

/-- info: 'Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_radius_stays_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_radius_stays_sound

/-- info: 'Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_uniform_height_stays_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.inconclusive_nonzero_uniform_height_stays_sound

/-- info: 'Navier.TractionCap.OpticalRegressions.actual_checker_nonzero_perspective_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.actual_checker_nonzero_perspective_branches

/-- info: 'Navier.TractionCap.OpticalRegressions.same_box_primary_displacement_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.same_box_primary_displacement_zero

/-- info: 'Navier.TractionCap.OpticalRegressions.source_branch_has_nonzero_perspective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalRegressions.source_branch_has_nonzero_perspective
