import Navier.TractionCap.OpticalHeight
import Navier.Semantics.FreeSurfaceOpticalConeScene

/-! Conditional terminal finite-distance perspective branches from the actual
stationary checker radius. A candidate height bracket is enlarged by the
derived uniform error; both graphs then use the identical scalar box.

Camera and SceneBounds inequalities are explicit, currently unchecked geometric
premises. No Rust geometry-checker authority is claimed. The closed scene is
exactly the graph and one finite emitter, with the existing orientation,
closed-edge, touching/tie, incoming-exclusion and outgoing-first semantics.
This terminal-time theorem asserts no shutter coverage or radiance interval.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.Work
open Navier.TractionCap.OpticalHeight
open Navier.Semantics.TractionCapBoundary Navier.Semantics.FreeSurfacePerspectiveCamera
open Navier.Semantics.FreeSurfaceOpticalConeScene

namespace Navier.TractionCap.OpticalGeometry

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Independent candidate-bracket and numeric perspective conditions. The
expanded actual bracket is computed from the returned radius, never supplied
as a separate caller assertion. These inequalities await a geometry checker. -/
structure CameraPremises (out : Checked) (L0 r : ℝ) (P : NNReal) (c : Camera)
    (zeta : Horizontal → ℝ) (lower upper a0 : ℝ) : Prop where
  ordered : lower ≤ upper
  candidate_lower : ∀ X, lower ≤ zeta X
  candidate_upper : ∀ X, zeta X ≤ upper
  below_camera : upper + uniformUpper out L0 r P < c.height
  a0_nonneg : 0 ≤ a0
  perspective_bound : ‖c.sensor - c.aperture‖ / c.height ≤ a0
  contraction : a0 * (P : ℝ) < 1

/-- The candidate uses the same expanded bracket as the exact graph. -/
theorem candidate_graph_admission
    {w : StationaryWitness} (out : Checked) {e : ℝ → ℝ}
    {eta : ℝ → Horizontal → ℝ} {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P)
    {c : Camera} {lower upper a0 : ℝ} (camera : CameraPremises out L0 r P c zeta lower upper a0) :
    GraphAdmission c zeta P (lower - uniformUpper out L0 r P) (upper + uniformUpper out L0 r P) a0 := by
  have hn := uniformUpper_nonnegative out L0 spatial.radius_pos.le P
  refine ⟨spatial.candidate_slope, ?_, ?_, ?_, camera.below_camera,
    camera.a0_nonneg, camera.perspective_bound, camera.contraction⟩
  · linarith [camera.ordered]
  · intro X
    linarith [camera.candidate_lower X]
  · intro X
    linarith [camera.candidate_upper X]

/-- The exact bracket follows from actual checker success and the derived
uniform error; neither exact height bounds nor a supplied root are assumed. -/
theorem actual_graph_admission (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot : ℝ → ℝ} (evolution : EvolutionPremises w e edot)
    {eta : ℝ → Horizontal → ℝ} {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P)
    {c : Camera} {lower upper a0 : ℝ} (camera : CameraPremises out L0 r P c zeta lower upper a0) :
    GraphAdmission c (terminalGraph w eta) P
      (lower - uniformUpper out L0 r P) (upper + uniformUpper out L0 r P) a0 := by
  have hn := uniformUpper_nonnegative out L0 spatial.radius_pos.le P
  have uniform := checked_uniform_height w out called evolution spatial
  refine ⟨spatial.actual_slope, ?_, ?_, ?_, camera.below_camera,
    camera.a0_nonneg, camera.perspective_bound, camera.contraction⟩
  · linarith [camera.ordered]
  · intro X
    have error := (abs_le.mp (uniform X)).1
    linarith [camera.candidate_lower X]
  · intro X
    have error := (abs_le.mp (uniform X)).2
    linarith [camera.candidate_upper X]

/-- Both primary hits are derived by finite-distance perspective on the
same scalar box. Their displacement uses the checked uniform error. -/
theorem checked_primary_displacement (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot : ℝ → ℝ} (evolution : EvolutionPremises w e edot)
    {eta : ℝ → Horizontal → ℝ} {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P)
    {c : Camera} {lower upper a0 : ℝ} (camera : CameraPremises out L0 r P c zeta lower upper a0) :
    let actual := actual_graph_admission w out called evolution spatial camera
    let candidate := candidate_graph_admission out spatial camera
    |primaryHeight actual - primaryHeight candidate| ≤ uniformUpper out L0 r P / (1 - a0 * (P : ℝ)) ∧
      ‖horizontal (primaryPoint actual) - horizontal (primaryPoint candidate)‖ ≤
        a0 * uniformUpper out L0 r P / (1 - a0 * (P : ℝ)) ∧
      ‖primaryPoint actual - primaryPoint candidate‖ ≤
        Real.sqrt (1 + a0 ^ 2) * uniformUpper out L0 r P / (1 - a0 * (P : ℝ)) := by
  dsimp only
  have uniform := checked_uniform_height w out called evolution spatial
  exact ⟨primary_height_displacement _ _ uniform, primary_horizontal_displacement _ _ uniform,
    primary_point_displacement _ _ (uniformUpper_nonnegative out L0 spatial.radius_pos.le P) uniform⟩

/-- Actual complete finite branch in exactly the declared closed scene at the
checked horizon. The normal means the gradient at the derived primary hit;
its norm bound is derived from the global Lipschitz admission. -/
theorem checked_complete_branch (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot : ℝ → ℝ} (evolution : EvolutionPremises w e edot)
    {eta : ℝ → Horizontal → ℝ} {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P)
    {c : Camera} {lower upper a0 : ℝ} (camera : CameraPremises out L0 r P c zeta lower upper a0)
    (emitter : Emitter)
    (scene : SceneBounds c P (lower - uniformUpper out L0 r P) (upper + uniformUpper out L0 r P) a0 emitter)
    (p : Horizontal)
    (gradient : HasGradientAt (terminalGraph w eta) p
      (horizontal (primaryPoint (actual_graph_admission w out called evolution spatial camera)))) :
    CompleteBranch (actual_graph_admission w out called evolution spatial camera) emitter p :=
  complete_branch_of_admissions _ scene p gradient

/-- The same box and finite scene support both branches, with each normal
identified at its own actual primary hit. No shared-hit or symmetry claim is made. -/
theorem checked_complete_branches (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot : ℝ → ℝ} (evolution : EvolutionPremises w e edot)
    {eta : ℝ → Horizontal → ℝ} {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P)
    {c : Camera} {lower upper a0 : ℝ} (camera : CameraPremises out L0 r P c zeta lower upper a0)
    (emitter : Emitter)
    (scene : SceneBounds c P (lower - uniformUpper out L0 r P) (upper + uniformUpper out L0 r P) a0 emitter)
    (actualSlope candidateSlope : Horizontal)
    (actual_gradient : HasGradientAt (terminalGraph w eta) actualSlope
      (horizontal (primaryPoint (actual_graph_admission w out called evolution spatial camera))))
    (candidate_gradient : HasGradientAt zeta candidateSlope
      (horizontal (primaryPoint (candidate_graph_admission out spatial camera)))) :
    CompleteBranch (actual_graph_admission w out called evolution spatial camera) emitter actualSlope ∧
      CompleteBranch (candidate_graph_admission out spatial camera) emitter candidateSlope :=
  ⟨checked_complete_branch w out called evolution spatial camera emitter scene actualSlope actual_gradient,
    complete_branch_of_admissions _ scene candidateSlope candidate_gradient⟩

end

end Navier.TractionCap.OpticalGeometry

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.mk

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.rec

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.recOn

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.casesOn

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.ordered

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_lower

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.candidate_upper

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.below_camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.below_camera

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.a0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.a0_nonneg

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.perspective_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.perspective_bound

/-- info: 'Navier.TractionCap.OpticalGeometry.CameraPremises.contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.CameraPremises.contraction

/-- info: 'Navier.TractionCap.OpticalGeometry.candidate_graph_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.candidate_graph_admission

/-- info: 'Navier.TractionCap.OpticalGeometry.actual_graph_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.actual_graph_admission

/-- info: 'Navier.TractionCap.OpticalGeometry.checked_primary_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.checked_primary_displacement

/-- info: 'Navier.TractionCap.OpticalGeometry.checked_complete_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.checked_complete_branch

/-- info: 'Navier.TractionCap.OpticalGeometry.checked_complete_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalGeometry.checked_complete_branches
