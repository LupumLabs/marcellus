import Navier.GroundedPotential.Routed
import Navier.SwappedFace.RoutedWitness

/-! First-gate attainment in the single exact, globally solved routed mask. -/

namespace Navier.SwappedFace.RoutedGlobal

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.GroundedPotential
open Navier.ZeroNormalFace (Field Mode Trace)
open Set

noncomputable section

/-- Held outward rates in the unit-inlet, zero-command witness. -/
def outward (mode : Mode) (face : Face) : ℝ :=
  match mode with
  | .a => Routed.certificate.outward Routed.lower face
  | .b => Routed.certificate.outward Routed.upper face

theorem shared_outward_zero : outward .a .zMax = 0 ∧ outward .b .zMin = 0 := by
  constructor
  · rw [outward, Routed.lower_outward]
    norm_num [Routed.lowerExpected]
  · rw [outward, Routed.upper_outward]
    norm_num [Routed.upperExpected]

/-- Interpolate each velocity component between its values oriented in the
positive coordinate direction. The normal laws use `z = 0` on the shared face. -/
def field : Field where
  axial := fun mode ↦ AffineFlow.ofEndpoints (-(1 / 2)) (1 / 2)
    (-outward mode .xMin) (outward mode .xMax)
  lateral := fun mode ↦ AffineFlow.ofEndpoints (-(1 / 2)) (1 / 2)
    (-outward mode .yMin) (outward mode .yMax)
  normalSlope := fun mode ↦ outward mode .zMin + outward mode .zMax

/-- Recover every outward endpoint from the affine laws in the two unit cells. -/
def reconstructedOutward (mode : Mode) : Face → ℝ
  | .xMin => -(field.axial mode).rate (-(1 / 2))
  | .xMax => (field.axial mode).rate (1 / 2)
  | .yMin => -(field.lateral mode).rate (-(1 / 2))
  | .yMax => (field.lateral mode).rate (1 / 2)
  | .zMin => -(field.normalSlope mode * (if mode = .a then -1 else 0))
  | .zMax => field.normalSlope mode * (if mode = .a then 0 else 1)

theorem reconstructed_outward_eq (mode : Mode) (face : Face) :
    reconstructedOutward mode face = outward mode face := by
  cases face
  · simp [reconstructedOutward, field]
  · exact AffineFlow.rate_ofEndpoints_right (by norm_num) _ _
  · simp [reconstructedOutward, field]
  · exact AffineFlow.rate_ofEndpoints_right (by norm_num) _ _
  · cases mode <;> simp [reconstructedOutward, field, shared_outward_zero.1, shared_outward_zero.2]
  · cases mode <;> simp [reconstructedOutward, field, shared_outward_zero.1, shared_outward_zero.2]

theorem field_eq : field = routedJets.field := by
  unfold field Jets.field
  congr 1 <;> funext mode <;> cases mode <;>
    norm_num [AffineFlow.ofEndpoints, outward, Routed.lower_outward, Routed.upper_outward,
      Routed.lowerExpected, Routed.upperExpected, routedJets]

/-- The mask and both traces come from one unique forced solution with full
openings. The two incident cells are connected by the very edge with zero flux. -/
theorem solved_face :
    Routed.certificate.mask.Admissible ∧
    (∃! u : Routed.certificate.mask.Active → ℝ, Routed.certificate.mask.graph.Solution u) ∧
    Routed.certificate.mask.graph.Solution Routed.certificate.potential ∧
    Routed.certificate.mask.graph.neighbor Routed.lower .zMax = some Routed.upper ∧
    Routed.certificate.potential Routed.lower = Routed.certificate.potential Routed.upper :=
  ⟨Routed.admissible, Routed.forced, Routed.solved, Routed.shared, Routed.shared_zero⟩

theorem on_face (path : Trace field) (start : path.z 0 = 0) :
    ∀ t ∈ Icc 0 path.stop, path.z t = 0 := path.on_face start

theorem lateral_clearance (path : Trace field) (startX : path.x 0 = 0) (startY : path.y 0 = 0)
    (slab : ∀ t ∈ Icc 0 path.stop, path.x t ≤ 1 / 8) :
    ∀ t ∈ Icc 0 path.stop, path.y t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  revert path
  rw [field_eq]
  exact routed_lateral_clearance

/-- One actual global solution has a relaxed hit at the exact closed endpoint,
omits every named hit by the same deadline, and has a strictly early named miss. -/
theorem firstGate_attainment :
    (∃ path : Trace field, path.Hits routedProblem ∧ path.stop = routedProblem.deadline ∧
      path.y path.stop = routedProblem.gateLo ∧ ∀ t, path.weight t = 1 / 2) ∧
    (∀ path : Trace field, path.Named → ¬ path.Hits routedProblem) ∧
    (∃ path : Trace field, path.Named ∧ path.FirstFinish routedProblem ∧
      path.stop < routedProblem.deadline ∧ path.y path.stop < routedProblem.gateLo) := by
  rw [field_eq]
  exact ⟨routed_relaxed_hit, fun _ named ↦ routed_no_named_hit named, routed_named_finish_below_gate⟩

end
end Navier.SwappedFace.RoutedGlobal
