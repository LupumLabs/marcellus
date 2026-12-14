import Navier.Evolution.Run
import Navier.Evolution.Admission

/-! Returned executions inherit ordered reference evolutions and their actual report radii. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result
open NavierSource
open NavierEvolutionSource.hybrid.evolution

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]

noncomputable def radii (receipts : List Receipt) : NNReal := (receipts.map receiptRadius).sum

omit [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations] in
theorem radii_append (before after : List Receipt) : radii (before ++ after) = radii before + radii after := by
  simp [radii]

theorem Run.bounded {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec Request}
    {before : Cursor C} {returned : Returned} (history : Run cancel source before returned)
    (start : before.2.2.val.length ≤ source.val.length) :
    before.2.2.val.length + history.length ≤ source.val.length := by
  induction history with
  | stopped => simpa only [Run.length, Nat.add_zero] using start
  | @continued before middle returned actual rest ih =>
    obtain ⟨step⟩ := body_returned cancel source _ _ actual
    have inside := (indexed_member _ _ _ step.indexed).1
    have advanced := congrArg List.length step.published
    simp only [List.length_append, List.length_singleton] at advanced
    change before.2.2.val.length < source.val.length at inside
    have bound := ih (by omega)
    simp only [Run.length]
    omega

theorem Run.history {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec Request}
    {before : Cursor C} {returned : Returned} (history : Run cancel source before returned)
    (ring : Navier.Endpoint.Ring) (valid : ∀ request ∈ source.val, Admitted request)
    (matched : Navier.Endpoint.Operator.Matches before.1.simulation.model ring)
    (shape : Navier.Verification.AuditedEvolution.Shaped ring (owner before.1)) :
    ∃ evolution : Navier.Verification.AuditedEvolution.History ring (owner before.1) (owner returned.1),
      evolution.radius + radii before.2.2.val = radii returned.2.1.val := by
  induction history with
  | @stopped before returned actual =>
    obtain ⟨stop⟩ := body_returned cancel source _ _ actual
    cases stop with
    | idle termination ordinary => exact ⟨.nil _, by simp [Navier.Verification.AuditedEvolution.History.radius]⟩
    | refused request error target credit indexed called charged =>
      obtain ⟨action, ⟨call⟩⟩ := apply_history ring { before.1 with fuel := credit } target request (.Err error)
        (valid request (indexed_member _ _ _ indexed).2) shape called
      exact ⟨.cons call (.nil _), by simp [Navier.Verification.AuditedEvolution.History.radius, decisionRadius]⟩
  | @continued before middle returned actual rest ih =>
    obtain ⟨step⟩ := body_returned cancel source _ _ actual
    obtain ⟨action, ⟨call⟩⟩ := apply_history ring { before.1 with fuel := step.credit } middle.1 step.request (.Ok step.receipt)
      (valid step.request (indexed_member _ _ _ step.indexed).2) shape step.called
    obtain ⟨model, shaped, _⟩ := call.evidence matched shape
    change middle.1.simulation.model = before.1.simulation.model at model
    obtain ⟨tail, radius⟩ := ih (by simpa only [model] using matched) shaped
    refine ⟨.cons call tail, ?_⟩
    rw [step.published, radii_append] at radius
    simp only [Navier.Verification.AuditedEvolution.History.radius, decisionRadius]
    simpa [radii, add_comm, add_left_comm, add_assoc] using radius

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.radii_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.radii_append

/-- info: 'Navier.SourceProofs.Evolution.Run.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Run.bounded

/-- info: 'Navier.SourceProofs.Evolution.Run.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Run.history
