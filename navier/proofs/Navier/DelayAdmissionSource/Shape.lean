import Navier.DelayAdmissionSource.Funs
import Navier.StateAdmissionSource.Shape

open Aeneas Aeneas.Std Result
open NavierDelayAdmissionSource

namespace Navier.DelayAdmissionShape

variable [NavierSource.PublicTypes] [NavierStateAdmissionSource.MeasuredOperations]
variable [ProposalOperations]

omit [ProposalOperations] in
theorem check_state_shared (model : periodic.PeriodicTransport) (initial : F64)
    (tolerance : hybrid.MassTolerance) (state : hybrid.State)
    (occurrence : hybrid.Occurrence) :
    hybrid.Simulation.check_state model initial tolerance state occurrence =
      NavierStateAdmissionSource.hybrid.Simulation.check_state
        model initial tolerance state occurrence := by
  rfl

/-- The returned candidate is the proposed state checked by the actual guard. -/
theorem build_returned (builder : hybrid.delay.DelayBuilder) (source candidate : hybrid.State)
    (acceptance : hybrid.Acceptance)
    (actual : hybrid.delay.DelayBuilder.build builder source = .ok (.Ok (candidate, acceptance))) :
    hybrid.delay.DelayBuilder.propose_state builder source = .ok (.Ok candidate) ∧
      hybrid.Simulation.check_state builder.model builder.initial_inventory builder.tolerance
        candidate (.Delay source.time builder.interval.target_time) = .ok (.Ok acceptance) := by
  cases proposed : hybrid.delay.DelayBuilder.propose_state builder source with
  | fail error => simp! [hybrid.delay.DelayBuilder.build, proposed] at actual
  | div => simp! [hybrid.delay.DelayBuilder.build, proposed] at actual
  | ok result =>
    cases result with
    | Err error => simp! [hybrid.delay.DelayBuilder.build, proposed] at actual
    | Ok state =>
      cases checked : hybrid.Simulation.check_state builder.model builder.initial_inventory
          builder.tolerance state (.Delay source.time builder.interval.target_time) with
      | fail error =>
        simp! [hybrid.delay.DelayBuilder.build, proposed,
          hybrid.interval.DelayInterval.impl.target_time, checked] at actual
      | div =>
        simp! [hybrid.delay.DelayBuilder.build, proposed,
          hybrid.interval.DelayInterval.impl.target_time, checked] at actual
      | ok result =>
        cases result with
        | Err error =>
          simp! [hybrid.delay.DelayBuilder.build, proposed,
            hybrid.interval.DelayInterval.impl.target_time, checked] at actual
        | Ok report =>
          simp! [hybrid.delay.DelayBuilder.build, proposed,
            hybrid.interval.DelayInterval.impl.target_time, checked] at actual
          obtain ⟨rfl, rfl⟩ := actual
          exact ⟨rfl, checked⟩

/-- Shape does not depend on numerical evolution or measured acceptance soundness. -/
theorem successful_build_shape (builder : hybrid.delay.DelayBuilder)
    (source candidate : hybrid.State) (acceptance : hybrid.Acceptance)
    (actual : hybrid.delay.DelayBuilder.build builder source = .ok (.Ok (candidate, acceptance))) :
    candidate.dissolved.val.length = builder.model.cells.val := by
  obtain ⟨_, checked⟩ := build_returned builder source candidate acceptance actual
  rw [check_state_shared] at checked
  exact Navier.StateAdmissionShape.successful_check_state_shape
    builder.model builder.initial_inventory builder.tolerance candidate
    (.Delay source.time builder.interval.target_time) acceptance checked

end Navier.DelayAdmissionShape

/-- info: 'Navier.DelayAdmissionShape.check_state_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DelayAdmissionShape.check_state_shared
/-- info: 'Navier.DelayAdmissionShape.build_returned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DelayAdmissionShape.build_returned
/-- info: 'Navier.DelayAdmissionShape.successful_build_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DelayAdmissionShape.successful_build_shape
