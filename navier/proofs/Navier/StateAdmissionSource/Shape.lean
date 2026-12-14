import Navier.StateAdmissionSource.Funs

open Aeneas Aeneas.Std Result
open NavierStateAdmissionSource

namespace Navier.StateAdmissionShape

variable [NavierSource.PublicTypes] [MeasuredOperations]

/-- A length mismatch returns the original typed error before measured assessment. -/
theorem mismatched_shape_refused
    (model : periodic.PeriodicTransport) (initial : F64)
    (tolerance : hybrid.MassTolerance) (state : hybrid.State)
    (occurrence : hybrid.Occurrence)
    (mismatch : state.dissolved.val.length ≠ model.cells.val) :
    hybrid.Simulation.check_state model initial tolerance state occurrence =
      .ok (.Err (.Numerical (.Shape model.cells (alloc.vec.Vec.len state.dissolved)))) := by
  simp [hybrid.Simulation.check_state, periodic.PeriodicTransport.impl.cells, mismatch,
    hybrid.HybridError.Insts.CoreConvertFromNumericalError.from]

/-- With matching shape, the generated guard delegates to the actual measured call. -/
theorem matching_shape_delegates
    (model : periodic.PeriodicTransport) (initial : F64)
    (tolerance : hybrid.MassTolerance) (state : hybrid.State)
    (occurrence : hybrid.Occurrence)
    (shape : state.dissolved.val.length = model.cells.val) :
    hybrid.Simulation.check_state model initial tolerance state occurrence =
      hybrid.Simulation.assess_state_values initial tolerance state occurrence := by
  have same : alloc.vec.Vec.len state.dissolved = model.cells := by
    apply UScalar.eq_of_val_eq
    rw [alloc.vec.Vec.len_val]
    exact shape
  simp [hybrid.Simulation.check_state, periodic.PeriodicTransport.impl.cells, same]

/-- Every successful actual admission supplies exact state and model length equality. -/
theorem successful_check_state_shape
    (model : periodic.PeriodicTransport) (initial : F64)
    (tolerance : hybrid.MassTolerance) (state : hybrid.State)
    (occurrence : hybrid.Occurrence) (acceptance : hybrid.Acceptance)
    (called : hybrid.Simulation.check_state model initial tolerance state occurrence =
      .ok (.Ok acceptance)) :
    state.dissolved.val.length = model.cells.val := by
  by_contra mismatch
  rw [mismatched_shape_refused model initial tolerance state occurrence mismatch] at called
  cases called

end Navier.StateAdmissionShape

/-- info: 'Navier.StateAdmissionShape.mismatched_shape_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StateAdmissionShape.mismatched_shape_refused
/-- info: 'Navier.StateAdmissionShape.matching_shape_delegates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StateAdmissionShape.matching_shape_delegates
/-- info: 'Navier.StateAdmissionShape.successful_check_state_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StateAdmissionShape.successful_check_state_shape
