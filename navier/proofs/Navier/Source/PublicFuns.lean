import Navier.Source.FunsExternal
import Vav.Funs

/-! Native operations remain explicit parameters, including failure and divergence. -/

namespace NavierSource

open Aeneas Aeneas.Std Result

class PublicOperations [PublicTypes] where
  duration : F64 → F64 → Result F64
  build : hybrid.delay.DelayBuilder → hybrid.State →
    Result (core.result.Result (hybrid.State × hybrid.Acceptance) hybrid.HybridError)

variable [PublicTypes] [operations : PublicOperations]

def hybrid.interval.duration_between := operations.duration

def hybrid.delay.DelayBuilder.build := operations.build

/-- Capacity is unrepresented; reservation decisions retain native failure and divergence. -/
class ProgramOperations where
  reserve : {T : Type} → alloc.vec.Vec T → Usize →
    Result (core.result.Result Unit alloc.collections.TryReserveError)

def alloc.vec.Vec.try_reserve_exact {T : Type} (_A : Type)
    [ops : ProgramOperations]
    (values : alloc.vec.Vec T) (additional : Aeneas.Std.Usize) := do
  let decision ← ops.reserve values additional
  ok (decision, values)

def alloc.vec.Vec.is_empty {T : Type} (_A : Type) (values : alloc.vec.Vec T) :
    Aeneas.Std.Result Bool := .ok values.val.isEmpty

end NavierSource

abbrev vav.assignment.Quotation.declaration := vav_core.assignment.Quotation.declaration
abbrev vav.assignment.Declaration.parameters := vav_core.assignment.Declaration.impl.parameters
abbrev vav.record.continuation.Continuation.apply {W : Type} :=
  vav_core.record.continuation.Continuation.apply (W := W)
abbrev vav.record.Program.assignment := vav_core.record.Program.impl.assignment
abbrev vav.record.Program.bind {W : Type} := vav_core.record.Program.bind (W := W)
