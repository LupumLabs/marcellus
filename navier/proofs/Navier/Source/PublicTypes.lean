import Navier.Source.TypesExternal
import Kripke.Types
import Vav.Types

/-! Shared generated owners and the parameterized native transform plans. -/

namespace NavierSource

class PublicTypes where
  TransformPlans : Type

abbrev periodic.TransformPlans [types : PublicTypes] := types.TransformPlans

end NavierSource

abbrev vav.assignment.Declaration := vav_core.assignment.Declaration
abbrev vav.assignment.Quotation := vav_core.assignment.Quotation
abbrev vav.record.continuation.Continuation := vav_core.record.continuation.Continuation
abbrev vav.record.Record (W : Type) := vav_core.record.Record W
abbrev vav.record.Program := vav_core.record.Program
abbrev vav.record.Error := vav_core.record.Error

@[match_pattern] abbrev vav.record.Error.Arity := vav_core.record.Error.Arity
@[match_pattern] abbrev vav.record.Error.Scope := vav_core.record.Error.Scope
@[match_pattern] abbrev vav.record.Error.Overflow := vav_core.record.Error.Overflow
@[match_pattern] abbrev vav.record.Error.Nodes := vav_core.record.Error.Nodes
@[match_pattern] abbrev vav.record.Error.Depth := vav_core.record.Error.Depth
@[match_pattern] abbrev vav.record.Error.Captures := vav_core.record.Error.Captures
