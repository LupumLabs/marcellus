import Aeneas
import Navier.Source.TypesExternal

/-! Scoped value views for one external observation. No allocator, atomic-memory,
or fixed-flag whole-call semantics is asserted; Trace supplies independent polls. -/
namespace NavierFreeSurfaceResponseResidualSource

abbrev F64 := NavierSource.F64
abbrev core.sync.atomic.private.Align1 (T : Type) := T
abbrev core.sync.atomic.Atomic (T : Type) (_Storage : Type) := T
abbrev alloc.sync.Arc (T : Type) := T

end NavierFreeSurfaceResponseResidualSource
