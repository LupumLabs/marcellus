import Aeneas
import Navier.Source.TypesExternal

/-! External storage at a cancellation observation. These aliases are a value
model, without an allocator, atomic-memory or concurrent-history theorem. -/

abbrev core.sync.atomic.private.Align1 (T : Type) := T
abbrev core.sync.atomic.Atomic (T : Type) (_Storage : Type) := T
abbrev alloc.sync.Arc (T : Type) := T

namespace NavierChannel3SquaresSource

abbrev F64 := NavierSource.F64

end NavierChannel3SquaresSource
