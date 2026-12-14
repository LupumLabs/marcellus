import Navier.MomentumVorticitySource.Types
import Navier.Source.FunsExternal

open Aeneas Aeneas.Std Result

namespace NavierMomentumVorticitySource

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

/-- The shared vector slice preserves every stored element in its original order. -/
def alloc.vec.Vec.as_slice {T : Type} (_allocator : Type) (v : alloc.vec.Vec T) :
    Result (Slice T) := ok (_root_.Aeneas.Std.alloc.vec.Vec.deref v)

end NavierMomentumVorticitySource
