import Navier.RadauEndpointTermsCapture.Types
import Navier.Source.FunsExternal
import OptionModel

open Aeneas Aeneas.Std Result

namespace NavierRadauEndpointTermsCapture

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

/-- The immutable whole-vector slice retains precisely the existing elements. -/
def alloc.vec.Vec.as_slice {T : Type} (_allocator : Type) (v : alloc.vec.Vec T) :
    Result (Slice T) := ok (_root_.Aeneas.Std.alloc.vec.Vec.deref v)

end NavierRadauEndpointTermsCapture
