import Navier.RhsCallerSource.Types
import Navier.Source.FunsExternal

/-! Native assembly retains explicit failure and divergence. -/

namespace NavierRhsCallerSource

open Aeneas Aeneas.Std Result

class Operations [NavierSource.PublicTypes] where
  assemble : Slice F64 → F64 → F64 → Result (alloc.vec.Vec F64)

variable [NavierSource.PublicTypes] [operations : Operations]

def periodic.assemble_rhs := operations.assemble
abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

end NavierRhsCallerSource
