import Navier.CenteredVorticitySource.Types
import Navier.MomentumVorticitySource.FunsExternal

namespace NavierCenteredVorticitySource

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits
abbrev alloc.vec.Vec.as_slice := @NavierMomentumVorticitySource.alloc.vec.Vec.as_slice

end NavierCenteredVorticitySource
