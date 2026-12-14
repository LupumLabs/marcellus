import Navier.EvolutionSource.Types
import Navier.Source.Funs
import Navier.EndpointCallerSource.Funs
import Navier.ReleaseCallerSource.Funs

/-! Allocation decisions and both audited calls retain their established boundaries. -/

namespace NavierEvolutionSource

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
  [NavierSource.ProgramOperations] [NavierReleaseCallerSource.Operations]

abbrev alloc.vec.Vec.try_reserve_exact {T : Type} :=
  NavierSource.alloc.vec.Vec.try_reserve_exact (T := T)

abbrev hybrid.Simulation.advance_until_audited :=
  NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited

abbrev hybrid.audit.Simulation.release_audited :=
  NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited

end NavierEvolutionSource
