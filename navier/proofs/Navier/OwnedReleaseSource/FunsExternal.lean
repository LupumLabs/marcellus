import Navier.OwnedReleaseSource.Types
import Navier.Source.Funs
import Navier.ReleaseCallerSource.Funs
import Navier.AuditedSource.Funs

/-! These callees are existing generated definitions, with their native effect parameters. -/

namespace NavierOwnedReleaseSource

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
  [NavierSource.ProgramOperations] [NavierReleaseCallerSource.Operations]

abbrev hybrid.audit.PreparedAuditedRelease.commit :=
  NavierAuditedSource.hybrid.audit.PreparedAuditedRelease.commit

abbrev hybrid.audit.Simulation.prepare_release_audited :=
  NavierReleaseCallerSource.hybrid.audit.Simulation.prepare_release_audited

abbrev hybrid.program.Program.execute {T : Type} :=
  NavierSource.hybrid.program.Program.execute (T0 := T)

end NavierOwnedReleaseSource
