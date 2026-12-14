import Navier.Source.Types
import Kripke.Types

/-! The release and delay boundaries share the same physical state. -/

namespace NavierReleaseSource

abbrev F64 := NavierSource.F64

abbrev hybrid.Particle := NavierSource.hybrid.Particle
abbrev hybrid.State := NavierSource.hybrid.State
abbrev hybrid.Occurrence := NavierSource.hybrid.Occurrence
@[match_pattern] abbrev hybrid.Occurrence.Delay := NavierSource.hybrid.Occurrence.Delay
@[match_pattern] abbrev hybrid.Occurrence.Release := NavierSource.hybrid.Occurrence.Release
abbrev hybrid.Acceptance := NavierSource.hybrid.Acceptance

end NavierReleaseSource
