import Navier.EpisodeProducerSource.Types
import Navier.Source.PublicFuns

/-! Native evolution and duration conversion retain their existing effect parameters. -/

namespace NavierEpisodeProducerSource

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

abbrev hybrid.interval.duration_between := NavierSource.hybrid.interval.duration_between
abbrev hybrid.delay.DelayBuilder.build := NavierSource.hybrid.delay.DelayBuilder.build

end NavierEpisodeProducerSource
