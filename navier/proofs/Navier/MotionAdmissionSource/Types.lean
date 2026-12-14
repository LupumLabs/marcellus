-- Candidate exact owner join of the frozen actual motion emission.
import Navier.EpisodeProducerSource.Types

namespace NavierMotionAdmissionSource

abbrev binary64.Nonnegative := NavierEpisodeProducerSource.binary64.Nonnegative
namespace binary64.Nonnegative
export NavierEpisodeProducerSource.binary64.Nonnegative (mk)
end binary64.Nonnegative

abbrev binary64.InvalidWord := NavierEpisodeProducerSource.binary64.InvalidWord
namespace binary64.InvalidWord
export NavierEpisodeProducerSource.binary64.InvalidWord (Nonfinite Negative)
end binary64.InvalidWord

abbrev binary64.Finite := NavierEpisodeProducerSource.binary64.Finite
namespace binary64.Finite
export NavierEpisodeProducerSource.binary64.Finite (mk)
end binary64.Finite

abbrev reference.history.HistoryQuantity := NavierEpisodeProducerSource.reference.history.HistoryQuantity
namespace reference.history.HistoryQuantity
export NavierEpisodeProducerSource.reference.history.HistoryQuantity (FieldAmount Position ElapsedTime Circumference CarrierVelocity PacketStock SourcePosition CandidatePosition)
end reference.history.HistoryQuantity

abbrev reference.history.HistoryError := NavierEpisodeProducerSource.reference.history.HistoryError
namespace reference.history.HistoryError
export NavierEpisodeProducerSource.reference.history.HistoryError (Nonfinite Negative ZeroCircumference OutsideCircle CellCount Capacity)
end reference.history.HistoryError

abbrev reference.Register := NavierEpisodeProducerSource.reference.Register
namespace reference.Register
export NavierEpisodeProducerSource.reference.Register (mk)
end reference.Register

abbrev reference.NonZeroRegister := NavierEpisodeProducerSource.reference.NonZeroRegister

abbrev reference.history.CircleMotion := NavierEpisodeProducerSource.reference.history.CircleMotion
namespace reference.history.CircleMotion
export NavierEpisodeProducerSource.reference.history.CircleMotion (mk)
end reference.history.CircleMotion

abbrev reference.BitPosition := NavierEpisodeProducerSource.reference.BitPosition
namespace reference.BitPosition
export NavierEpisodeProducerSource.reference.BitPosition (mk)
end reference.BitPosition

end NavierMotionAdmissionSource
