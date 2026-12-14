import Max.Generated.AccumulatorSource.Types
import Max.Generated.AccumulatorSource.Reserve
import Max.Generated.CompactUpdateSource.Funs
import Max.Generated.SignedUpdateSource
import Max.Generated.WideMagnitudeSource
import Max.Generated.WideRoundSource

open Aeneas Aeneas.Std Result

namespace MaxAccumulatorSource

def sum.add_compact := MaxCompactUpdateSource.sum.add_compact
def sum.add_value_bits := MaxSignedUpdateSource.sum.add_value_bits
def sum.replay_promotion_bits := MaxSignedUpdateSource.sum.replay_promotion_bits
def sum.round_bits := MaxWideRoundSource.sum.round_bits
def sum.wide_exceeds := MaxWideMagnitudeSource.sum.wide_exceeds
def sum.compact.exceeds := MaxCompactSource.sum.compact.exceeds

end MaxAccumulatorSource
