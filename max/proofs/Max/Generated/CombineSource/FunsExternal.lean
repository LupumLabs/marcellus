import Max.Generated.CombineSource.Types
import Max.Generated.SignedUpdateSource
import Max.Generated.WideRoundSource

/-! Connect the captured channel fold to the independently captured limb kernels. -/

namespace MaxCombineSource

abbrev sum.add_value_bits := MaxSignedUpdateSource.sum.add_value_bits
abbrev sum.add_signed_words := MaxSignedUpdateSource.sum.add_signed_words
abbrev sum.round_bits := MaxWideRoundSource.sum.round_bits

end MaxCombineSource
