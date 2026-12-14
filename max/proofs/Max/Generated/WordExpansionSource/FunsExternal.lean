import Max.Generated.WordExpansionSource.Types
import Max.Generated.SignedUpdateSource
import Max.Generated.WideRoundSource

/-! Link the opaque calls to their independently captured Rust bodies. -/

namespace MaxWordExpansionSource

abbrev sum.add_value_bits := MaxSignedUpdateSource.sum.add_value_bits
abbrev sum.round_bits := MaxWideRoundSource.sum.round_bits

end MaxWordExpansionSource
