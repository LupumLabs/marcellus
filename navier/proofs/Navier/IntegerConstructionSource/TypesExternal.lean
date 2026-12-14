import Navier.BigIntSource.Types

/-! Parsing is retained only as an uninterpreted dictionary carrier. -/

namespace NavierIntegerConstructionSource

class LibraryTypes where
  ParseError : Type

abbrev num_bigint.ParseBigIntError [types : LibraryTypes] := types.ParseError

end NavierIntegerConstructionSource
