import Aeneas

/-! Uninterpreted dependency carriers, supplied by each correspondence theorem. -/

namespace NavierBarrierRationalSource

class IntegerTypes where
  Integer : Type
  ParseError : Type

abbrev num_bigint.bigint.BigInt [types : IntegerTypes] := types.Integer
abbrev num_bigint.ParseBigIntError [types : IntegerTypes] := types.ParseError

end NavierBarrierRationalSource
