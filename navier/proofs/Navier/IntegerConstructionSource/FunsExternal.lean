import Navier.IntegerConstructionSource.Types

/-! Unused dictionary operations may return any Result, including .fail and .div. -/

namespace NavierIntegerConstructionSource

open Aeneas Aeneas.Std Result

class Operations [LibraryTypes] where
  add : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  rem : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  div : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  mul : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  is_zero : num_bigint.bigint.BigInt → Result Bool
  zero : Result num_bigint.bigint.BigInt
  eq : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result Bool
  sub : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  parse : Str → Std.U32 → Result (core.result.Result num_bigint.bigint.BigInt num_bigint.ParseBigIntError)
  clone : num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  partial_cmp : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result (Option Ordering)
  cmp : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result Ordering
  is_odd : num_bigint.bigint.BigInt → Result Bool
  is_even : num_bigint.bigint.BigInt → Result Bool
  is_multiple_of : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result Bool
  lcm : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  gcd : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  mod_floor : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  div_floor : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  div_rem : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result (num_bigint.bigint.BigInt × num_bigint.bigint.BigInt)

variable [LibraryTypes] [operations : Operations]

abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithAddBigIntBigInt.add := @Operations.add _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithRemBigIntBigInt.rem := @Operations.rem _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithDivBigIntBigInt.div := @Operations.div _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithMulBigIntBigInt.mul := @Operations.mul _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesZero.is_zero := @Operations.is_zero _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesZero.zero := @Operations.zero _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCmpPartialEqBigInt.eq := @Operations.eq _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithSubBigIntBigInt.sub := @Operations.sub _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsNumParseBigIntError.from_str_radix := @Operations.parse _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCloneClone.clone := @Operations.clone _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCmpPartialOrdBigInt.partial_cmp := @Operations.partial_cmp _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCmpOrd.cmp := @Operations.cmp _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.is_odd := @Operations.is_odd _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.is_even := @Operations.is_even _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.is_multiple_of := @Operations.is_multiple_of _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.lcm := @Operations.lcm _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.gcd := @Operations.gcd _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.mod_floor := @Operations.mod_floor _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.div_floor := @Operations.div_floor _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.div_rem := @Operations.div_rem _ operations

end NavierIntegerConstructionSource
