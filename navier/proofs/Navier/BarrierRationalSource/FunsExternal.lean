import Navier.BarrierRationalSource.Types

/-! External calls retain failure and divergence; no integer laws are assumed. -/

namespace NavierBarrierRationalSource

open Aeneas Aeneas.Std Result

class Operations [IntegerTypes] where
  ordering_eq : Ordering → Ordering → Result Bool
  ordering_reverse : Ordering → Result Ordering
  add : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  rem : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  div : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  is_one : num_bigint.bigint.BigInt → Result Bool
  set_one : num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  one : Result num_bigint.bigint.BigInt
  mul : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  is_zero : num_bigint.bigint.BigInt → Result Bool
  zero : Result num_bigint.bigint.BigInt
  eq : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result Bool
  sub : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  parse : Str → Std.U32 → Result (core.result.Result num_bigint.bigint.BigInt num_bigint.ParseBigIntError)
  from_i64 : Std.I64 → Result num_bigint.bigint.BigInt
  clone : num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  partial_cmp : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result (Option Ordering)
  cmp : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result Ordering
  is_odd : num_bigint.bigint.BigInt → Result Bool
  is_even : num_bigint.bigint.BigInt → Result Bool
  is_multiple_of : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result Bool
  lcm : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  gcd : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  div_mod_floor : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result (num_bigint.bigint.BigInt × num_bigint.bigint.BigInt)
  mod_floor : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  div_floor : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result num_bigint.bigint.BigInt
  div_rem : num_bigint.bigint.BigInt → num_bigint.bigint.BigInt → Result (num_bigint.bigint.BigInt × num_bigint.bigint.BigInt)
  bits : num_bigint.bigint.BigInt → Result Std.U64
  default_div_mod_floor {Self : Type} {Clause0_Clause0_FromStrRadixErr : Type} (IntegerInst : num_integer.Integer Self Clause0_Clause0_FromStrRadixErr) : Self → Self → Result (Self × Self)
  default_set_one {Self : Type} (OneInst : num_traits.identities.One Self) : Self → Result Self
  default_is_one {Self : Type} (OneInst : num_traits.identities.One Self) (corecmpPartialEqInst : core.cmp.PartialEq Self Self) : Self → Result Bool

/-- The pinned translator passes the dictionary to the library's default method. -/
@[trait_default]
abbrev core.cmp.PartialOrd.lt.default {Self Rhs : Type}
    (inst : Aeneas.Std.core.cmp.PartialOrd Self Rhs) :=
  Aeneas.Std.core.cmp.PartialOrd.lt.default inst.partial_cmp

variable [IntegerTypes] [operations : Operations]

abbrev core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq := @Operations.ordering_eq _ operations
abbrev core.cmp.Ordering.reverse := @Operations.ordering_reverse _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithAddBigIntBigInt.add := @Operations.add _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithRemBigIntBigInt.rem := @Operations.rem _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithDivBigIntBigInt.div := @Operations.div _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesOne.is_one := @Operations.is_one _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesOne.set_one := @Operations.set_one _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesOne.one := @Operations.one _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithMulBigIntBigInt.mul := @Operations.mul _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesZero.is_zero := @Operations.is_zero _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesZero.zero := @Operations.zero _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCmpPartialEqBigInt.eq := @Operations.eq _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreOpsArithSubBigIntBigInt.sub := @Operations.sub _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_traitsNumParseBigIntError.from_str_radix := @Operations.parse _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreConvertFromI64.from := @Operations.from_i64 _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCloneClone.clone := @Operations.clone _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCmpPartialOrdBigInt.partial_cmp := @Operations.partial_cmp _ operations
abbrev num_bigint.bigint.BigInt.Insts.CoreCmpOrd.cmp := @Operations.cmp _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.is_odd := @Operations.is_odd _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.is_even := @Operations.is_even _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.is_multiple_of := @Operations.is_multiple_of _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.lcm := @Operations.lcm _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.gcd := @Operations.gcd _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.div_mod_floor := @Operations.div_mod_floor _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.mod_floor := @Operations.mod_floor _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.div_floor := @Operations.div_floor _ operations
abbrev num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError.div_rem := @Operations.div_rem _ operations
abbrev num_bigint.bigint.BigInt.bits := @Operations.bits _ operations
abbrev num_integer.Integer.div_mod_floor.default := @Operations.default_div_mod_floor _ operations
abbrev num_traits.identities.One.set_one.default := @Operations.default_set_one _ operations
abbrev num_traits.identities.One.is_one.default := @Operations.default_is_one _ operations

end NavierBarrierRationalSource
