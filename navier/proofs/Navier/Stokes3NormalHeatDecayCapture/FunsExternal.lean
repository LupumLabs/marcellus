import Navier.Stokes3NormalHeatDecayCapture.Types

open Aeneas Aeneas.Std Result

namespace NavierStokes3NormalHeatDecayCapture

@[rust_fun "core::convert::num::{core::convert::From<i128, u64>}::from"]
abbrev I128.Insts.CoreConvertFromU64.from (x : Std.U64) : Result Std.I128 :=
  ok (UScalar.hcast .I128 x)

theorem from_u64_spec (x : Std.U64) :
    I128.Insts.CoreConvertFromU64.from x ⦃ y => y.val = x.val ⦄ := by
  apply UScalar.hcast_inBounds_spec
  have bound := x.hmax
  change x.val < 18446744073709551616 at bound
  rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
  omega

end NavierStokes3NormalHeatDecayCapture

/-- info: 'NavierStokes3NormalHeatDecayCapture.from_u64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.from_u64_spec
