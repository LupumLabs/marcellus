import Navier.Stokes3MixedAppendCapture.Types
import Navier.Stokes3RowFrequencyCapture.FunsExternal

open Aeneas Aeneas.Std Result WP

namespace NavierStokes3MixedAppendCapture

abbrev I128.Insts.CoreConvertFromU64.from (x : Std.U64) : Result Std.I128 :=
  NavierStokes3RowFrequencyCapture.I128.Insts.CoreConvertFromU64.from x

theorem from_u64_spec (x : Std.U64) :
    I128.Insts.CoreConvertFromU64.from x ⦃ y => y.val = x.val ⦄ :=
  NavierStokes3RowFrequencyCapture.from_u64_spec x

end NavierStokes3MixedAppendCapture

/-- info: 'NavierStokes3MixedAppendCapture.from_u64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.from_u64_spec
