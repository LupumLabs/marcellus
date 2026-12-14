import Navier.Stokes3RowFrequencyCapture.Types
import Navier.Stokes3NormalHeatDecayCapture.FunsExternal

open Aeneas Aeneas.Std Result WP

namespace NavierStokes3RowFrequencyCapture

/-- This template's `From<u64> for i128` entry has the same signature as the
pinned widening used in the bin-decay proof. -/
abbrev I128.Insts.CoreConvertFromU64.from (x : Std.U64) : Result Std.I128 :=
  NavierStokes3NormalHeatDecayCapture.I128.Insts.CoreConvertFromU64.from x

theorem from_u64_spec (x : Std.U64) :
    I128.Insts.CoreConvertFromU64.from x ⦃ y => y.val = x.val ⦄ :=
  NavierStokes3NormalHeatDecayCapture.from_u64_spec x

end NavierStokes3RowFrequencyCapture

/-- info: 'NavierStokes3RowFrequencyCapture.from_u64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowFrequencyCapture.from_u64_spec
