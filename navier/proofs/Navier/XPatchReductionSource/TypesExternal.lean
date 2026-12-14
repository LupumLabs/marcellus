import Aeneas

namespace NavierXPatchReductionSource.cartesian.stokes3

/-- `none` represents an absent cancellation handle. A present handle supplies
one recorded observation per charge. The trace is external to the Rust value. -/
structure Stokes3Budget where
  remaining : Aeneas.Std.U64
  observations : Option (List Bool)

end NavierXPatchReductionSource.cartesian.stokes3
