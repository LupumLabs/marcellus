import Navier.Stokes3ReferenceTableCapture.Math

namespace Navier.Stokes3ReferenceTableCapture.Retained

set_option autoImplicit false

theorem small (n k : Nat) (upper : n<2^(120+k)) : n/2^k<2^120 := by
  apply (Nat.div_lt_iff_lt_mul (x:=n) (k:=2^k) (y:=2^120) (by positivity : 0<2^k)).mpr
  simpa only [pow_add] using upper

end Navier.Stokes3ReferenceTableCapture.Retained
