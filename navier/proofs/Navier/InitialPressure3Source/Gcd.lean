import Navier.InitialPressure3Source.Library

/-! A finite success witness unfolds the actual emitted signed or unsigned
Euclid body. Neither a termination bound nor the resulting gcd is assumed.
-/

open Aeneas Aeneas.Std Result NavierInitialPressure3Source

namespace Navier.InitialPressure3Source.Gcd

open Library
open cartesian.stokes3.stress.patch

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

def signedBody (state : I128 × I128) :=
  initial_pressure.rational.gcd_loop.body state.1 state.2

def unsignedBody (state : U128 × U128) :=
  geometry.gcd_loop.body state.1 state.2

noncomputable def signedFinite (a b : I128) : Result I128 :=
  unroll signedBody 32 (a,b)

noncomputable def unsignedFinite (a b : U128) : Result U128 :=
  unroll unsignedBody 32 (a,b)

theorem signed_contact (a b : I128) (successful : ok? (signedFinite a b) = true) :
    initial_pressure.rational.gcd a b = signedFinite a b := by
  exact loop_eq_unroll_of_ok signedBody 32 (a,b) successful

theorem unsigned_contact (a b : U128) (successful : ok? (unsignedFinite a b) = true) :
    geometry.gcd a b = unsignedFinite a b := by
  exact loop_eq_unroll_of_ok unsignedBody 32 (a,b) successful

theorem signed_control : initial_pressure.rational.gcd 121#i128 77#i128 = ok 11#i128 := by
  have finite : signedFinite 121#i128 77#i128 = ok 11#i128 := by
    with_unfolding_all rfl
  rw [signed_contact _ _ (by simp [finite, ok?]), finite]

theorem unsigned_control : geometry.gcd 58#u128 63#u128 = ok 1#u128 := by
  have finite : unsignedFinite 58#u128 63#u128 = ok 1#u128 := by
    with_unfolding_all rfl
  rw [unsigned_contact _ _ (by simp [finite, ok?]), finite]

end Navier.InitialPressure3Source.Gcd
