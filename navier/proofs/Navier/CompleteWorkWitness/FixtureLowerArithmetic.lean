import Navier.CompleteWorkWitness.FixtureArithmetic

/-! A symbolic minorant carrier keeps the closed regression opaque while
source field identities are composed. This is an equality, not another checker. -/
namespace Navier.CompleteWorkWitness.FixtureLowerArithmetic
open Navier.Semantics
set_option autoImplicit false

def lowerFormula (a e : ℤ) (K : ℕ) : ℕ :=
  (-(2*(FixtureArithmetic.h:ℤ)*a+(K:ℤ)*e)).toNat*K*3

theorem lower_unfold : FixtureArithmetic.lower=
    lowerFormula FixtureArithmetic.action FixtureArithmetic.strain (FreeSurfaceTriadScaling.tensorDen 1 8) := rfl

end Navier.CompleteWorkWitness.FixtureLowerArithmetic
