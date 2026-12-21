import Mathlib.Data.Int.Basic

/-! # Signed launch data shared by the two drift comparisons -/

namespace Navier.Shear.Nonlinear.Column.Challenger

set_option autoImplicit false

/-- The signed representatives (j,l,a) of the 61 conjugate pairs.
Their amplitudes have denominator 10⁸ in the unit polarization. -/
def pairs : List (ℤ × ℤ × ℤ) := [
  (0,2,392807), (0,4,8484), (0,6,1654), (0,8,-17),
  (1,-6,1286), (1,-4,-85614), (1,-2,11909465), (1,0,-170901875),
  (1,2,-34230430), (1,4,-132087), (1,6,-798), (2,-6,-217),
  (2,-4,-18493), (2,-2,2461816), (2,0,52913125), (2,2,23645800),
  (2,4,-82388), (2,6,-1275), (3,-6,-230), (3,-4,17125),
  (3,-2,289972), (3,0,-6780618), (3,2,-7806032), (3,4,274245),
  (3,6,1568), (3,8,-12), (4,-6,79), (4,-4,4850),
  (4,-2,-76980), (4,0,704898), (4,2,1881896), (4,4,-235038),
  (4,6,344), (4,8,18), (5,-6,44), (5,-4,-895),
  (5,-2,-7730), (5,0,-80467), (5,2,-391422), (5,4,123018),
  (5,6,-1851), (5,8,-12), (6,-4,-308), (6,-2,878),
  (6,0,9055), (6,2,73693), (6,4,-48241), (6,6,1881),
  (7,-4,19), (7,-2,160), (7,0,-762), (7,2,-12857),
  (7,4,15534), (7,6,-1202), (7,8,13), (8,-2,-20),
  (8,0,32), (8,2,2130), (8,4,-4329), (8,6,583),
  (8,8,-13)]

def second (v : List (ℤ × ℤ × ℤ)) (k : ℤ × ℤ × ℤ → ℤ) :=
  (v.map (fun e => (e.2.2 * k e)^2)).sum

theorem moments :
    pairs.length = 61 ∧
    second pairs (fun _ => 1) = 33997531320670501 ∧
    second pairs Prod.fst = 45014898918658875 ∧
    second pairs (fun e => e.2.1) = 7777371921943528 := by
  decide +kernel

/-- Horizontal shell masses in units of 10⁻¹⁶. -/
def shell (j : ℕ) : ℕ :=
  (second (pairs.filter (fun e => e.1 == (j:ℤ))) (fun _ => 1)).toNat

end Navier.Shear.Nonlinear.Column.Challenger

/-- info: 'Navier.Shear.Nonlinear.Column.Challenger.moments' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Challenger.moments
