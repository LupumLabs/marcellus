import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCheck
import Mathlib.Data.Fin.VecNotation

/-! # A one-sided check of the integer equations

The three-site example has one exact round maximum. The second observation
is its reflection in the line of marks. It passes the sign, orientation and
distance checks but does not satisfy the second set of moment equations.
Both tests below run in the kernel.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependTrial

open DependCheck
set_option autoImplicit false

def exampleData : Data 3 where
  p := ![(-126,-168), (126,-168), (0,-600)]
  q := ![-12862500, -12862500, 168000000]
  k := 0
  l := 1
  x := (0,0)
  y := (0,-336)
  r := ![210,210,600]
  s := ![210,210,264]

theorem first_round :
    distances exampleData.p exampleData.x exampleData.r ∧
    distances exampleData.p exampleData.y exampleData.s ∧
    equations exampleData.p exampleData.q exampleData.x exampleData.r := by
  decide +kernel

theorem reject :
    ¬equations exampleData.p exampleData.q exampleData.y exampleData.s ∧
    check exampleData = false := by
  decide +kernel

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependTrial
