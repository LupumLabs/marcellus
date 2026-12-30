import Max.Hypotheses.PolyMax.Offplane.Split.Check
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar

/-! # One near positive label does not exclude an opposite maximum

There is exactly one positive site above the negative line and seven below.
The observations (0,0) and (1,0) are strict planar maxima of one physical
potential. Their planar Hessians are respectively −I and −145000 I.

Each rational parameter pair gives the half-angle tangents of the rays
from the two observations to that site. We solve the ten jet equations
and check both jets, injectivity, all source signs, and every strict side
directly. The field at infinity and dipole approximations suggested these
data. All ten labels here are finite ordinary charges at distinct sites.

This refutes opposite-side exclusion even under the one-near hypothesis.
It does not give two maxima, let alone three, on the one-near side.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitExample

open Offplane.Split Offplane.Split.Chart Offplane.Split.Derivatives Offplane.Split.Check
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

/-- Half-angle tangents with the upper pole at label two. -/
def params : Fin 10 → Point :=
  ![(-223/13037,-2111/8828),(-75/8032,-19109/15696),(-109/11666,-4529/3720),
    (-275/16076,-2047/8561),(-177/18953,-3633/2986),(-977/8330,-439/3742),
    (1191/1508,3141/3976),(-389/11588,-536/4205),(36/17173,12484/18691),
    (-1/1451728,-7469/3218)]

def site (i : Fin 10) : Point :=
  let (t,u) := params i
  let d := (u-t)*(1+t*u)
  ((1-t^2)*u/d,2*t*u/d)

def r (i : Fin 10) : ℚ :=
  let (t,u) := params i
  |(1+t^2)*u/((u-t)*(1+t*u))|

def s (i : Fin 10) : ℚ :=
  let (t,u) := params i
  |(1+u^2)*t/((u-t)*(1+t*u))|

abbrev Row := Fin 11 → ℚ
abbrev Table := Fin 10 → Row

/-- Gradient and the three Hessian entries at both points, per unit charge. -/
def column (i : Fin 10) : Fin 10 → ℚ :=
  let (x,y) := site i
  let a := r i
  let b := s i
  ![x/a^3,y/a^3,(3*x^2-a^2)/a^5,3*x*y/a^5,(3*y^2-a^2)/a^5,
    (x-1)/b^3,y/b^3,(3*(x-1)^2-b^2)/b^5,3*(x-1)*y/b^5,(3*y^2-b^2)/b^5]

def table : Table := fun row j =>
  if h : j.val < 10 then column ⟨j,h⟩ row else ![0,0,-1,0,-1,0,0,-145000,0,-145000] row

def step (A : Table) (i : Fin 10) : Table :=
  let pivot (j) := A i j / A i i.castSucc
  fun k j => if k = i then pivot j else A k j - A k i.castSucc * pivot j

def strength (i : Fin 10) := (List.finRange 10).foldl step table i 10

theorem checked : pair site strength 0 1 (0,0) (1,0) r s := by
  unfold pair test Lengths
  decide +kernel

theorem round :
    xx site strength (0,0) r = -1 ∧ xy site strength (0,0) r = 0 ∧
    yy site strength (0,0) r = -1 ∧ xx site strength (1,0) s = -145000 ∧
    xy site strength (1,0) s = 0 ∧ yy site strength (1,0) s = -145000 := by decide +kernel

theorem sides :
    0 < Chart.side (site 0) (site 1) (site 2) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → Chart.side (site 0) (site 1) (site j) < 0 := by
  decide +kernel

noncomputable section

def p := sites site
def q := charges strength
def e := transverse (site 0) (site 1)
def X := embed (0,0)
def Y := embed (1,0)

/-- Library certificate including local strictness and ambient regularity. -/
theorem both : SplitPair p q 0 1 normal e X Y := verify checked

theorem near : 0 < ⟪e, p 2 - p 0⟫ := by
  change 0 < ⟪transverse _ _, embed (site 2) - embed (site 0)⟫
  rw [orientation]
  exact_mod_cast sides.1

theorem far (j : Fin 10) (a : j ≠ 0) (b : j ≠ 1) (c : j ≠ 2) :
    ⟪e, p j - p 0⟫ < 0 := by
  change ⟪transverse _ _, embed (site j) - embed (site 0)⟫ < 0
  rw [orientation]
  exact_mod_cast sides.2 j a b c

/-- All the geometric and sign hypotheses of the actual one-near conjecture. -/
theorem single : RidgeFar.Single p q 0 1 2 normal e 0 where
  unit := both.unit
  level := both.level
  distinct := both.inj.ne both.distinct
  tangent := both.tangent
  perp := both.perpendicular
  nonzero := both.nonzero
  inj := both.inj
  left := both.first
  right := both.second
  ki := by decide
  kl := by decide
  pos := both.rest
  near := near
  far j a b c := (far j a b c).le

/-- The two genuine maxima in the pole inquiry's predicate. -/
theorem split :
    Ridge.Maximum p q normal 0 X ∧ 0 < ⟪e, X - p 0⟫ ∧
    Ridge.Maximum p q normal 0 Y ∧ ⟪e, Y - p 0⟫ < 0 :=
  ⟨⟨both.left.crit,both.left.plane,both.left.down⟩,both.above,
    ⟨both.right.crit,both.right.plane,both.right.down⟩,both.below⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitExample
