import Max.Hypotheses.PolyMax.Offplane.Split.Check
import Max.Hypotheses.PolyMax.Offplane.Split.Recipe

/-! # Six sites giving maxima on both sides of the negative line

The two observations are (0,0) and (1,0). Both negative charges and all
four positive charges are finite, distinct in position and coplanar.
Each open side contains two positive sites. At the observations the planar
Hessians are negative definite with traces −4400 and −2.

For each site we specify two parameters a and b. The slopes seen from the
observations are (a − 1/a)/2 and (b − 1/b)/2. This gives rational coordinates
and distances. The strengths come from eliminating the four gradient and
two trace equations. The verification recomputes the signs, distances,
gradients and Hessians directly and does not assume that elimination works.

This refutes the assertion that all planar maxima must lie on one side.
It does not decide the proposed bound by the number of positive sites.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Six

open Chart Derivatives Check
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev Row := Fin 7 → ℚ
abbrev Table := Fin 6 → Row

def params : Fin 6 → ℚ × ℚ :=
  ![(4,13),(1,21),(4/5,1/60),(359/90,701/54),(1 + 1/22617,3779/180),(1084/75,723/50)]

def site (i : Fin 6) := Recipe.site (params i)

def r (i : Fin 6) := Recipe.left (params i)

def s (i : Fin 6) := Recipe.right (params i)

/-- Four gradient entries followed by two planar traces, per unit charge. -/
def column (i : Fin 6) : Fin 6 → ℚ :=
  let (x,y) := site i
  ![x/r i^3,y/r i^3,(x-1)/s i^3,y/s i^3,1/r i^3,1/s i^3]

def table : Table := fun row j =>
  if h : j.val < 6 then column ⟨j,h⟩ row else ![0,0,0,0,-4400,-2] row

def step (A : Table) (i : Fin 6) : Table := Recipe.step A i

def strength (i : Fin 6) := (List.finRange 6).foldl step table i 6

theorem checked : pair site strength 0 1 (0,0) (1,0) r s := by
  unfold pair test Lengths
  decide +kernel

theorem traces :
    xx site strength (0,0) r + yy site strength (0,0) r = -4400 ∧
    xx site strength (1,0) s + yy site strength (1,0) s = -2 := by decide +kernel

theorem sides :
    0 < Chart.side (site 0) (site 1) (site 2) ∧
    Chart.side (site 0) (site 1) (site 3) < 0 ∧
    Chart.side (site 0) (site 1) (site 4) < 0 ∧
    0 < Chart.side (site 0) (site 1) (site 5) := by decide +kernel

/-- One potential with two strict, nondegenerate maxima on opposite sides. -/
theorem counterexample :
    SplitPair (sites site) (charges strength) 0 1 normal (transverse (site 0) (site 1))
      (embed (0,0)) (embed (1,0)) :=
  verify checked

end Max.Hypotheses.PolyMax.Offplane.Split.Six
