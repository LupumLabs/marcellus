import Max.Hypotheses.PolyMax.Offplane.Split.Check

/-! # Opposite planar maxima with three positive sites

There is one positive site on the side of (0,0) and two on the side of (1,0).
The first two labels carry negative charges. All five positions and strengths
are finite rationals. This refutes S1 even with a single positive site on one
strict side. It leaves M ≤ m, S2 and the case of two positive sites open.

A search started from the pole inquiry's two dipoles and a uniform gradient.
In coordinates with observations 0 and 1, adjust the two dipoles to cancel
the gradient difference, vary the upper Hessian and minimize the lower
anisotropy. Approximate each dipole by a pair of sites and the remaining
common gradient by a distant positive site. The resulting rational data
are checked here without any limiting argument.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallFive

open Offplane.Split Offplane.Split.Chart Offplane.Split.Derivatives Offplane.Split.Check
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- The two slopes of a site are f(a) and f(b), where f(t) = (t − 1/t)/2. -/
def params : Fin 5 → Point :=
  ![(1/56,17/36),(1/101,2/3),(120/6721,4282/9065),(24/2425,3179/4768),(23/1011,13/571)]

def site (i : Fin 5) : Point :=
  let (a,b) := params i
  let d := (a-b)*(1+a*b)
  ((a^2-1)*b/d,2*a*b/d)

def r (i : Fin 5) : ℚ :=
  let (a,b) := params i
  (1+a^2)*b / |(a-b)*(1+a*b)|

def s (i : Fin 5) : ℚ :=
  let (a,b) := params i
  (1+b^2)*a / |(a-b)*(1+a*b)|

/-- The four gradient entries and the planar Hessian trace at the second point. -/
def column (i : Fin 5) : Fin 5 → ℚ :=
  let (x,y) := site i
  ![x/r i^3,y/r i^3,(x-1)/s i^3,y/s i^3,1/s i^3]

abbrev Table := Fin 5 → Fin 6 → ℚ

def table : Table := fun row j =>
  if h : j.val < 5 then column ⟨j,h⟩ row else ![0,0,0,0,-1] row

def step (A : Table) (i : Fin 5) : Table :=
  let pivot (j) := A i j / A i i.castSucc
  fun k j => if k = i then pivot j else A k j - A k i.castSucc * pivot j

/-- Normalize the second trace to −1. All five equations are rechecked directly. -/
def strength (i : Fin 5) := (List.finRange 5).foldl step table i 5

theorem checked : pair site strength 0 1 (0,0) (1,0) r s := by
  unfold pair test Lengths
  decide +kernel

theorem traces :
    -6/10^7 < xx site strength (0,0) r + yy site strength (0,0) r ∧
    xx site strength (0,0) r + yy site strength (0,0) r < -5/10^7 ∧
    xx site strength (1,0) s + yy site strength (1,0) s = -1 := by decide +kernel

theorem sides :
    0 < Chart.side (site 0) (site 1) (site 2) ∧
    Chart.side (site 0) (site 1) (site 3) < 0 ∧
    Chart.side (site 0) (site 1) (site 4) < 0 := by decide +kernel

noncomputable section

def p := sites site
def q := charges strength
def e := transverse (site 0) (site 1)

/-- Two strict planar maxima with nondegenerate Hessians in the same physical field. -/
theorem split : SplitPair p q 0 1 normal e (embed (0,0)) (embed (1,0)) :=
  verify checked

/-- Exact incidence of positive sites on the two open sides of the marked line. -/
theorem incidence :
    {i | 0 < q i ∧ 0 < ⟪e,p i - p 0⟫} = {2} ∧
    {i | 0 < q i ∧ ⟪e,p i - p 0⟫ < 0} = {3,4} := by
  have h (i : Fin 5) :
      ⟪e,p i - p 0⟫ = (Chart.side (site 0) (site 1) (site i) : ℝ) := orientation _ _ _
  have pos (i : Fin 5) : 0 < q i ↔ i ≠ 0 ∧ i ≠ 1 := by
    refine ⟨fun a => ⟨?_,?_⟩,fun a => split.rest _ a.1 a.2⟩
    · rintro rfl
      exact a.not_ge split.first.le
    rintro rfl
    exact a.not_ge split.second.le
  constructor
  · ext i
    simp only [Set.mem_setOf_eq,Set.mem_singleton_iff,pos,h]
    norm_cast
    revert i
    decide +kernel
  ext i
  simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff,pos,h]
  norm_cast
  revert i
  decide +kernel

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallFive
