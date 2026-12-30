import Max.Hypotheses.PolyMax.Offplane.Split.Triple
import Mathlib.Data.Nat.Sqrt

/-! # Three upper maxima with just three positive sites

The marked line is horizontal. The only positive above it is label 2.
Labels 3 and 4 are strictly below. Three disjoint disks above the line
contain strict regular maxima of the same ordinary finite potential.
This refutes the per-side bound already for m = 3. Whether there is a
fourth maximum remains open.

For discovery, the two gradient and three Hessian entries at (0,1) were
prescribed by solving linearly for the five charges. On the curve of
stationarity in the direction of strong curvature, the third through fifth
Taylor coefficients were tuned close to zero with negative sixth term.
A small positive fourth term and negative quadratic then split the peak.
The proof below uses only the rational disk test on the final data.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallTriple

open Offplane.Split Chart Derivatives DiskCheck Triple
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

def site : Fin 5 → Point :=
  ![(-1328509062806806/10^15,0),
    (-415402374065372/10^15,0),
    (-3897020301335048/10^15,9558145277377371/10^15),
    (-1268037090141846/10^15,-312917861626347/10^15),
    (9697479102342030/10^15,-944547538642/10^15)]

def strength : Fin 5 → ℚ :=
  ![-6805237252999842967366214414352941645066023021/10^44,
    -898032830423513157008083735336448824130010995/10^44,
    45332264218530827353648888884937774874570720644/10^44,
    12068906115101988191903564774695113370851950373/10^44,
    44789156687979805757657681336895043795304756435/10^44]

def centre : Fin 3 → Point :=
  ![(-606255468349982486885379039803422542336716/10^44,
      99915832627256144164531118282466629780004404/10^44),
    (0,1),
    (465068766233020798323344509419712112876450/10^44,
      100061799821718096125474832764950217286367280/10^44)]

def radius : ℚ := 1/10^18

def certificate (j : Fin 3) : Data 5 where
  x := centre j
  r := radius
  m := 1/10^12
  d i :=
    let d := squared (centre j) (site i)
    let k : ℕ := 10^52
    (Nat.sqrt (d.num.natAbs*k^2/d.den) : ℚ)/k
  t _ := 1/10^52

theorem checked : ∀ j, valid site strength (certificate j) := by
  unfold valid distances
  decide +kernel

theorem incidence : labels site strength 0 1 2 := by
  unfold labels
  decide +kernel

theorem boxes : separated certificate radius := by
  unfold separated
  decide +kernel

noncomputable section

def p := sites site
def q := charges strength

theorem witness : Witness p q 0 1 2 normal e := soundness incidence boxes checked

theorem below : ⟪e,p 3 - p 0⟫ < 0 ∧ ⟪e,p 4 - p 0⟫ < 0 := by
  have hi : (site 0).2 = 0 := rfl
  unfold p
  rw [height hi,height hi]
  have h : (site 3).2 < 0 ∧ (site 4).2 < 0 := by decide +kernel
  change ((site 3).2 : ℝ) < 0 ∧ ((site 4).2 : ℝ) < 0
  exact_mod_cast h

/-- One upper and two lower positives, with at least three maxima above the wall. -/
theorem counterexample :
    {i | 0 < q i ∧ 0 < ⟪e,p i - p 0⟫} = {2} ∧
    {i | 0 < q i ∧ ⟪e,p i - p 0⟫ < 0} = {3,4} ∧
    3 ≤ {x | 0 < ⟪e,x - p 0⟫ ∧ Peak.Maximum p q normal 0 x}.encard := by
  refine ⟨witness.only,?_,witness.count⟩
  ext i
  have up := (witness.upper 2).mpr rfl
  have h₃ := witness.pos 3 (by decide) (by decide)
  have h₄ := witness.pos 4 (by decide) (by decide)
  fin_cases i <;> simp [witness.left.not_gt,witness.right.not_gt,up.not_gt,
    below.1,below.2,h₃,h₄]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallTriple
