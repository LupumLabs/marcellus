import Max.Whitney.FanConstantOne
import Max.Whitney.WhitneyFanGeometryData
import Max.Whitney.WhitneyFanSpaceData

/-!
# Edge coefficient checks for the square fan

The common degrees of freedom use the oriented edge endpoints of each mesh. Splitting off the
exterior edge indicators reduces the certificate to sums over the three affine fields and the
five representative edges. The separator identities use the same middle Gram as the geometry
theorems.
-/

namespace Max.WhitneyFanSpace

open FanConstantOne (block)
open FanConstantOneData (middleGram)
open WhitneyFanGeometryData (extEdge fan repEdge)
open WhitneyFanSpaceData (commonCoef repCoef separatorCoef separatorValue)
open scoped BigOperators

set_option autoImplicit false

/-- The edge integrals of `(1, 0)`, `(0, 1)` and `(-y, x)`, in this order. -/
def globalDof (i : Fin 4) (g : Fin 3) (e : Fin 36) : ℚ :=
  let p := (fan i).vertex ((fan i).edge e).1
  let q := (fan i).vertex ((fan i).edge e).2
  ![q.1 - p.1, q.2 - p.2, p.1 * q.2 - p.2 * q.1] g

/-- The first 28 common fields are exterior Whitney fields. The last three are global. -/
def commonDof (i : Fin 4) (a : Fin 31) (e : Fin 36) : ℚ :=
  Fin.addCases (m := 28) (n := 3) (fun b => if extEdge b = e then 1 else 0)
    (fun g => globalDof i g e) a

@[simp] theorem commonDof_ext (i : Fin 4) (a : Fin 28) (e : Fin 36) :
    commonDof i (a.castAdd 3) e = (if extEdge a = e then 1 else 0) := by
  simp [commonDof]

@[simp] theorem commonDof_global (i : Fin 4) (g : Fin 3) (e : Fin 36) :
    commonDof i (g.natAdd 28) e = globalDof i g e := by
  simp [commonDof]

/-- The four boundary edges and four spokes of the unit square, in mesh edge order. -/
private def squareEdge : Fin 8 → Fin 36 := ![0, 1, 2, 6, 7, 12, 13, 17]

private theorem extEdge_injective : ∀ a b, extEdge a = extEdge b → a = b := by
  decide +kernel

private theorem edge_cases : ∀ r : Fin 36, (∃ a, extEdge a = r) ∨ ∃ b, squareEdge b = r := by
  decide +kernel

private theorem square_not_ext : ∀ a b, extEdge a ≠ squareEdge b := by
  decide +kernel

private theorem rep_not_ext : ∀ k a, repEdge k ≠ extEdge a := by
  decide +kernel

private theorem coefficient_ext (i : Fin 4) (e : Fin 36) (a : Fin 28) :
    commonCoef i e (a.castAdd 3) +
      (∑ g, commonCoef i e (g.natAdd 28) * globalDof i g (extEdge a)) =
      (if e = extEdge a then 1 else 0) := by
  revert e a
  fin_cases i <;> decide +kernel

private theorem coefficient_square (i : Fin 4) (e : Fin 36) (b : Fin 8) :
    (∑ g, commonCoef i e (g.natAdd 28) * globalDof i g (squareEdge b)) +
      (∑ k, repCoef i e k * (if repEdge k = squareEdge b then 1 else 0)) =
      (if e = squareEdge b then 1 else 0) := by
  revert e b
  fin_cases i <;> decide +kernel

/-- At every edge `r`, the generated combination has the degree of freedom of edge `e`. -/
theorem space_coefficients (i : Fin 4) (e r : Fin 36) :
    (∑ a, commonCoef i e a * commonDof i a r) +
      ∑ k, repCoef i e k * (if repEdge k = r then 1 else 0) =
      (if e = r then 1 else 0) := by
  rw [Fin.sum_univ_add (a := 28) (b := 3)]
  simp only [commonDof_ext, commonDof_global]
  rcases edge_cases r with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have hExt : (∑ b, commonCoef i e (b.castAdd 3) *
          (if extEdge b = extEdge a then 1 else 0)) = commonCoef i e (a.castAdd 3) := by
      rw [Fintype.sum_eq_single a]
      · simp
      · intro b h
        simp [show extEdge b ≠ extEdge a from fun h' => h (extEdge_injective b a h')]
    have hRep : (∑ k, repCoef i e k * (if repEdge k = extEdge a then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [rep_not_ext k a]
    rw [hExt, hRep, add_zero]
    exact coefficient_ext i e a
  · have hExt : (∑ a, commonCoef i e (a.castAdd 3) *
          (if extEdge a = squareEdge b then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [square_not_ext a b]
    rw [hExt, zero_add]
    exact coefficient_square i e b

/-- The separator combination has the same inner products with the five fan `0` active fields. -/
theorem separator_table (l : Fin 5) :
    (∑ m, separatorCoef m * block middleGram 0 0 m l) = block middleGram 1 0 0 l := by
  revert l
  decide +kernel

/-- The residual inner product with the first fan `1` active field. -/
theorem separator_value :
    block middleGram 1 1 0 0 - ∑ m, separatorCoef m * block middleGram 1 0 0 m =
      separatorValue := by
  decide +kernel

theorem separator_value_ne_zero : separatorValue ≠ 0 := by
  decide +kernel

end Max.WhitneyFanSpace
