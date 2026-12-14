import Max.BackwardEuler.SwitchedQuadraticReadCaptureAlgebra
import Max.BackwardEuler.SwitchedQuadraticReadCaptureLoop
import Max.Generated.SwitchedQuadraticReadSource

/-! # Decoding the captured public model and rational basis -/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std MaxSwitchedQuadraticReadSource
open Matrix SwitchedQuadraticRead
open scoped BigOperators Matrix

set_option autoImplicit false

abbrev Model := switched_quadratic_read.Model
abbrev Basis := switched_quadratic_read.Basis
abbrev Square := ledger_step.Square

def dimension (m : Model) : ℕ := m.initial.numerators.length
def modeCount (m : Model) : ℕ := m.generators.length
def columnCount (b : Basis) : ℕ := b.seed.numerators.length

/-- Shapes and profile limits proved by the captured verifier before arithmetic. -/
structure Shaped (m : Model) (b : Basis) : Prop where
  positive : 0 < dimension m
  dimension_le : dimension m ≤ 8
  columns_le : columnCount b ≤ 64
  read : m.read.numerators.length = dimension m * dimension m
  generator : ∀ (i : ℕ) (g : Square), m.generators.val[i]? = some g → g.numerators.length = dimension m * dimension m
  columns : b.columns.numerators.length = columnCount b * (dimension m * dimension m)
  actions : b.actions.length = modeCount m
  action : ∀ (i : ℕ) (g : Square), b.actions.val[i]? = some g → g.numerators.length = columnCount b * columnCount b

def squareEntry (t : Square) (k : ℕ) : ℚ :=
  fraction (wordAt t.numerators k) t.denominator.val.val

def vectorEntry (t : ledger_step.Vector) (k : ℕ) : ℚ :=
  fraction (wordAt t.numerators k) t.denominator.val.val

/-- The physical matrices use the original row-major state coordinates. -/
def decodeModel (m : Model) : SwitchedQuadraticRead.Model (Fin (dimension m)) (Fin (modeCount m)) where
  initial i := vectorEntry m.initial i
  read i j := squareEntry m.read (i.val * dimension m + j.val)
  generator i a b := squareEntry (m.generators.val[i.val]'i.isLt) (a.val * dimension m + b.val)

/-- Basis columns are consecutive square fields. The coordinate-action
coefficient of source column c in the image of j is at offset c*r+j. -/
def decodeBasis (m : Model) (b : Basis) :
    Witness (Fin (dimension m)) (Fin (modeCount m)) (Fin (columnCount b)) where
  vectors p c := vectorEntry b.columns (c.val * (dimension m * dimension m) +
    (p.1.val * dimension m + p.2.val))
  seed c := vectorEntry b.seed c
  coefficients i c j := (b.actions.val[i.val]?.map
    (fun table => squareEntry table (c.val * columnCount b + j.val))).getD 0

/-- Seed equality, using the native strided integer dot product over the columns. -/
def SeedAt (m : Model) (b : Basis) (a d : ℕ) : Prop :=
  fraction (∑ c ∈ Finset.range (columnCount b),
    wordAt b.columns.numerators (a * dimension m + d + c * (dimension m * dimension m)) *
    wordAt b.seed.numerators c) (b.columns.denominator.val.val * b.seed.denominator.val.val) =
  fraction (wordAt m.initial.numerators a * wordAt m.initial.numerators d)
    (m.initial.denominator.val.val * m.initial.denominator.val.val)

/-- The read has one common denominator, so its native comparison uses the numerator alone. -/
def ReadAt (m : Model) (b : Basis) (j : ℕ) : Prop :=
  (∑ k ∈ Finset.range (dimension m * dimension m),
    wordAt b.columns.numerators (j * (dimension m * dimension m) + k) *
    wordAt m.read.numerators k) = 0

/-- Numerator equality for one generator derivative, including the orientation
of the second factor and the native order of the two signed terms. -/
def ActionAt (b : Basis) (g t : Square) (n j a d : ℕ) : Prop :=
  fraction (∑ k ∈ Finset.range n,
    (-(wordAt g.numerators (a*n + k) * wordAt b.columns.numerators (j*(n*n) + k*n + d)) -
     wordAt b.columns.numerators (j*(n*n) + a*n + k) * wordAt g.numerators (d*n + k)))
    (g.denominator.val.val * b.columns.denominator.val.val) =
  fraction (∑ c ∈ Finset.range (columnCount b),
    wordAt b.columns.numerators (a*n + d + c*(n*n)) * wordAt t.numerators (j + c*columnCount b))
    (b.columns.denominator.val.val * t.denominator.val.val)

theorem check_of_entries (m : Model) (b : Basis) (shape : Shaped m b)
    (seed : ∀ a d : Fin (dimension m), SeedAt m b a d)
    (read : ∀ j : Fin (columnCount b), ReadAt m b j)
    (action : ∀ (i : Fin (modeCount m)) (j : Fin (columnCount b)) (a d : Fin (dimension m))
      (g t : Square), m.generators.val[i.val]? = some g → b.actions.val[i.val]? = some t →
      ActionAt b g t (dimension m) j a d) :
    check (decodeModel m) (decodeBasis m b) = true := by
  apply (check_eq_true_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,d⟩
    simp only [decodeModel, decodeBasis, vectorEntry, Matrix.mulVec, dotProduct, outer]
    rw [sum_products (columnCount b)
      (fun c => wordAt b.columns.numerators (c * (dimension m * dimension m) + (a.val * dimension m + d.val)))
      (wordAt b.seed.numerators), fraction_product]
    simpa only [SeedAt, Nat.add_comm (a.val * dimension m + d.val)] using seed a d
  · intro i j p
    let g := m.generators.val[i.val]'i.isLt
    have hgi : m.generators.val[i.val]? = some g := List.getElem?_eq_getElem i.isLt
    have hti : i.val < b.actions.val.length := by change _ < b.actions.length; rw [shape.actions]; exact i.isLt
    let t := b.actions.val[i.val]'hti
    have ht : b.actions.val[i.val]? = some t := List.getElem?_eq_getElem hti
    have eqn := action i j p.1 p.2 g t hgi ht
    simp only [decodeModel, decodeBasis, generatorAction, vectorEntry, squareEntry, Matrix.mul_apply,
      ht, Option.map_some, Option.getD_some]
    let n := dimension m
    let base := j.val * (n*n)
    erw [signed_products n (fun k => wordAt g.numerators (p.1.val*n + k))
      (fun k => wordAt b.columns.numerators (base + (k*n + p.2.val)))
      (fun k => wordAt g.numerators (p.2.val*n + k))
      (fun k => wordAt b.columns.numerators (base + (p.1.val*n + k)))]
    rw [sum_products (columnCount b)
      (fun c => wordAt b.columns.numerators (c*(n*n) + (p.1.val*n + p.2.val)))
      (fun c => wordAt t.numerators (c*columnCount b + j.val))]
    simpa only [ActionAt, n, base, Nat.add_assoc, Nat.add_comm (p.1.val * dimension m + p.2.val),
      Nat.add_comm j.val] using eqn
  · intro j
    exact read_of_numerator (dimension m) (wordAt m.read.numerators)
      (fun k => wordAt b.columns.numerators (j.val * (dimension m * dimension m) + k))
      _ _ (read j)

end Max.SwitchedQuadraticReadCapture
