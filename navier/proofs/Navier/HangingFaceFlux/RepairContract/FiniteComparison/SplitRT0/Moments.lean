import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Fin

/-! Exact moment assembly for the unit square split into four children. The report orders
the cells by `2 * cx + cy`, the flux coefficients by `(1, ξ, 1, η)` in each cell, and the
Q₂ nodes by `5 * ix + iy` with the first node dropped. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0

private def lagrange : Fin 3 → Fin 3 → ℚ :=
  ![![1, -3, 2], ![0, 4, -4], ![0, -1, 2]]

private def derivative (p : Fin 3 → ℚ) (i : Fin 2) : ℚ :=
  (i.val + 1 : ℚ) * p i.succ

/-- Exact integration of the product of two coefficient polynomials on `[0,1]`. -/
def polynomialProductMoment {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, p i * q j / (i.val + j.val + 1 : ℚ)

private def constant : Fin 1 → ℚ := ![1]
private def centeredCoordinate : Fin 2 → ℚ := ![-1, 2]

/-- One-dimensional nodal mass on an interval of length `1/2`. -/
def localMass : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => (![![4, 2, -1], ![2, 16, 2], ![-1, 2, 4]] : Fin 3 → Fin 3 → ℚ) i j / 60

/-- One-dimensional derivative Gram matrix on an interval of length `1/2`. -/
def localStiffness : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => 2 * (![![7, -8, 1], ![-8, 16, -8], ![1, -8, 7]] : Fin 3 → Fin 3 → ℚ) i j / 3

private def localNodalMean : Fin 3 → ℚ := ![1 / 12, 1 / 3, 1 / 12]
private def localDerivativeMean : Fin 3 → ℚ := ![-1, 0, 1]
private def localDerivativeSlopeMean : Fin 3 → ℚ := ![2 / 3, -4 / 3, 2 / 3]

/-- The local tables agree with the exact monomial moments after rescaling. -/
theorem local_moments_exact :
    (∀ i j, localMass i j = polynomialProductMoment (lagrange i) (lagrange j) / 2) ∧
    (∀ i j, localStiffness i j =
      2 * polynomialProductMoment (derivative (lagrange i)) (derivative (lagrange j))) ∧
    (∀ i, localNodalMean i = polynomialProductMoment (lagrange i) constant / 2) ∧
    (∀ i, localDerivativeMean i = polynomialProductMoment (derivative (lagrange i)) constant) ∧
    (∀ i, localDerivativeSlopeMean i =
      polynomialProductMoment (derivative (lagrange i)) centeredCoordinate) ∧
    polynomialProductMoment constant constant / 4 = 1 / 4 ∧
    polynomialProductMoment centeredCoordinate constant / 4 = 0 ∧
    polynomialProductMoment centeredCoordinate centeredCoordinate / 4 = 1 / 12 := by
  decide +kernel

private def onCell (c : Fin 2) (i : Fin 5) (f : Fin 3 → ℚ) : ℚ :=
  if h : 2 * c.val ≤ i.val ∧ i.val < 2 * c.val + 3 then
    f ⟨i.val - 2 * c.val, by omega⟩
  else 0

private def assembled1D (A : Matrix (Fin 3) (Fin 3) ℚ) (i j : Fin 5) : ℚ :=
  onCell 0 i (fun a => onCell 0 j (A a)) + onCell 1 i (fun a => onCell 1 j (A a))

private def testX (i : Fin 24) : Fin 5 := ⟨(i.val + 1) / 5, by omega⟩
private def testY (i : Fin 24) : Fin 5 := ⟨(i.val + 1) % 5, by omega⟩
private def cellX (j : Fin 16) : Fin 2 := ⟨j.val / 8, by omega⟩
private def cellY (j : Fin 16) : Fin 2 := ⟨j.val / 4 % 2, by omega⟩

/-- The Q₂ gradient Gram matrix, assembled as `K ⊗ M + M ⊗ K`. -/
def S : Matrix (Fin 24) (Fin 24) ℚ := fun i j =>
  assembled1D localStiffness (testX i) (testX j) * assembled1D localMass (testY i) (testY j) +
    assembled1D localMass (testX i) (testX j) * assembled1D localStiffness (testY i) (testY j)

/-- The coupling of each named gradient with each broken RT₀ flux coefficient. -/
def B : Matrix (Fin 24) (Fin 16) ℚ := fun i j =>
  let mx := onCell (cellX j) (testX i)
  let my := onCell (cellY j) (testY i)
  match j.val % 4 with
  | 0 => mx localDerivativeMean * my localNodalMean
  | 1 => mx localDerivativeSlopeMean * my localNodalMean
  | 2 => mx localNodalMean * my localDerivativeMean
  | _ => mx localNodalMean * my localDerivativeSlopeMean

/-- The diagonal RT₀ flux mass coefficients on the four children. -/
def massDiagonal (j : Fin 16) : ℚ := if j.val % 2 = 0 then 1 / 4 else 1 / 12

def G : Matrix (Fin 16) (Fin 16) ℚ := Matrix.diagonal massDiagonal

/-- The unit-last-coordinate vector in the kernel, in the report's coefficient order. -/
def z : Fin 16 → ℚ :=
  ![-1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1]

/-- Eliminate the first coordinate using the weighted pairing with `z`. -/
def R : Matrix (Fin 16) (Fin 15) ℚ :=
  fun i j => Fin.cases (4 * massDiagonal j.succ * z j.succ)
    (fun k => if k = j then 1 else 0) i

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0
