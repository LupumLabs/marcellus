import Max.Hypotheses.PolyMax.Sheet.Relative.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The spatial determinant multiplier on the ratio graph

Replace each of the three position columns by the corresponding graph
tangent multiplied by the squared anchor distance. The norm and ratio
rows vanish on these columns. The force rows give a polynomial matrix
of fixed size even as the number of ratios grows.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orientation

open Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {t : ℝ} {z : Point j}

def delta (p : Fin n → Space) (z : Point j) (i : Fin n) (b : Fin 3) : ℝ :=
  z.1 (some b) - p i b

/-- Polynomial form of the derivative of the log absolute ratio, scaled
by the squared anchor distance. It vanishes at the omitted ratio. -/
def turn (p : Fin n → Space) (z : Point j) (i : Fin n) (b : Fin 3) : ℝ :=
  delta p z j b - v j z i ^ 2 * delta p z i b

def column (p : Fin n → Space) (t : ℝ) (z : Point j) (b : Fin 3) : Point j :=
  (fun a => a.elim (2 * z.1 (some b) * D p j t z j)
    (fun k => if k = b then D p j t z j else 0),
    fun i => z.2 i * turn p z i.val b)

def spatial (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    (∑ i, q i * v j z i ^ 3 *
      ((if a = b then D p j t z j else 0) + 3 * turn p z i b * delta p z i a)) -
    t * (2 * D p j t z j * delta p z j b) *
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) a

/-- A polynomial multiplier with bidegree bounded independently of site count. -/
def H (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ) (z : Point j) : ℝ :=
  (spatial p q t z).det

end
end Max.Hypotheses.PolyMax.Sheet.Orientation
