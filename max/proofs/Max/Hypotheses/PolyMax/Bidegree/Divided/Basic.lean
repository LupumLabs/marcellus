import Max.Hypotheses.PolyMax.Bidegree.Smooth
import Mathlib.Data.Matrix.Mul

/-! # Coordinates for a square system in two blocks

The same sum type indexes equations and coordinates. Rows of the
Jacobian are equations and columns are coordinate directions.
-/

set_option autoImplicit false
noncomputable section

namespace Max.Hypotheses.PolyMax.Bidegree

variable {α β : Type}

/-- Coordinate projection in the sum indexing. -/
def coord : α ⊕ β → Form α β := Sum.elim left right

/-- Differentiation in one variable spends a unit from the corresponding block. -/
def varDegree : α ⊕ β → Degree := Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

@[simp] theorem coord_inl (i : α) : coord (Sum.inl i : α ⊕ β) = left i := rfl
@[simp] theorem coord_inr (i : β) : coord (Sum.inr i : α ⊕ β) = right i := rfl

@[simp] theorem varDegree_inl (i : α) : varDegree (Sum.inl i : α ⊕ β) = (1, 0) := rfl
@[simp] theorem varDegree_inr (i : β) : varDegree (Sum.inr i : α ⊕ β) = (0, 1) := rfl

theorem coord_mem (j : α ⊕ β) : coord j ∈ level α β (varDegree j) := by
  cases j with
  | inl i => exact left_mem i
  | inr i => exact right_mem i

theorem coord_ext {u v : Point α β} (h : ∀ j, coord j u = coord j v) : u = v :=
  Prod.ext (funext fun i => h (.inl i)) (funext fun i => h (.inr i))

theorem coord_eq (w : Point α β) (j : α ⊕ β) :
    coord j w = Sum.elim w.1 w.2 j := by cases j <;> rfl

variable [DecidableEq α] [DecidableEq β]

/-- Basis vector in the coordinates of the two blocks. -/
def direction (j : α ⊕ β) : Point α β :=
  ((fun i => (Pi.single j 1 : α ⊕ β → ℝ) (.inl i)), fun i => (Pi.single j 1 : α ⊕ β → ℝ) (.inr i))

theorem coord_direction (i j : α ⊕ β) :
    coord i (direction j) = ((Pi.single j 1 : α ⊕ β → ℝ) i : ℝ) := by cases i <;> rfl


/-- The Jacobian acts on a vector in sum coordinates, producing the
derivative of the full system in the same output indexing. -/
def jacobian (F : Point α β → α ⊕ β → ℝ) (z : Point α β) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.of fun i j => fderiv ℝ F z (direction j) i

theorem jacobian_apply (F : Point α β → α ⊕ β → ℝ) (z : Point α β) (i j : α ⊕ β) :
    jacobian F z i j = fderiv ℝ F z (direction j) i := rfl

end Max.Hypotheses.PolyMax.Bidegree
