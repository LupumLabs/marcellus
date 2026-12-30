import Max.Hypotheses.PolyMax.Sheet.Orientation.Basic

/-! # A triangular change of columns for the graph Jacobian

Use the same permutation of the rows and columns so the determinant
keeps its sign. Position coordinates come first, followed by the norm
coordinate and finally the ratios.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orientation

open Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {t : ℝ} {z : Point j}

abbrev Index (j : Fin n) := Spatial ⊕ Ratio j
abbrev Aux (j : Fin n) := Unit ⊕ Ratio j
abbrev Order (j : Fin n) := Fin 3 ⊕ Aux j

def order (j : Fin n) : Order j ≃ Index j where
  toFun
    | .inl k => .inl (some k)
    | .inr (.inl _) => .inl none
    | .inr (.inr i) => .inr i
  invFun
    | .inl (some k) => .inl k
    | .inl none => .inr (.inl ())
    | .inr i => .inr (.inr i)
  left_inv := by rintro (k | (u | i)) <;> rfl
  right_inv := by rintro ((_|k) | i) <;> rfl

def flat (w : Point j) : Index j → ℝ := Sum.elim w.1 w.2

def auxiliary (j : Fin n) : Aux j → Point j
  | .inl _ => (Pi.single none 1,0)
  | .inr i => (0,Pi.single i 1)

def frame (p : Fin n → Space) (t : ℝ) (z : Point j) : Order j → Point j :=
  Sum.elim (column p t z) (auxiliary j)

def columns (p : Fin n → Space) (t : ℝ) (z : Point j)
    (F : Point j → Index j → ℝ) : Matrix (Order j) (Order j) ℝ :=
  Matrix.of fun a b => F (frame p t z b) (order j a)

theorem lower {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (α ⊕ β) (α ⊕ β) ℝ) (X : Matrix α α ℝ) (Y : Matrix β β ℝ)
    (left : ∀ i k, A (.inl i) (.inl k) = X i k)
    (zero : ∀ i k, A (.inl i) (.inr k) = 0)
    (right : ∀ i k, A (.inr i) (.inr k) = Y i k) :
    A.det = X.det * Y.det := by
  let B : Matrix β α ℝ := Matrix.of fun i k => A (.inr i) (.inl k)
  have eq : A = Matrix.fromBlocks X 0 B Y := by
    ext (i|i) (k|k)
    · exact left i k
    · exact zero i k
    · rfl
    · exact right i k
  rw [eq,Matrix.det_fromBlocks_zero₁₂]

theorem det_input (p : Fin n → Space) (t : ℝ) (z : Point j) :
    (columns p t z flat).det = D p j t z j ^ 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun _ => D p j t z j)
  have eq : (columns p t z flat).det = A.det * (1 : Matrix (Aux j) (Aux j) ℝ).det := by
    apply lower
    · intro i k
      unfold A
      rw [Matrix.diagonal_apply]
      rfl
    · rintro i (_|k)
      · change (Pi.single none (1 : ℝ) : Spatial → ℝ) (some i) = 0
        simp
      · rfl
    rintro (u|i) (v|k) <;>
      simp [columns,flat,frame,auxiliary,order,Matrix.one_apply,Pi.single_apply]
  rw [eq,Matrix.det_one,mul_one,Matrix.det_diagonal]
  simp

/-- Multiplication by the Jacobian in the original coordinates. -/
theorem det_columns (p : Fin n → Space) (t : ℝ) (z : Point j)
    (J : Matrix (Index j) (Index j) ℝ) (F : Point j → Index j → ℝ)
    (act : ∀ w, J.mulVec (flat w) = F w) :
    (columns p t z F).det = J.det * D p j t z j ^ 3 := by
  have eq : columns p t z F = J.submatrix (order j) (order j) * columns p t z flat := by
    ext a b
    rw [Matrix.mul_apply,columns,Matrix.of_apply,← act]
    exact (Equiv.sum_comp (order j)
      (fun k => J (order j a) k * flat (frame p t z b) k)).symm
  rw [eq,Matrix.det_mul,Matrix.det_submatrix_equiv_self,det_input]

end
end Max.Hypotheses.PolyMax.Sheet.Orientation
