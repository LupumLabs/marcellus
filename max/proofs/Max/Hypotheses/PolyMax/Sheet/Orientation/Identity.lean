import Max.Hypotheses.PolyMax.Sheet.Orientation.Frame
import Max.Hypotheses.PolyMax.Sheet.Orientation.Calculus
import Max.Hypotheses.PolyMax.Sheet.Relative.Vertical

/-! # Factoring the ratio-graph Jacobian

The identity requires only the ratio equations. It holds even at a
singular zero or away from the zeros of the force rows.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orientation

open Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {t : ℝ} {z : Point j}

def diagonal (p : Fin n → Space) (t : ℝ) (z : Point j) (i : Ratio j) : ℝ :=
  2 * z.2 i * D p j t z i.val

private def auxBlock (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j) :
    Matrix (Aux j) (Aux j) ℝ :=
  Matrix.of fun i k =>
    fderiv ℝ (system p q j t) z (auxiliary j k) (order j (.inr i))

private theorem det_aux (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j) :
    (auxBlock p q t z).det = ∏ i, diagonal p t z i := by
  have eq : (auxBlock p q t z).det =
      (1 : Matrix Unit Unit ℝ).det * (Matrix.diagonal (diagonal p t z)).det := by
    apply lower
    · intro i k
      change fderiv ℝ (system p q j t) z (auxiliary j (.inl k)) (.inl none) = _
      rw [(along ..).unique (norm_deriv p q t z (auxiliary j (.inl k)))]
      simp [auxiliary]
    · intro i k
      change fderiv ℝ (system p q j t) z (auxiliary j (.inr k)) (.inl none) = _
      rw [(along ..).unique (norm_deriv p q t z (auxiliary j (.inr k)))]
      simp [auxiliary]
    intro i k
    change fderiv ℝ (system p q j t) z (auxiliary j (.inr k)) (.inr i) = _
    rw [(along ..).unique (ratio_vertical p q t z (auxiliary j (.inr k)) rfl i)]
    simp [auxiliary,Matrix.diagonal_apply,Pi.single_apply,diagonal,ite_mul,mul_ite]
  rw [eq,Matrix.det_one,one_mul,Matrix.det_diagonal]

private theorem det_output (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j)
    (ratios : ∀ i : Ratio j, z.2 i ^ 2 * D p j t z i.val = D p j t z j) :
    (columns p t z (fderiv ℝ (system p q j t) z)).det =
      H p q j t z * ∏ i, diagonal p t z i := by
  let F := fderiv ℝ (system p q j t) z
  let B : Matrix (Fin 3) (Aux j) ℝ :=
    Matrix.of fun i k => F (auxiliary j k) (.inl (some i))
  have eq : columns p t z F =
      Matrix.fromBlocks (spatial p q t z) B 0 (auxBlock p q t z) := by
    ext (a|a) (b|b)
    · exact (along p q t z (column p t z b) (.inl (some a))).unique (force_column p q t z a b)
    · rfl
    · rcases a with u|i
      · change fderiv ℝ (system p q j t) z (column p t z b) (.inl none) = 0
        rw [(along ..).unique (norm_deriv p q t z (column p t z b))]
        simp [column,mul_ite]
      exact (along p q t z (column p t z b) (.inr i)).unique (ratio_column p q t z b i (ratios i))
    · rfl
  rw [eq,Matrix.det_fromBlocks_zero₂₁,det_aux]
  rfl

/-- Cross multiplication keeps the identity valid even when the
squared anchor distance vanishes. -/
theorem factor (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j)
    (ratios : ∀ i : Ratio j, z.2 i ^ 2 * D p j t z i.val = D p j t z j)
    (J : Matrix (Index j) (Index j) ℝ)
    (act : ∀ w, J.mulVec (flat w) = fderiv ℝ (system p q j t) z w) :
    J.det * D p j t z j ^ 3 = H p q j t z * ∏ i, diagonal p t z i :=
  (det_columns p t z J _ act).symm.trans (det_output p q t z ratios)

end
end Max.Hypotheses.PolyMax.Sheet.Orientation
