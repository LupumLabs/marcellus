import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Filtration
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Vandermonde

/-! # Nonvanishing of the translated coefficient determinant

The degree-D part of the determinant is the degree-D part of the product of the
coefficients times the scalar generalized Vandermonde determinant. This calculation
allows repeated leading monomials and constant coefficients. Positivity of the nodes
enters only in the last step.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Leading

open MvPolynomial ThreeLogZeroAndDeterminantHypotheses Filtration

set_option autoImplicit false
noncomputable section

variable {r : ℕ} {Q : Fin r → Plane} {k : Fin r → ℕ} {z : Fin r → ℚ}

def degreeSum (Q : Fin r → Plane) : ℕ := ∑ j, (Q j).totalDegree

theorem product_degree (hq : ∀ j, Q j ≠ 0) (s : Finset (Fin r)) :
    (∏ j ∈ s, Q j).totalDegree = ∑ j ∈ s, (Q j).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, totalDegree_mul_of_isDomain (hq j)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hq i), ih]

/-- The leading comparison is valid before any positivity or distinctness assumption. -/
theorem top_det (Q : Fin r → Plane) (k : Fin r → ℕ)
    (a : Fin r → ℚ × ℚ) (z : Fin r → ℚ) :
    Top (degreeSum Q) (coeffElimMatrix Q k a z).det
      ((∏ j, Q j) * C (Matrix.of fun i j => z i ^ k j).det) := by
  rw [RingHom.map_det, ← Matrix.det_mul_row, Matrix.det_apply, Matrix.det_apply]
  refine top_sum fun σ _ => top_sign _ ?_
  unfold degreeSum
  refine top_prod fun j _ => ?_
  have h := top_mul (shift (a (σ j)) (Q j))
    (Filtration.refl (f := (C (z (σ j) ^ k j) : Plane)) (totalDegree_C _).le)
  rw [Nat.add_zero] at h
  exact h

theorem top_component (Q : Fin r → Plane) (k : Fin r → ℕ)
    (a : Fin r → ℚ × ℚ) (z : Fin r → ℚ) :
    homogeneousComponent (degreeSum Q) (coeffElimMatrix Q k a z).det =
      homogeneousComponent (degreeSum Q) ((∏ j, Q j) * C (Matrix.of fun i j => z i ^ k j).det) :=
  top_eq (top_det Q k a z)

/-- Exact nonvanishing and degree for the existing coefficient-elimination matrix. -/
theorem det_degree (hq : ∀ j, Q j ≠ 0) (hk : Function.Injective k)
    (a : Fin r → ℚ × ℚ) (hz : Function.Injective z) (hpos : ∀ i, 0 < z i) :
    (coeffElimMatrix Q k a z).det ≠ 0 ∧
      (coeffElimMatrix Q k a z).det.totalDegree = degreeSum Q := by
  have h₁ : ∏ j, Q j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  have h₂ : (C (Matrix.of fun i j => z i ^ k j).det : Plane) ≠ 0 :=
    C_ne_zero.mpr (Vandermonde.det_ne hk hz hpos)
  refine preserve (top_det Q k a z) (mul_ne_zero h₁ h₂) ?_
  rw [totalDegree_mul_of_isDomain h₁ h₂, product_degree hq, totalDegree_C, Nat.add_zero]
  rfl

/-- Under strict degree bounds the determinant has degree at most L(K−1). -/
theorem degree_bound {K L : ℕ} (hQ : ∀ j, (Q j).totalDegree < K) (hL : r ≤ L) :
    degreeSum Q ≤ L * (K - 1) := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ : Fin r => K - 1) fun i _ => Nat.le_pred_of_lt (hQ i)) ?_
  simpa using Nat.mul_le_mul_right (K - 1) hL

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Leading
