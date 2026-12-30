import Max.Hypotheses.PolyMax.Height.Open

/-! # Rescaling a relation along critical points

The output coordinates are the squared norm, the parameter, and a gradient.
Substitute the parameter squared times the gradient coordinates. The resulting
polynomial is nonzero and its coefficient weight cannot increase.
-/

namespace Max.Hypotheses.PolyMax.Height.Radius

open Finset MvPolynomial

set_option autoImplicit false
noncomputable section

variable {σ τ : Type}

theorem weight_substitution (φ : Poly σ →ₐ[ℤ] Poly τ)
    (small : ∀ i, weight (φ (X i)) ≤ 1) (P : Poly σ) :
    weight (φ P) ≤ weight P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (weight_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  have const (c : ℤ) : φ (C c) = C c := φ.commutes c
  rw [monomial_eq, Finsupp.prod, map_mul, const, map_prod]
  refine (weight_mul_le _ _).trans ?_
  rw [weight_C]
  refine mul_le_of_le_one_right (Nat.zero_le _) ((weight_prod_le _ _).trans ?_)
  apply prod_le_one (fun _ _ => Nat.zero_le _)
  intro i _
  rw [map_pow]
  exact (weight_pow_le _ _).trans (pow_le_one₀ (Nat.zero_le _) (small i))

theorem weight_rename_le (k : σ → τ) (P : Poly σ) :
    weight (rename k P) ≤ weight P :=
  weight_substitution (rename k) (by simp) P

theorem value_rename (k : σ → τ) (P : Poly σ) (x : τ → ℝ) :
    value (rename k P) x = value P (x ∘ k) :=
  eval₂_rename _ _ _ _

private theorem value_substitution (f : σ → Poly τ) (P : Poly σ) (x : τ → ℝ) :
    value (aeval f P) x = value P (fun i => value (f i) x) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    change value (C c : Poly τ) x = _
    rw [value_C, value_C]
  | add _ _ hf hg => simp only [map_add, value_add, hf, hg]
  | mul_X _ _ hf => simp only [map_mul, aeval_X, value_mul, value_X, hf]

abbrev Outputs (σ : Type) := Option (Option σ)

private def scale (j : Outputs σ) : Poly (Outputs σ) :=
  j.elim (X none) fun i => i.elim (X (some none)) fun k =>
    X (some none) ^ 2 * X (some (some k))

def scaled (Q : Poly (Outputs σ)) : Poly (Outputs σ) := aeval scale Q

theorem scaled_weight (Q : Poly (Outputs σ)) : weight (scaled Q) ≤ weight Q := by
  refine weight_substitution (aeval scale) ?_ Q
  intro i
  rw [aeval_X]
  rcases i with _ | (_ | i)
  · exact (weight_X _).le
  · exact (weight_X _).le
  · exact (weight_mul_le _ _).trans (by
      rw [weight_X, mul_one]
      exact (weight_pow_le _ _).trans (by simp))

def rescale (z : Outputs σ → ℝ) (j : Outputs σ) : ℝ :=
  j.elim (z none) fun i => i.elim (z (some none)) fun k =>
    z (some none) ^ 2 * z (some (some k))

theorem value_scaled (Q : Poly (Outputs σ)) (z : Outputs σ → ℝ) :
    value (scaled Q) z = value Q (rescale z) := by
  rw [scaled, value_substitution]
  apply congrArg (value Q)
  funext i
  rcases i with _ | (_ | i) <;> simp [scale, rescale]

theorem scaled_ne [Fintype σ] {Q : Poly (Outputs σ)} (nz : Q ≠ 0) : scaled Q ≠ 0 := by
  obtain ⟨z, hz⟩ := (frequently_ne (mul_ne_zero nz (X_ne_zero (some none))) 0).exists
  rw [value_mul, value_X] at hz
  have pos := right_ne_zero_of_mul hz
  let w (j : Outputs σ) := j.elim (z none) fun i => i.elim (z (some none)) fun k =>
    z (some (some k)) / z (some none) ^ 2
  have inv : rescale w = z := by
    funext i
    rcases i with _ | (_ | i)
    · rfl
    · rfl
    · exact mul_div_cancel₀ _ (pow_ne_zero _ pos)
  intro eq
  apply left_ne_zero_of_mul hz
  rw [← inv, ← value_scaled, eq, value_zero]

end
end Max.Hypotheses.PolyMax.Height.Radius
