import Max.Hypotheses.PolyMax.Height.Radius.Substitution
import Max.Hypotheses.PolyMax.Height.Dependence
import Max.Hypotheses.PolyMax.Height.Derivative

/-! # The relation for the squared norm, the parameter and the penalized gradient -/

namespace Max.Hypotheses.PolyMax.Height

set_option autoImplicit false

/-- A computable search radius for a real zero of an integer polynomial. -/
def zeroRadius (m d b : ℕ) : ℕ :=
  2 ^ ((2*d + 2*b + m + 10) * radius (m + 2) (2*d + 3) ^ 2)

theorem zeroRadius_pos (m d b : ℕ) : 0 < zeroRadius m d b := Nat.two_pow_pos _

namespace Radius

open Finset MvPolynomial

noncomputable section

variable {σ : Type} [Fintype σ] {P : Poly σ} {d b : ℕ}

/-- Squared Euclidean norm as an integer polynomial in the original variables. -/
def energy (σ : Type) [Fintype σ] : Poly σ := ∑ i, X i ^ 2

theorem energy_pos (x : σ → ℝ) : 0 ≤ value (energy σ) x := by
  simp only [energy, value_sum, value_pow, value_X]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem square_le_energy (x : σ → ℝ) (i : σ) : (x i)^2 ≤ value (energy σ) x := by
  simp only [energy, value_sum, value_pow, value_X]
  exact single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem grow (x : σ → ℝ) : ‖x‖ ≤ value (energy σ) x + 1 := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (energy_pos x) zero_le_one)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [square_le_energy x i, sq_nonneg (x i + 1)],
    by nlinarith [square_le_energy x i, sq_nonneg (x i - 1)]⟩

private theorem energy_degree : (energy σ).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun _ _ => by simp

private theorem energy_weight : weight (energy σ) ≤ Fintype.card σ := by
  refine (weight_sum_le _ _).trans ?_
  have h (i : σ) : weight (X i ^ 2) ≤ 1 := (weight_pow_le _ _).trans (by simp)
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

omit [Fintype σ] in
private theorem square_degree (deg : P.totalDegree ≤ d) : (P ^ 2).totalDegree ≤ 2*d :=
  (totalDegree_pow ..).trans (by nlinarith)

/-- The parameter is the extra input. The extra two outputs are the squared
norm and the parameter itself, followed by the gradient in the old variables. -/
def family (P : Poly σ) (i : Outputs σ) : Poly (Option σ) :=
  i.elim (rename some (energy σ)) fun j => j.elim (X none) fun k =>
    rename some (pderiv k (P^2)) + X none ^ 2 * rename some (pderiv k (energy σ))

private theorem degrees (deg : P.totalDegree ≤ d) (i : Outputs σ) :
    (family P i).totalDegree ≤ 2*d + 3 := by
  rcases i with _ | (_ | k)
  · exact (totalDegree_rename_le _ _).trans (energy_degree.trans (by omega))
  · simp [family]
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_rename_le _ _).trans
        ((totalDegree_pderiv_le _ _).trans ((square_degree deg).trans (by omega)))
    · refine (totalDegree_mul _ _).trans ?_
      have h := (totalDegree_rename_le (some : σ → Option σ) _).trans
        (totalDegree_pderiv_le_pred (energy σ) k)
      rw [totalDegree_X_pow]
      have : (energy σ).totalDegree ≤ 2 := energy_degree
      omega

private theorem sizes (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b) (i : Outputs σ) :
    weight (family P i) ≤ 2^(2*d + 2*b + Fintype.card σ + 2) := by
  let m := Fintype.card σ
  rcases i with _ | (_ | k)
  · exact (weight_rename_le _ _).trans (energy_weight.trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  · exact (weight_X _).le.trans (Nat.one_le_pow _ _ (by decide))
  · have square : weight (P ^ 2) ≤ 2^(2*b) := by
      rw [Nat.mul_comm, pow_mul]
      exact (weight_pow_le _ _).trans (Nat.pow_le_pow_left size _)
    have h₁ : weight (pderiv k (P^2)) ≤ 2^(2*d+2*b) := by
      rw [pow_add]
      exact (weight_pderiv_le _ _).trans
        (Nat.mul_le_mul ((square_degree deg).trans Nat.lt_two_pow_self.le) square)
    have h₂ : weight (pderiv k (energy σ)) ≤ 2^(m+1) := by
      rw [pow_succ']
      exact (weight_pderiv_le _ _).trans
        (Nat.mul_le_mul energy_degree (energy_weight.trans Nat.lt_two_pow_self.le))
    have h₃ : weight (X (none : Option σ) ^ 2) ≤ 1 :=
      (weight_pow_le _ _).trans (by simp)
    refine (weight_add_le _ _).trans ((Nat.add_le_add
      ((weight_rename_le _ _).trans h₁)
      ((weight_mul_le _ _).trans (Nat.mul_le_mul h₃ ((weight_rename_le _ _).trans h₂)))).trans ?_)
    rw [one_mul, show 2*d + 2*b + Fintype.card σ + 2 = 2*d + 2*b + m + 1 + 1 from rfl,
      pow_succ 2 (2*d + 2*b + m + 1), Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem relation (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b) :
    ∃ Q : Poly (Outputs σ), Q ≠ 0 ∧ weight Q ≤ zeroRadius (Fintype.card σ) d b ∧
      ∀ x, value Q (fun j => value (family P j) x) = 0 := by
  obtain ⟨Q, nz, _, bound, zero⟩ :=
    dependence _ (by simp [Outputs]) (degrees deg) (sizes deg size)
  exact ⟨Q, nz, by simpa only [zeroRadius, Outputs, Fintype.card_option, Nat.add_assoc] using bound,
    zero⟩

end
end Radius
end Max.Hypotheses.PolyMax.Height
