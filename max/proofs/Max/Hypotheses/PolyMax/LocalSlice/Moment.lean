import Max.Hypotheses.PolyMax.LocalSlice.Sylvester

/-! # Mixed moments and approximate convolution recurrences -/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Polynomial Finset Module

set_option autoImplicit false
noncomputable section

/-- An array of moments, indexed by the powers of the two coordinates. -/
abbrev Moments := ℕ → ℕ → ℂ

/-- Pair a row of moments with the coefficients of a binary form. The offset
`(a,b)` allows multiplication of the form by any monomial. -/
def pair (d a b : ℕ) : Moments →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun m f =>
    ∑ j ∈ range (d + 1), f.coeff j * m (a + j) (b + (d - j)))
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_sum, mul_left_comm])
    (by intros; simp [add_mul, sum_add_distrib])
    (by intros; simp [mul_sum, mul_assoc])

theorem pair_apply (d a b : ℕ) (m : Moments) (f : ℂ[X]) :
    pair d a b m f = ∑ j ∈ range (d + 1), f.coeff j * m (a + j) (b + (d - j)) := rfl

theorem pair_power {d j : ℕ} (hj : j ≤ d) (a b : ℕ) (m : Moments) :
    pair d a b m (X ^ j) = m (a + j) (b + (d - j)) := by
  simp [pair_apply, coeff_X_pow, hj]

theorem pair_shift {k i j : ℕ} {A : ℂ[X]} (ha : A.natDegree ≤ k) (hj : j ≤ i)
    (a b : ℕ) (m : Moments) :
    pair (k + i) a b m (A * X ^ j) = pair k (a + j) (b + (i - j)) m A := by
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le ha), sum_mul, map_sum]
  rw [pair_apply k]
  refine sum_congr rfl fun l hl => ?_
  have le : l ≤ k := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [mul_assoc, ← pow_add, C_mul', map_smul, pair_power (Nat.add_le_add le hj), smul_eq_mul]
  congr 2 <;> omega

/-- A uniform bound on all translated recurrence errors for one leading form. -/
def Error (m : Moments) (k : ℕ) (A : ℂ[X]) (δ : ℝ) : Prop :=
  ∀ a b, ‖pair k a b m A‖ ≤ δ

/-- Coefficient norm at a given degree. -/
def cost (i : ℕ) (p : ℂ[X]) : ℝ :=
  ∑ j ∈ range (i + 1), ‖p.coeff j‖

theorem Error.mul {m : Moments} {k i : ℕ} {A : ℂ[X]} {δ : ℝ} (e : Error m k A δ)
    (ha : A.natDegree ≤ k) (p : Row i) (a b : ℕ) :
    ‖pair (k + i) a b m (A * p.val)‖ ≤ cost i p.val * δ := by
  have hp := Nat.lt_succ_of_le (mem_row.mp p.property)
  conv_lhs => rw [p.val.as_sum_range_C_mul_X_pow' hp, mul_sum, map_sum]
  rw [cost, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mul_left_comm, C_mul', map_smul, pair_shift ha (Nat.le_of_lt_succ (mem_range.mp hj)),
    norm_smul]
  exact mul_le_mul_of_nonneg_left (e _ _) (norm_nonneg _)

end
end Max.Hypotheses.PolyMax.LocalSlice
