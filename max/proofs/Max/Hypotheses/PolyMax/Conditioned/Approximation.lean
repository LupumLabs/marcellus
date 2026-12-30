import Max.Hypotheses.PolyMax.Conditioned.Approximation.Series

/-! # Uniform relative approximation of the inverse cube

Compare the positive binomial series at x = 1 − z/12 and y = 1 − z/19.
On the prescribed interval x is at most (1805/1812)y. Each block of
180 powers saves one bit in the tail, and switching to y costs at
most one bit in the full sum.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open InvCube

set_option autoImplicit false
noncomputable section

private theorem comparison {z : ℝ} (hz : 0 < z) :
    value (1-z/19) ≤ 2 * value (1-z/12) := by
  rw [value_scaled hz, value_scaled hz, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, pow_right_comm, pow_right_comm (Real.sqrt 12), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  norm_num

private theorem decay (L : ℕ) :
    (1805/1812 : ℝ) ^ (180*(L+1)) * 2 ≤ ((2 : ℝ)^L)⁻¹ := by
  have h : (1805/1812 : ℝ)^180 ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h (L+1))
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [pow_succ, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one, inv_pow]

private theorem error_bound (L : ℕ) {z : ℝ} (lo : 1/8 ≤ z) (hi : z ≤ 12) :
    |(Real.sqrt z)^3 * (inverseCube (180*(L+1))).eval z - 1| ≤ ((2 : ℝ)^L)⁻¹ := by
  let x := 1-z/12
  let y := 1-z/19
  let A := (Real.sqrt z)^3 / (Real.sqrt 12)^3
  let N := 180*(L+1)
  have hz : 0 < z := by linarith
  have hA : 0 < A := by unfold A; positivity
  have unit : A * value x = 1 := by
    unfold A x
    rw [value_scaled hz]
    field_simp
  have eval_eq : (Real.sqrt z)^3 * (inverseCube N).eval z = A * truncation N x := by
    rw [eval_inverseCube, ← mul_assoc]
    rfl
  have tail₀ := tail_bound N (x := x) (y := y) (r := 1805/1812)
    (by unfold x; linarith) (by unfold y; linarith) (by unfold y; linarith)
    (by norm_num) (by norm_num) (by unfold x y; linarith)
  calc
    _ = A * |value x - truncation N x| := by
      rw [eval_eq, abs_sub_comm, ← abs_of_pos hA, ← abs_mul, mul_sub, unit, abs_of_pos hA]
    _ ≤ A * ((1805/1812)^N * (2 * value x)) := by
      exact mul_le_mul_of_nonneg_left (tail₀.trans
        (mul_le_mul_of_nonneg_left (comparison hz) (by positivity))) hA.le
    _ = (1805/1812)^N * 2 := by
      rw [mul_left_comm A, mul_left_comm A, unit, mul_one]
    _ ≤ _ := decay L

/-- Relative inverse-cube approximation on the squared-distance range
of a radius chart. The degree cost is at most 180 per bit plus 180. -/
theorem approximate_degree (L : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 180 * (L+1) ∧
      ∀ z : ℝ, 1/8 ≤ z → z ≤ 12 → |(Real.sqrt z)^3 * P.eval z - 1| ≤ ((2 : ℝ)^L)⁻¹ :=
  ⟨_, degree_bound _, fun _ lo hi => error_bound L lo hi⟩

/-- A single linear degree bound works at every precision. -/
theorem approximate :
    ∃ C : ℕ, ∀ L : ℕ, ∃ P : Polynomial ℝ, P.natDegree ≤ C * (L+1) ∧
      ∀ z : ℝ, 1/8 ≤ z → z ≤ 12 → |(Real.sqrt z)^3 * P.eval z - 1| ≤ ((2 : ℝ)^L)⁻¹ :=
  ⟨180, approximate_degree⟩

end
end Max.Hypotheses.PolyMax.Conditioned
