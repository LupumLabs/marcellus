import Max.Hypotheses.PolyMax.Annulus.Count

/-! # Subexponential cost on all controlled labels -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- Turn the integer path budget into the uniform real rate. -/
theorem cube_bound {m k K : ℕ} (le : k^3 ≤ K*m^2) :
    (k:ℝ) ≤ (K+1:ℝ) * (m:ℝ)^((2:ℝ)/3) := by
  have hk : (K:ℝ) ≤ (K+1:ℝ)^3 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by simp) (by decide))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg m)]
  norm_num
  exact (show (k:ℝ)^3 ≤ K*(m:ℝ)^2 by exact_mod_cast le).trans
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

/-- At bounded crossing number the dependence on the scale is polynomial.
Each omitted label still costs one bit. -/
theorem budget_le_power {n : ℕ} (m k : ℕ) {M : ℝ} (two : 2 ≤ M) (size : (n:ℝ) ≤ M) :
    budget n m k M ≤ 2^(n-m) * M^(18+1200*k) := by
  have hM : 0 < M := by linarith
  have half : (1:ℝ)/2 ≤ Real.log M := by
    have inv := one_div_le_one_div_of_le (by norm_num) two
    rw [one_div M] at inv
    linarith [Real.one_sub_inv_le_log_of_pos hM]
  have small : 128*(n:ℝ)^3 ≤ Real.exp (10*Real.log M) := by
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,← Real.log_pow,Real.exp_log (by positivity)]
    rw [show (10:ℕ) = 7+3 by decide,pow_add,show (128:ℝ) = 2^7 by norm_num]
    gcongr
  rw [budget,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right small (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_exp,Real.log_pow]
  push_cast
  linarith

private theorem absorb {m n k K : ℕ} {M : ℝ} (hm : 0 < m) (two : 2 ≤ M)
    (size : (n:ℝ) ≤ M) (le : k^3 ≤ K*m^2) :
    budget n m k M ≤ 2^(n-m) * Real.exp ((18+1200*(K+1:ℝ)) *
      (m:ℝ)^((2:ℝ)/3) * Real.log M) := by
  have hM : 0 < M := by linarith
  have log : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have power : 1 ≤ (m:ℝ)^((2:ℝ)/3) :=
    Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  refine (budget_le_power m k two size).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right power log,
    mul_le_mul_of_nonneg_right (cube_bound le) log]

/-- Each unused label costs a factor of two. The other factor depends
on the number of labels controlled and their common quantitative margin. -/
theorem selected :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {u : Fin m ↪ Fin n} {M : ℝ}, 0 < m → Function.Injective p → Controlled p q u M →
      ((isolatedLocus p q).ncard : ℝ) ≤
        2^(n-m) * Real.exp (C * (m:ℝ)^((2:ℝ)/3) * Real.log M) := by
  obtain ⟨K,cmp⟩ := count
  refine ⟨18+1200*(K+1:ℝ),by positivity,?_⟩
  intro n m p q u M hm hp h
  obtain ⟨k,le,b⟩ := cmp hm hp h
  exact b.trans (absorb hm h.two h.size le)

/-- With all labels controlled there is no exponential sign factor.
The five-vectors and the margin use the maximum norm. -/
theorem all_labels :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {M : ℝ},
      0 < n → Function.Injective p → (∀ i, q i ≠ 0) →
      2 ≤ M → (n:ℝ) ≤ M → (∀ i, ‖p i‖ ≤ M) →
      Distance.Margin p M → (∀ i j, |q i| ≤ M * |q j|) →
      ((isolatedLocus p q).ncard : ℝ) ≤ Real.exp (C * (n:ℝ)^((2:ℝ)/3) * Real.log M) := by
  obtain ⟨C,pc,cmp⟩ := selected
  refine ⟨C,pc,?_⟩
  intro n p q M hn hp active two size sites margin spread
  have h : Controlled p q (Function.Embedding.refl _) M :=
    ⟨two,size,sites,fun j => margin.marked j,active,spread⟩
  simpa only [tsub_self,pow_zero,one_mul] using cmp hn hp h

end
end Max.Hypotheses.PolyMax.Annulus
