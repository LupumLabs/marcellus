import Max.Hypotheses.PolyMax.Annulus.Rate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Thresholds for subexponential growth

The tolerances are uniform in all arrays of the indicated size.
Both logarithmic input scale and number of discarded labels matter. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

private theorem add_exponents {n m : ℕ} {M C δ : ℝ}
    (pc : 0 < C) (mn : m ≤ n) (hM : 1 ≤ M)
    (lost : ((n-m:ℕ):ℝ) ≤ δ*n) (scale : Real.log M ≤ δ*(n:ℝ)^((1:ℝ)/3)) :
    2^(n-m) * Real.exp (C * (m:ℝ)^((2:ℝ)/3) * Real.log M) ≤
      Real.exp ((1+C)*δ*n) := by
  have pow : (n:ℝ)^((2:ℝ)/3) * (n:ℝ)^((1:ℝ)/3) = n := by
    rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  have log : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have le : (2:ℝ)^(n-m) ≤ Real.exp (δ*n) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) log).trans lost
  refine (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have lg := Real.log_nonneg hM
  have pm := Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr mn)
    (show 0 ≤ (2:ℝ)/3 by norm_num)
  calc
    _ ≤ δ*n + C*(n:ℝ)^((2:ℝ)/3) * (δ*(n:ℝ)^((1:ℝ)/3)) := by gcongr
    _ = δ*n + C*δ*((n:ℝ)^((2:ℝ)/3)*(n:ℝ)^((1:ℝ)/3)) := by ring
    _ = _ := by rw [pow]; ring

/-- Any prescribed positive exponential rate is available when a small
enough fraction of labels is omitted and log M is small on the cube-root scale. -/
theorem threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {u : Fin m ↪ Fin n} {M : ℝ}, 0 < m → Function.Injective p → Controlled p q u M →
      ((n-m:ℕ):ℝ) ≤ δ*n → Real.log M ≤ δ*(n:ℝ)^((1:ℝ)/3) →
      (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨C,pc,cmp⟩ := selected
  let δ := ε/(1+C)
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨δ,pos,?_⟩
  intro n m p q u M hm hp h lost scale
  have mn : m ≤ n := by simpa using Fintype.card_le_of_injective u u.injective
  have le := (cmp hm hp h).trans (add_exponents pc mn (by linarith [h.two]) lost scale)
  rw [show (1+C)*δ = ε from mul_div_cancel₀ _ (by positivity)] at le
  exact Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨(isolated_equilibria_finite p q).1,Nat.le_floor le⟩

/-- Uniform subexponential growth at polynomial scale. A sufficiently
small positive fraction of uncontrolled labels is allowed for each rate. -/
theorem subexponential (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {p : Fin n → Space}
      {q : Fin n → ℝ} {u : Fin m ↪ Fin n}, 0 < m → Function.Injective p →
      Controlled p q u ((n:ℝ)^A) → ((n-m:ℕ):ℝ) ≤ δ*n →
      (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨δ,pos,cmp⟩ := threshold hε
  refine ⟨δ,pos,?_⟩
  have small := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).bound
    (show 0 < δ/(A+1:ℝ) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small] with n bound m p q u hm hp h lost
  apply cmp hm hp h lost
  rw [Real.log_pow]
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at bound
  calc
    _ ≤ (A+1:ℝ)*|Real.log n| := by
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg A)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
    _ ≤ _ := by
      rw [div_mul_eq_mul_div] at bound
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp bound

end
end Max.Hypotheses.PolyMax.Annulus
