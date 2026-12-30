import Max.Hypotheses.PolyMax.Annulus.Sample.Count
import Max.Hypotheses.PolyMax.Annulus.Fractional.Threshold

/-! # Subexponential counts from accurate samples -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Fractional

variable {n m k K : ℕ} {M a T δ : ℝ}

/-- The discrepancy multiplies log M, independently of the crossing count. -/
theorem rate (hn : 0 < n) (hM : 2 ≤ M) (hd : 0 ≤ δ) (hk : k^3 ≤ K*n^2)
    (ha : 0 < a) (small : a ≤ 1) (wide : 1 ≤ T) :
    Sample.budget n m k M δ a T ≤ 128*(n:ℝ)^3 * Real.exp
      (4 + 16000*(K+1:ℝ)*T*(n:ℝ)^((2:ℝ)/3)*Real.log M +
        7200*a*((δ + (m:ℝ)⁻¹)*n*Real.log M) + n*Real.exp (-a*Real.log T)) := by
  have half : (1:ℝ)/2 ≤ Real.log M := by
    have inv := one_div_le_one_div_of_le (by norm_num) hM
    linarith [Real.one_sub_inv_le_log_of_pos (show 0 < M by linarith),one_div M]
  have lg : 0 ≤ Real.log M := by linarith
  have tp : 0 ≤ T := by linarith
  have power : 1 ≤ (n:ℝ)^((2:ℝ)/3) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  let x := (K+1:ℝ) * (n:ℝ)^((2:ℝ)/3)
  have big : 1 ≤ x := one_le_mul_of_one_le_of_one_le (by simp) power
  have le : (k:ℝ) ≤ x := cube_bound hk
  have a1 := small.trans wide
  have u : a * k * Real.log M ≤ T*x*Real.log M := by gcongr
  have v : T * k * Real.log M ≤ T*x*Real.log M := by gcongr
  have w : T * (1/2) ≤ T*x*Real.log M :=
    mul_le_mul (le_mul_of_one_le_right tp big) half (by norm_num) (by unfold x; positivity)
  have l : a * Real.log M ≤ T*x*Real.log M := by
    exact mul_le_mul_of_nonneg_right (a1.trans (le_mul_of_one_le_right tp big)) lg
  have extra : 0 ≤ a*((δ + (m:ℝ)⁻¹)*n*Real.log M) := by positivity
  have hfee : fee a T ≤ Real.exp (-a*Real.log T) := by
    unfold fee
    split <;> first | positivity | exact le_rfl
  unfold Sample.budget scaleCost gapCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,show (δ + (n:ℝ)⁻¹ + (m:ℝ)⁻¹)*n =
    (δ + (m:ℝ)⁻¹)*n + 1 by
      rw [add_right_comm,add_mul,inv_mul_cancel₀ (by positivity)]]
  unfold x at u v w l
  linarith only [u,v,w,l,extra,a1,tp,mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg n)]

/-- No restriction on unsampled strength ratios, even relative to each
other. The discrepancy test only uses the positions. -/
theorem threshold {ε η : ℝ} (pe : 0 < ε) (ph : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {p : Fin n → Space}
      {q : Fin n → ℝ} {u : Fin m ↪ Fin n} {M δ : ℝ}, Function.Injective p → 0 < m →
      Controlled p q u M → Geometry p M → 0 ≤ δ → Tracks p u δ →
      (n:ℝ)^η * Real.log M ≤ ρ*(n:ℝ)^((1:ℝ)/3) →
      (δ + (m:ℝ)⁻¹)*Real.log M ≤ ρ*Real.log n →
      (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨K,cmp⟩ := Sample.count
  obtain ⟨ρ,pr,test⟩ := tune (show 0 < 16000*(K+1:ℝ) by positivity) pe ph
  refine ⟨ρ,pr,?_⟩
  filter_upwards [test] with n hn m p q u M δ inj hm h g hd freq geo disc
  have pn : 0 < n := Nat.zero_lt_of_lt (u ⟨0,hm⟩).isLt
  obtain ⟨a,T,pa,small,wide,upper⟩ := hn
  obtain ⟨k,hk,bound⟩ := cmp inj hm h g hd freq
  have cost : (δ + (m:ℝ)⁻¹)*n*Real.log M ≤ ρ*n*Real.log n := by
    linarith only [mul_le_mul_of_nonneg_left disc (Nat.cast_nonneg n)]
  have le := upper (le_refl n) (by linarith [h.two]) (by simp; positivity) geo cost
  rw [tsub_self,pow_zero,one_mul] at le
  have result := (bound pa (zero_lt_one.trans_le wide)).trans
    ((rate pn h.two hd hk pa small wide).trans le)
  exact Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨(isolated_equilibria_finite p q).1,Nat.le_floor result⟩

end
end Max.Hypotheses.PolyMax.Annulus.Sample
