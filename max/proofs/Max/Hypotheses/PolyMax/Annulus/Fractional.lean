import Max.Hypotheses.PolyMax.Annulus.Fractional.Threshold

/-! # Subexponential counts at polynomial geometric scale -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

theorem small_power (A : ℕ) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^((1:ℝ)/6) * Real.log ((n:ℝ)^A) ≤ δ*(n:ℝ)^((1:ℝ)/3) := by
  have small := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).bound
    (show 0 < δ/(A+1:ℝ) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,eventually_gt_atTop 0] with n h hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h
  rw [Real.log_pow]
  calc
    _ ≤ (n:ℝ)^((1:ℝ)/6) * ((A+1:ℝ) * |Real.log n|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg A)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
    _ ≤ (n:ℝ)^((1:ℝ)/6) * ((A+1:ℝ) * (δ/(A+1:ℝ) * (n:ℝ)^((1:ℝ)/6))) := by gcongr
    _ = δ * ((n:ℝ)^((1:ℝ)/6) * (n:ℝ)^((1:ℝ)/6)) := by
      rw [← mul_assoc (A+1:ℝ),mul_div_cancel₀ _ (by positivity)]
      ring
    _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (n:ℝ))]; norm_num

/-- Uniform over the selected labels. A vanishing fraction may be
omitted, and log L may be o(n log n). -/
theorem subexponential (A : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {p : Fin n → Space}
      {q : Fin n → ℝ} {u : Fin m ↪ Fin n} {L : ℝ}, 0 < m → Function.Injective p →
      Controlled p q u L → Geometry (p ∘ u) ((n:ℝ)^A) →
      ((n-m:ℕ):ℝ) ≤ δ*n → Real.log L ≤ δ*n*Real.log n →
      (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨δ,pd,cmp⟩ := threshold pe (by norm_num : (0:ℝ) < 1/6)
  refine ⟨δ,pd,?_⟩
  filter_upwards [cmp,small_power A pd] with n hn geo m p q u L hm hp h g lost spread
  exact hn hm hp h g lost geo spread

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
