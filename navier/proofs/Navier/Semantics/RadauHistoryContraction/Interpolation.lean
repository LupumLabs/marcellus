import Navier.Semantics.RadauHistoryContraction.Endpoint

/-! Cubic Taylor samples isolate the exact quadratic extrapolation defect. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cubicSample (x v a j : E) (s : ℝ) : E :=
  x + s • v + (s ^ 2 / 2) • a + (s ^ 3 / 6) • j

theorem cubicSample_frozen (x v a j : E) (h θ : ℝ) :
    let previous := cubicSample x v a j (-h)
    let oldest := cubicSample x v a j (-2 * h)
    frozen θ x (x - previous) (previous - oldest) - cubicSample x v a j (θ * h) =
      (-(θ * (θ + 1) * (θ + 2) * h ^ 3 / 6)) • j := by
  dsimp only
  rw [frozen_from_samples]
  unfold cubicSample
  module

theorem frozen_reference_error (x v a j previous oldest target : E) {h θ K : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (hK : 0 ≤ K) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (hj : ‖j‖ ≤ 27 * K)
    (h₁ : ‖previous - cubicSample x v a j (-h)‖ ≤ (7 / 2) * K * h ^ 4)
    (h₂ : ‖oldest - cubicSample x v a j (-2 * h)‖ ≤ 56 * K * h ^ 4)
    (ht : ‖cubicSample x v a j (θ * h) - target‖ ≤ (7 / 2) * K * h ^ 4) :
    ‖frozen θ x (x - previous) (previous - oldest) - target‖ ≤ 28 * K * h ^ 3 := by
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  let b := cubicSample x v a j (-h)
  let c := cubicSample x v a j (-2 * h)
  let exactFrozen := frozen θ x (x - b) (b - c)
  let actualFrozen := frozen θ x (x - previous) (previous - oldest)
  let p := cubicSample x v a j (θ * h)
  have a₀ : 0 ≤ θ * (θ + 2) := by positivity
  have a₁ : θ * (θ + 2) ≤ 3 := by nlinarith [mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁)]
  have ⟨_, _, b₀, b₁⟩ := predictor_bounds hθ₀ hθ₁
  have sampleEq : actualFrozen - exactFrozen =
      (θ * (θ + 1) / 2) • (oldest - c) - (θ * (θ + 2)) • (previous - b) := by
    dsimp only [actualFrozen, exactFrozen]
    rw [frozen_from_samples, frozen_from_samples]
    module
  have sampleBound : ‖actualFrozen - exactFrozen‖ ≤ (133 / 2) * K * h ^ 4 := by
    rw [sampleEq]
    have estimate := norm_sub_le ((θ * (θ + 1) / 2) • (oldest - c))
      ((θ * (θ + 2)) • (previous - b))
    have bnonneg : 0 ≤ θ * (θ + 1) / 2 := b₀
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg bnonneg, abs_of_nonneg a₀] at estimate
    have hβ : θ * (θ + 1) / 2 ≤ 1 := b₁
    calc
      _ ≤ _ := estimate
      _ ≤ 1 * (56 * K * h ^ 4) + 3 * ((7 / 2) * K * h ^ 4) :=
        add_le_add (mul_le_mul hβ h₂ (norm_nonneg _) (by norm_num))
          (mul_le_mul a₁ h₁ (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have cubicBound : ‖exactFrozen - p‖ ≤ 27 * K * h ^ 3 := by
    change ‖frozen θ x (x - b) (b - c) - cubicSample x v a j (θ * h)‖ ≤ _
    rw [cubicSample_frozen]
    have hla : θ + 1 ≤ 2 := by linarith
    have hlb : θ + 2 ≤ 3 := by linarith
    have hprod : θ * (θ + 1) * (θ + 2) ≤ 6 := by
      calc
        _ ≤ (1 * 2) * 3 :=
          mul_le_mul (mul_le_mul hθ₁ hla (by positivity) (by norm_num))
            hlb (by positivity) (by norm_num)
        _ = _ := by norm_num
    have nonneg : 0 ≤ θ * (θ + 1) * (θ + 2) * h ^ 3 / 6 := by positivity
    have coef : θ * (θ + 1) * (θ + 2) * h ^ 3 / 6 ≤ h ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hprod (pow_nonneg hh 3)]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg nonneg]
    calc
      _ ≤ h ^ 3 * (27 * K) := mul_le_mul coef hj (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have total :
      ‖actualFrozen - target‖ ≤ ‖actualFrozen - exactFrozen‖ + ‖exactFrozen - p‖ + ‖p - target‖ := by
    have split : actualFrozen - target =
        (actualFrozen - exactFrozen) + (exactFrozen - p) + (p - target) := by abel
    rw [split]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have last : 70 * K * h ^ 4 ≤ K * h ^ 3 := by
    have small : 70 * h ≤ 1 := by linarith
    have mul := mul_le_mul_of_nonneg_right small (show 0 ≤ K * h ^ 3 by positivity)
    nlinarith only [mul]
  linarith only [total, sampleBound, cubicBound, ht, last]

end

end Navier.Semantics.RadauHistoryContraction
