import Mhd.Hall.Reversal.Residual

/-!
# Integer budgets for periodic lift certificates

Each panel charges the same residual allowance in both equations.
The final integer comparison also pays for the cross term between
the trial error and the propagated residual.
-/

namespace Mhd.HallReversal.CellLift

open Set

noncomputable section

private theorem propagated_residual {B ν n : ℝ}
    (hB₀ : 0 ≤ B) (hB : B ≤ 20) (hν : 1 / 4096 ≤ ν) (hn₀ : 0 ≤ n) (hn : n ≤ 256) :
    let r := n * (2 / 1000000000000000)
    B * (r + B * r) / ν ≤ 1 / 1000000 := by
  intro r
  have hr : 0 ≤ r := mul_nonneg hn₀ (by norm_num)
  have hmax : r ≤ 256 * (2 / 1000000000000000) :=
    mul_le_mul_of_nonneg_right hn (by norm_num)
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hν)]
  have hBr := mul_le_mul hB hmax hr (by norm_num)
  refine (mul_le_mul hB (add_le_add hmax hBr)
    (add_nonneg hr (mul_nonneg hB₀ hr)) (by norm_num)).trans ?_
  linarith only [hν]

private theorem weighted_budget {m budget D : ℝ}
    (hm : 0 ≤ m) (hD₀ : 0 ≤ D) (hD : D ≤ 1 / 1000000)
    (hbudget : 1001 * m + 10010000 ≤ budget * 10000000000) :
    100000 * (Real.sqrt (m / 1000000000000) + D) ^ 2 ≤ budget := by
  have hs := Real.sq_sqrt (show 0 ≤ m / 1000000000000 by positivity)
  have hcross := sq_nonneg (Real.sqrt (m / 1000000000000) - 1000 * D)
  have hd := pow_le_pow_left₀ hD₀ hD 2
  linarith only [hs, hcross, hd, hbudget]

/-- Convert a periodic chain of at most 256 panels into a scaled column
bound using a natural number comparison for the trial error budget. -/
theorem Chain.budget {θ ε ν : ℝ} {K : ℝ → ℝ} {f e : ℝ → ℂ} {p j : ℂ} {m n budget : ℕ}
    (hc : Chain θ ε ν K f e 0 1 p j p j
      ((n : ℝ) * (2 / 1000000000000000)) ((n : ℝ) * (2 / 1000000000000000))
      ((m : ℝ) / 1000000000000))
    (hθ : θ ∈ Ioo 0 Real.pi) (hν : 1 / 4096 ≤ ν) (hK : Measurable K)
    (hf : Continuous f) (he : Continuous e) (hB : stabilityFactor θ ≤ 20) (hn : n ≤ 256)
    (hbudget : 1001 * m + 10010000 ≤ budget * 10000000000) :
    100000 * (∫ s in (0 : ℝ)..1, ‖lift θ ε (reciprocal ν K) f s - e s‖ ^ 2) ≤
      (budget : ℝ) := by
  have hν₀ : 0 < ν := lt_of_lt_of_le (by norm_num) hν
  have hB₀ : 0 ≤ stabilityFactor θ := by
    rw [stabilityFactor, ← phase_distance hθ]
    positivity
  have hD := propagated_residual hB₀ hB hν (Nat.cast_nonneg n) (by exact_mod_cast hn)
  have h := hc.stability hθ hν₀ hK hf he
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 100000)).trans ?_
  exact weighted_budget (Nat.cast_nonneg m) (by positivity) hD (by exact_mod_cast hbudget)

end

end Mhd.HallReversal.CellLift
