import Max.Heat.HarmonicLiftBoundary
import Max.Heat.PrefixChainPrices

/-! # Prices through ten digits and the first lost saving -/

namespace Max.HarmonicLiftRoot

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftDensity HarmonicLiftReset
open HarmonicLiftBoundary

set_option autoImplicit false

variable {n t k u : ℕ} {Q : Type*} {ask : Q → Word → Prop}

private theorem nine_sharp : SharpFrom 9 5 :=
  HarmonicLiftOutsideShift.sharp (n := 9) (d := 1) (by decide)

open HarmonicLiftOutsideShift in
private theorem small_shift (low : 5 ≤ n) (high : n ≤ 10) :
    HarmonicLiftOutsideShift.shift n = if n ≤ 6 then 0 else 1 := by
  have one := shift_iff (d := 1) (show 4 ≤ n by omega)
  have two := shift_iff (d := 2) (show 4 ≤ n by omega)
  rw [show TreeLies.capacity (1+3) = 6 by decide] at one
  rw [show TreeLies.capacity (2+3) = 10 by decide] at two
  split <;> omega

theorem nine_iff (model : Represented ask 9) (sel : Selects ask 9) :
    Sequential ask {x | x.length = 9} k u t ↔
      (if t = 0 then 9 else if t < 5 then 10+4*t else 15+3*t) + u ≤ k := by
  by_cases high : 5 ≤ t
  · rw [nine_sharp.exact_budget model sel (by decide) high (by omega)]
    split_ifs <;> omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact truthful sel (by decide)
  all_goals rw [budget model sel, if_neg (by decide)]
  · rw [HarmonicLiftOutsideShift.one_price (by decide), small_shift (by decide) (by decide)]
    rfl
  · rw [nine_two]; rfl
  · rw [PrefixChain.prices.1.1]; rfl
  · rw [PrefixChain.prices.1.2]; rfl

theorem ten_iff (model : Represented ask 10) (sel : Selects ask 10) :
    Sequential ask {x | x.length = 10} k u t ↔
      (if t = 0 then 10 else if t = 1 then 15 else if t < 5 then 12+4*t else 17+3*t)
        + u ≤ k := by
  by_cases high : 5 ≤ t
  · rw [ten_sharp.exact_budget model sel (by decide) high (by omega)]
    split_ifs <;> omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact truthful sel (by decide)
  all_goals rw [budget model sel, if_neg (by decide)]
  · rw [HarmonicLiftOutsideShift.one_price (by decide), small_shift (by decide) (by decide)]
    rfl
  · rw [ten_two]; rfl
  · rw [PrefixChain.prices.2.1]; rfl
  · rw [PrefixChain.prices.2.2]; rfl

theorem sharp_iff (height : n = 9 ∨ n = 10) : SharpFrom n t ↔ 5 ≤ t := by
  rcases height with rfl | rfl
  · refine ⟨fun h => ?_, fun le a ha => nine_sharp a (le.trans ha)⟩
    by_contra! low
    have := h 4 (by omega) 26 (cost_le.mp PrefixChain.prices.1.2.le)
    omega
  refine ⟨fun h => ?_, fun le a ha => ten_sharp a (le.trans ha)⟩
  by_contra! low
  have := h 4 (by omega) 28 (cost_le.mp PrefixChain.prices.2.2.le)
  omega

/-- At the last allowance before the one-lie shift forces saturation,
the first equality with the root-two price occurs at ten digits. -/
theorem first_failure :
    IsLeast {n : ℕ | 5 ≤ n ∧ let b := n - (HarmonicLiftOutsideShift.shift n + 4)
      cost n b = 2*n + 3*b - 3} 10 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [small_shift (by decide) (by decide)]
    exact ten_five
  rintro n ⟨low, eq⟩
  by_contra! high
  have win : Game n (n - (HarmonicLiftOutsideShift.shift n + 4))
      (2*n + 3*(n - (HarmonicLiftOutsideShift.shift n + 4)) - 4) := by
    rw [small_shift low high.le]
    rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact (five_iff (prefix_represented 5) (prefix_selects 5)).mpr (by decide)
    · exact (six_iff (prefix_represented 6) (prefix_selects 6)).mpr (by decide)
    · exact (seven_iff (prefix_represented 7) (prefix_selects 7)).mpr (by decide)
    · exact (eight_iff (prefix_represented 8) (prefix_selects 8)).mpr (by decide)
    · exact (nine_iff (prefix_represented 9) (prefix_selects 9)).mpr (by decide)
  have := cost_le.mpr win
  omega

end Max.HarmonicLiftRoot
