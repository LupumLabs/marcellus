import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Arch
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.LogWitness
import Max.Arithmetic.FivePrimeU256Cutoff

/-! # Unconditional five-prime exponent cutoff

Every natural exponent tuple in any of the three positive-term sign
configurations has maximum strictly below 10^25. The local valuation
and archimedean bounds use the same logarithm, instantiated from iterated
square roots. The conclusion is an initial bound on the solution set.
It does not enumerate the solutions or certify a subsequent lattice search.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.FivePrime

open Equation
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule
open Max.Arithmetic.FivePrimeU256Cutoff

set_option autoImplicit false
noncomputable section

variable {a b c d e M : ℕ}

/-- Simultaneous strict individual bounds with the prescribed constants. -/
theorem caps (S : RealLogSpec) (h : Solution a b c d e)
    (he : M = max (max (max a b) (max c d)) e) (hm : 2 ≤ M) :
    (a : ℝ) < 7 * 10 ^ 17 * S.L M ^ 4 ∧
    (b : ℝ) < 24 * 10 ^ 16 * S.L M ^ 4 ∧
    (c : ℝ) < 24 * 10 ^ 16 * S.L M ^ 4 ∧
    (d : ℝ) < 24 * 10 ^ 16 * S.L M ^ 4 ∧
    (e : ℝ) < 37 * 10 ^ 16 * S.L M ^ 4 := by
  obtain ⟨ha, hb, hc, hd⟩ := LocalCaps.four S h he hm
  exact ⟨ha, hb, hc, hd, Arch.fifth S hm (arch h) ha.le hb.le hc.le hd.le⟩

theorem quartic (S : RealLogSpec) (h : Solution a b c d e)
    (he : M = max (max (max a b) (max c d)) e) (hm : 2 ≤ M) :
    (M : ℝ) < 7 * 10 ^ 17 * S.L M ^ 4 := by
  obtain ⟨ha, hb, hc, hd, he'⟩ := caps S h he hm
  have first : 24 * 10 ^ 16 * S.L M ^ 4 ≤ 7 * 10 ^ 17 * S.L M ^ 4 :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have last : 37 * 10 ^ 16 * S.L M ^ 4 ≤ 7 * 10 ^ 17 * S.L M ^ 4 :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  conv_lhs => rw [he]
  simp only [Nat.cast_max]
  exact max_lt (max_lt (max_lt ha (hb.trans_le first))
    (max_lt (hc.trans_le first) (hd.trans_le first))) (he'.trans_le last)

/-- No lower bound on the maximum and no logarithm hypothesis. -/
theorem cutoff (h : Solution a b c d e) : height a b c d e < 10 ^ 25 :=
  cutoff_of_quartic_bound LogWitness.spec _ (quartic LogWitness.spec h rfl)

/-- Expanded endpoint. In particular a zero exponent is permitted in every slot. -/
theorem all_signs (a b c d e : ℕ)
    (h : 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e ∨
      2 ^ a * 3 ^ b + 11 ^ e = 5 ^ c * 7 ^ d ∨
      5 ^ c * 7 ^ d + 11 ^ e = 2 ^ a * 3 ^ b) :
    max (max (max a b) (max c d)) e < 10 ^ 25 :=
  cutoff h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.FivePrime
