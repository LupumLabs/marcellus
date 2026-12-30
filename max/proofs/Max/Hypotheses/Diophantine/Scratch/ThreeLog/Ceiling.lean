import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Outer

/-! # Eliminating the ceiling parameter

At and above 20 the exact ratio 197/180 absorbs rounding and an extra unit
in the quartic coefficient absorbs the outer gcd loss. Below 20, comparing
directly with 3^20 handles the entire small interval, including M = 2.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Ceiling

open Pullback Powered
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s M n : ℕ} {γ b : Triple} {K : ℝ}

def Budget (s : ℕ) (K : ℝ) : Prop := s * 160000000000000000 * (197 / 180) ^ 4 + 1 ≤ K

theorem even : Budget 3 (7 * 10 ^ 17) := by norm_num [Budget]

theorem odd : Budget 1 (24 * 10 ^ 16) := by norm_num [Budget]

theorem two (S : RealLogSpec) : S.L 2 < 7 / 10 := by
  have h := S.strictMonoOn_pos (by norm_num) (by norm_num : (2 : ℝ) < (101 / 100) ^ 70)
  rw [S.map_pow (by norm_num : (0 : ℝ) < 101 / 100)] at h
  norm_num at h
  linarith [S.le_sub_one (by norm_num : (0 : ℝ) < 101 / 100)]

theorem three (S : RealLogSpec) : 1 < S.L 3 := by
  simpa using LogBounds.depth_log S (by decide : 2 ≤ 3) (by decide : 0 < 1) (by decide)

theorem ratio (S : RealLogSpec) (hM : 2 ≤ M) (hn : 20 ≤ n)
    (h : (n : ℝ) < S.L (2 * M) + 1) :
    18 < S.L M ∧ (n : ℝ) < 197 / 180 * S.L M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [S.map_mul (by norm_num) hm] at h
  have hl : (20 : ℝ) ≤ n := by exact_mod_cast hn
  constructor <;> linarith [two S]

theorem small (S : RealLogSpec) (hM : 2 ≤ M) (hn : n < 20) (h : S.L (2 * M) ≤ n) :
    M < 3 ^ 20 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [S.map_mul (by norm_num) hm] at h
  have hl : (n : ℝ) < 20 := by exact_mod_cast hn
  by_contra! bad
  have hi : (3 : ℝ) ^ 20 ≤ M := by exact_mod_cast bad
  have he := S.monoOn_pos (by norm_num) hi
  rw [S.map_pow (by norm_num)] at he
  norm_num at he
  linarith [S.log_two_bounds.1, three S]

theorem loss {x : ℝ} (hx : 18 < x) : 2 * x ≤ x ^ 4 := by
  have h : 2 ≤ x ^ 3 := le_trans (by norm_num : (2 : ℝ) ≤ 18 ^ 3)
    (pow_le_pow_left₀ (by norm_num) hx.le _)
  rw [show 4 = 3 + 1 by decide, pow_succ]
  exact mul_le_mul_of_nonneg_right h (by linarith)

theorem large_branch (S : RealLogSpec) (m : Model p s γ) (budget : Budget s K)
    (hM : 2 ≤ M) (bound : vecInfNorm b ≤ M) (hb : b ≠ 0)
    (hn : 20 ≤ n) (lo : S.L (2 * M) ≤ n) (hi : (n : ℝ) < S.L (2 * M) + 1) :
    (padicValRat p (Form.value γ b - 1) : ℝ) < K * S.L M ^ 4 := by
  obtain ⟨hl, hr⟩ := ratio S hM hn hi
  refine (Outer.quartic S m hn (by omega) lo bound hb).trans_le ?_
  calc
    _ ≤ (s : ℝ) * 160000000000000000 * (197 / 180 * S.L M) ^ 4 + S.L M ^ 4 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr.le _)
        (by positivity)) (loss hl)
    _ = (s * 160000000000000000 * (197 / 180) ^ 4 + 1) * S.L M ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right budget (by positivity)

theorem small_branch (S : RealLogSpec) (m : Model p s γ) (budget : Budget s K)
    (hM : 2 ≤ M) (bound : vecInfNorm b ≤ M) (hb : b ≠ 0) (hm : M < 3 ^ 20) :
    (padicValRat p (Form.value γ b - 1) : ℝ) < K * S.L M ^ 4 := by
  have h : (M : ℝ) < 3 ^ 20 := by exact_mod_cast hm
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast m.depth
  unfold Budget at budget
  have k : 0 < K := by linarith
  refine (Outer.linear S m bound hb).trans ?_
  calc
    _ < K * (1 / 2) ^ 4 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (Outer.log_lower S hM).le _) k.le

/-- Uniform local valuation estimate for every nonzero exponent vector. -/
theorem valuation (S : RealLogSpec) (m : Model p s γ) (budget : Budget s K)
    (hM : 2 ≤ M) (bound : vecInfNorm b ≤ M) (hb : b ≠ 0) :
    (padicValRat p (Form.value γ b - 1) : ℝ) < K * S.L M ^ 4 := by
  let n := ⌈S.L (2 * M)⌉₊
  have lo : S.L (2 * M) ≤ n := Nat.le_ceil _
  rcases lt_or_ge n 20 with hn | hn
  · exact small_branch S m budget hM bound hb (small S hM hn lo)
  have pos : 0 ≤ S.L (2 * M) := by
    rw [S.map_mul (by norm_num) (by exact_mod_cast (by omega : 0 < M))]
    linarith [Outer.log_lower S hM, S.log_two_bounds.1]
  exact large_branch S m budget hM bound hb hn lo (Nat.ceil_lt_add_one pos)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Ceiling
