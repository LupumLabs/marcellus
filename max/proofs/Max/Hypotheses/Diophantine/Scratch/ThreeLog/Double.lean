import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Inner

/-! # Height transfer with the pivot counted twice

The joint integer height bound uses 66^6 times one extra factor of at most
11^6. The comparison 726 < (51/50)^333 gives the strict budget of 40 for
the weighted sum of logarithms. The pivot may be any of the three bases.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Double

open Pullback Powered Envelope
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s n : ℕ} {γ a : Triple}

theorem pos (m : Model p s γ) (i : Fin 3) : 0 < (γ i : ℚ) := by
  exact_mod_cast lt_trans zero_lt_one (m.large i)

theorem integer (S : RealLogSpec) {z : ℤ} (hz : 0 < z) :
    ratHeight S (z : ℚ) = S.L z.natAbs := by
  have h : (1 : ℝ) ≤ z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz.ne'
  rw [ratHeight, Rat.num_intCast, Rat.den_intCast, Nat.cast_one, max_eq_left h]

theorem constant_log (S : RealLogSpec) : S.L ((726 : ℝ) ^ 6) < 40 := by
  have h₁ : (726 : ℝ) < (51 / 50) ^ 333 := by
    rw [show 333 = 37 * 9 by decide, pow_mul]
    exact lt_of_lt_of_le (by norm_num : (726 : ℝ) < (52 / 25) ^ 9)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have h₂ := S.strictMonoOn_pos (by norm_num) h₁
  rw [S.map_pow (by norm_num : (0 : ℝ) < 51 / 50)] at h₂
  rw [S.map_pow (by norm_num)]
  norm_num at h₂ ⊢
  linarith [S.le_sub_one (by norm_num : (0 : ℝ) < 51 / 50)]

theorem sum (S : RealLogSpec) (m : Model p s γ) :
    ratHeight S (γ 0 : ℚ) + ratHeight S (γ 1 : ℚ) + 2 * ratHeight S (γ 2 : ℚ) < 40 := by
  have hz (i) := lt_trans zero_lt_one (m.large i)
  have hp (i) : 0 < ((γ i).natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (hz i).ne')
  have h : product γ * (γ 2).natAbs ≤ 726 ^ 6 :=
    (Nat.mul_le_mul m.prod (m.largest 2)).trans (by decide)
  have hh : (product γ : ℝ) * (γ 2).natAbs ≤ (726 : ℝ) ^ 6 := by exact_mod_cast h
  have e := (S.monoOn_pos (mul_pos (Nat.cast_pos.mpr (product_pos hz)) (hp 2)) hh).trans_lt
    (constant_log S)
  rw [product, Nat.cast_mul, Nat.cast_mul, S.map_mul (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))
    (hp 2), S.map_mul (mul_pos (hp 0) (hp 1)) (hp 2), S.map_mul (hp 0) (hp 1)] at e
  rw [integer S (hz 0), integer S (hz 1), integer S (hz 2)]
  linarith

theorem transfer (S : RealLogSpec) (m : Model p s γ) (ha : vecInfNorm a < 50000 * n) :
    ratHeight S (Inner.base γ a 0) + ratHeight S (Inner.base γ a 1) ≤ OneSchedule.height n := by
  refine (double_pivot_height_transfer S a _ _ _ (pos m 0).ne' (pos m 1).ne'
    (pos m 2).ne').trans ?_
  refine (mul_le_mul_of_nonneg_left (sum S m).le (Nat.cast_nonneg _)).trans ?_
  have h : (vecInfNorm a : ℝ) < 50000 * n := by exact_mod_cast ha
  unfold OneSchedule.height
  push_cast
  linarith

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Double
