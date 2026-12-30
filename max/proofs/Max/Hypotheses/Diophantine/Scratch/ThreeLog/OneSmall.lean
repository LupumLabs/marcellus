import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneCompare

/-! # The small pair and arbitrary rational bases

For positive rationals other than one, the uncancelled numerator of the
difference from one has absolute value strictly below the multiplicative
height. This complements the large pair argument even if the denominator
is divisible by the prime.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSmall

open OneGrid OneProject OneSchedule
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s n w : ℕ} {b : Pair} {α β : ℚ}

theorem subtract (α : ℚ) :
    α - 1 = ((α.num - α.den : ℤ) : ℚ) / (α.den : ℚ) := by
  rw [Int.cast_sub, Int.cast_natCast, sub_div, Rat.num_div_den,
    div_self (Nat.cast_ne_zero.mpr α.den_ne_zero)]

theorem numerator (ha : 0 < α) (hn : α ≠ 1) :
    α.num - (α.den : ℤ) ≠ 0 ∧ (α.num - (α.den : ℤ)).natAbs < OneClear.height α := by
  have e := sub_ne_zero.mpr hn
  rw [subtract] at e
  refine ⟨Int.cast_ne_zero.mp (div_ne_zero_iff.mp e).1, ?_⟩
  have := Rat.num_pos.mpr ha
  have := α.den_pos
  unfold OneClear.height
  omega

theorem form_pos (ha : 0 < α) (hb : 0 < β) (b : Pair) : 0 < form b α β :=
  mul_pos (zpow_pos ha _) (zpow_pos hb _)

theorem form_height (S : RealLogSpec) (ha : 0 < α) (hb : 0 < β) (b : Pair) :
    ratHeight S (form b α β) ≤ OneGrid.norm b * (ratHeight S α + ratHeight S β) := by
  refine (ratHeight_mul_le S _ _).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact (ratHeight_zpow_le S ha.ne' _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (ratHeight_nonneg _ _))
  exact (ratHeight_zpow_le S hb.ne' _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (ratHeight_nonneg _ _))

variable [hp : Fact p.Prime]

theorem lower (S : RealLogSpec) (hs : 0 < s) (ha : 0 < α) (hn : α ≠ 1)
    (hv : ((s * w : ℕ) : ℤ) ≤ padicValRat p (α - 1)) :
    (w : ℝ) < 2 * ratHeight S α := by
  obtain ⟨nz, le⟩ := numerator ha hn
  rw [subtract, padicValRat.div (Int.cast_ne_zero.mpr nz)
    (Nat.cast_ne_zero.mpr α.den_ne_zero), padicValRat.of_int, padicValRat.of_nat] at hv
  have h : (p : ℤ) ^ (s * w) ∣ α.num - (α.den : ℤ) :=
    (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
  have g := S.strictMonoOn_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr nz)) (Nat.cast_lt.mpr le)
  rw [OneEnvelope.height_log] at g
  exact (OneCompare.lower S hp.out.two_le hs nz h).trans_lt
    (mul_lt_mul_of_pos_left g (by norm_num))

theorem low (S : RealLogSpec) (hs : 0 < s) (hn : 20 ≤ n) (ha : 0 < α) (hb : 0 < β)
    (hnz : form b α β ≠ 1) (height_le : ratHeight S α + ratHeight S β ≤ height n)
    (small : OneGrid.norm b < side n) :
    padicValRat p (form b α β - 1) < (cutoff s n : ℤ) := by
  by_contra! high
  have lt := lower S hs (form_pos ha hb b) hnz (w := count n - 1) high
  have ht := (form_height S ha hb b).trans (mul_le_mul
    (Nat.cast_le.mpr small.le) height_le
    (add_nonneg (ratHeight_nonneg _ _) (ratHeight_nonneg _ _)) (Nat.cast_nonneg _))
  have hm : (2 : ℝ) * (side n * (height n : ℝ)) ≤ ↑(count n - 1 : ℕ) := by
    exact_mod_cast small_cost hn
  linarith

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSmall
