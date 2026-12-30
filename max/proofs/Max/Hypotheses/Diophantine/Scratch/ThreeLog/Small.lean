import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lower

/-! # Small primitive coefficients

If the exponent norm is below the projected cube side, both unsigned
monomials fit the same integer height bound. A nonzero difference then fails
the large-valuation premise by a wide margin. No primitivity is needed here.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Small

open Pullback Character Cleared Schedule Envelope LogBounds
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {L p s : ℕ} {γ c : Triple}

theorem weight_pos (hg : ∀ i, 0 < γ i) (j : Index) : 0 < weight γ j :=
  mul_pos (mul_pos (pow_pos (hg 0) _) (pow_pos (hg 1) _)) (pow_pos (hg 2) _)

theorem monomial (hg : ∀ i, 0 < γ i) (c : Triple) :
    (weight γ (positive c)).natAbs ≤ product γ ^ vecInfNorm c := by
  have h (i) : (c i).toNat ≤ vecInfNorm c := by
    have := Schedule.size (le_refl (vecInfNorm c)) i
    omega
  have pos (j) : 0 < (γ j).natAbs := Int.natAbs_pos.mpr (hg j).ne'
  simp only [weight, positive, Int.natAbs_mul, Int.natAbs_pow, product, mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (pos _) (h 0))
    (Nat.pow_le_pow_right (pos _) (h 1))) (Nat.pow_le_pow_right (pos _) (h 2))

theorem magnitude (hg : ∀ i, 0 < γ i) (c : Triple) :
    (difference γ c).natAbs < product γ ^ vecInfNorm c := by
  have a := monomial hg c
  have b := monomial hg (-c)
  rw [show vecInfNorm (-c) = vecInfNorm c by simp [vecInfNorm]] at b
  have ha := weight_pos hg (positive c)
  have hb := weight_pos hg (positive (-c))
  unfold difference
  omega

theorem log_small (S : RealLogSpec) (hg : ∀ i, 0 < γ i) (prod : S.L (product γ) ≤ 26)
    (hd : difference γ c ≠ 0) (small : vecInfNorm c < side L) :
    S.L (difference γ c).natAbs < 26 * side L := by
  have ht := S.strictMonoOn_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd))
    (Nat.cast_lt.mpr (magnitude hg c))
  rw [Nat.cast_pow, S.map_pow (Nat.cast_pos.mpr (product_pos hg))] at ht
  have hc : (vecInfNorm c : ℝ) < side L := by exact_mod_cast small
  linarith only [ht, hc, mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg (vecInfNorm c))]

theorem margin (hL : 0 < L) : 26 * side L ≤ order L * L - 1 := by
  rw [order_side]
  have h := Nat.le_mul_of_pos_right (500 * side L) hL
  have := side_pos hL
  omega

theorem low (S : RealLogSpec) (hp : 0 < p) (hs : 1 < (s : ℝ) * S.L p)
    (hg : ∀ i, 0 < γ i) (prod : S.L (product γ) ≤ 26) (hd : difference γ c ≠ 0)
    (hL : 0 < L) (small : vecInfNorm c < side L) :
    ¬(p : ℤ) ^ (s * (order L * L - 1)) ∣ difference γ c := by
  intro high
  have h := Lower.logarithm S hp hs hd high
  have hm : (26 : ℝ) * side L ≤ ↑(order L * L - 1 : ℕ) := by exact_mod_cast margin hL
  exact (log_small S hg prod hd small).not_ge (hm.trans h)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Small
