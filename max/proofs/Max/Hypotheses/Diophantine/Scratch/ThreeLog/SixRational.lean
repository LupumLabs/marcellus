import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSizes
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSmall

/-! # Rational height and the small exponent branch

All size comparisons use natural powers of two. A strictly smaller
numerator of the difference from one gives a strict valuation inequality.
No logarithm, principal-unit lifting or primitivity is needed here.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRational

open SixMatrix SixSchedule OneClear

set_option autoImplicit false
noncomputable section

variable {d p s n H B W : ℕ} {γ : Roots d} {c : Keys d}

theorem mul (a b : ℚ) : height (a * b) ≤ height a * height b := by
  unfold height
  rw [Rat.num_mul, Rat.den_mul]
  refine max_le ?_ ((Nat.div_le_self _ _).trans
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)))
  refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)

theorem inv (a : ℚ) : height a⁻¹ ≤ height a := by
  rw [height, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_natCast]
  refine max_le ?_ ?_
  · have h : a.num.sign.natAbs ≤ 1 := by rw [Int.natAbs_sign]; split <;> omega
    exact (Nat.mul_le_mul_right a.den h).trans (by simp [height])
  split
  · exact height_pos a
  exact le_max_left _ _

theorem natural (a : ℚ) (b : ℕ) : height (a ^ b) ≤ height a ^ b := by
  unfold height
  rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow]
  exact max_le (Nat.pow_le_pow_left (le_max_left _ _) _)
    (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem signed (a : ℚ) (b : ℤ) : height (a ^ b) ≤ height a ^ b.natAbs := by
  cases b with
  | ofNat n => simpa using natural a n
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact (inv _).trans (natural a (n + 1))

theorem power {a : ℚ} {b : ℤ} (ha : height a ≤ 2 ^ H) (hb : b.natAbs ≤ W) :
    height (a ^ b) ≤ 2 ^ (H * W) := by
  rw [pow_mul]
  exact (signed a b).trans ((Nat.pow_le_pow_left ha _).trans
    (Nat.pow_le_pow_right (by positivity) hb))

theorem product {ι : Type} (f : ι → ℚ) (u : Finset ι) :
    height (∏ i ∈ u, f i) ≤ ∏ i ∈ u, height (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [height]
  | @insert a u h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h]
    exact (mul _ _).trans (Nat.mul_le_mul_left _ ih)

theorem bound (base : ∀ i, height (γ i) ≤ 2 ^ H) (key : ∀ i, (c i).natAbs ≤ W) :
    height (form γ c) ≤ 2 ^ (H * W * (d + 1)) := by
  rw [pow_mul]
  refine (product (fun i => γ i ^ c i) Finset.univ).trans ?_
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.prod_le_pow_card
    Finset.univ (fun i => height (γ i ^ c i)) (2 ^ (H * W)) (fun i _ => power (base i) (key i))

theorem positive (pos : ∀ i, 0 < γ i) (c : Keys d) : 0 < form γ c :=
  Finset.prod_pos fun i _ => zpow_pos (pos i) _

variable [hp : Fact p.Prime]

theorem low {a : ℚ} (pos : 0 < a) (ne : a ≠ 1) (small : height a ≤ 2 ^ B) :
    padicValRat p (a - 1) < (B : ℤ) := by
  obtain ⟨nz, lt⟩ := OneSmall.numerator pos ne
  rw [OneSmall.subtract, padicValRat.div (Int.cast_ne_zero.mpr nz)
    (Nat.cast_ne_zero.mpr a.den_ne_zero), padicValRat.of_int, padicValRat.of_nat]
  by_contra! bad
  have h : (p : ℤ) ^ B ∣ a.num - (a.den : ℤ) :=
    (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
  exact (lt.trans_le small).not_ge
    ((Nat.pow_le_pow_left hp.out.two_le _).trans (Lower.size nz h))

theorem small (hs : 0 < s) (dim : d ≤ 3) (hn : 16 ≤ n) (hh : 0 < H)
    (pos : ∀ i, 0 < γ i) (ne : form γ c ≠ 1)
    (base : ∀ i, height (γ i) ≤ 2 ^ H) (key : ∀ i, (c i).natAbs ≤ q n H) :
    padicValRat p (form γ c - 1) < ((s * V n H : ℕ) : ℤ) := by
  refine (low (positive pos c) ne (bound base key)).trans_le (Nat.cast_le.mpr ?_)
  have h : H * q n H ≤ 7 * K n H := by
    have t : q n H ≤ R n H := by unfold R; omega
    exact (Nat.mul_le_mul_left _ t).trans
      ((Nat.le_mul_of_pos_right _ (Lpos hn)).trans (cost n hh))
  refine (Nat.mul_le_mul h (show d + 1 ≤ 4 by omega)).trans ?_
  apply le_trans _ (Nat.le_mul_of_pos_left _ hs)
  rw [V]
  linarith only [Nat.mul_le_mul_right (K n H) (show 28 ≤ 256 * n by omega)]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRational
