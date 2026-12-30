import Navier.WideCapture.Finite

/-! Sharp separation for nonzero Wide digits at the power-of-two boundary. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Correct Preferred errorBound spacing spacing_mul spacing_pos value_eq)
open Navier.SourceProofs.Word (fraction_bound)

private theorem absolute (w : U64) : |realValue w| = magnitude w * spacing 0 := by
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (magnitude w)) (spacing_pos 0).le
  rw [value_eq]
  cases negative w <;> simp [signedBy, abs_of_nonneg nn]

theorem unit_bounds {x : U64} (h : exponent x = 1023) :
    1 ≤ |realValue x| ∧ |realValue x| ≤ 2 - 1 / 2^52 := by
  rw [absolute, magnitude, h, if_neg (by decide), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc, ← Nat.sub_zero (1023 - 1), ← spacing_mul _ _ (Nat.zero_le _)]
  have small : (fraction x : ℝ) + 1 ≤ 2^52 := by exact_mod_cast fraction_bound x
  have unit : spacing (1023 - 1) = 1 / 2^52 := by norm_num [spacing]
  rw [unit, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fraction x)]

theorem unit_digits {x : U64} (h : exponent x = 1023) :
    1 ≤ |realValue x| ∧ |realValue x| < 2 :=
  ⟨(unit_bounds h).1, (unit_bounds h).2.trans_lt (by norm_num)⟩

/-- Below the previous binade there is already a gap of at least 1/2. -/
private theorem below {x : U64} (h : exponent x < 1022) : |realValue x| ≤ 1 / 2 := by
  have small := fraction_bound x
  have size : magnitude x ≤ 2^52 * 2^1021 := by
    rw [magnitude]
    split
    · exact small.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    · have high : 2^52 + fraction x ≤ 2^53 := by omega
      rw [show (2:ℕ)^52 * 2^1021 = 2^53 * 2^1020 by rw [← pow_add, ← pow_add]]
      exact Nat.mul_le_mul high (Nat.pow_le_pow_right (by decide) (by omega))
  rw [absolute]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr size) (spacing_pos 0).le).trans
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    ← Nat.sub_zero 1021, ← spacing_mul _ _ (Nat.zero_le _)]
  norm_num [spacing]

theorem lattice {x : U64} (s : ℕ) (h : s < exponent x) :
    ∃ n : ℤ, realValue x = n * spacing s := by
  have multiple : 2^s ∣ magnitude x := by
    rw [magnitude, if_neg (by omega)]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  obtain ⟨k, eq⟩ := multiple
  rw [value_eq, eq, Nat.mul_comm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    ← Nat.sub_zero s, ← spacing_mul _ _ (Nat.zero_le _)]
  cases negative x
  · exact ⟨k, by simp [signedBy]⟩
  · exact ⟨-(k : ℤ), by simp [signedBy]⟩

/-- The predecessor of 1 gives the sharp uniform separation. -/
theorem separation {x : U64} (unit : exponent x = 1023) (y : U64)
    (ne : realValue x ≠ realValue y) : 1 / 2^53 ≤ |realValue x - realValue y| := by
  by_cases h : exponent y < 1022
  · exact le_trans (by linarith [(unit_digits unit).1, below h])
      (abs_sub_abs_le_abs_sub (realValue x) (realValue y))
  obtain ⟨m, hm⟩ := lattice (x := x) 1021 (by omega)
  obtain ⟨n, hn⟩ := lattice (x := y) 1021 (by omega)
  have diff : m - n ≠ 0 := fun eq => ne (by rw [hm, hn, sub_eq_zero.mp eq])
  rw [hm, hn, ← sub_mul, abs_mul, abs_of_pos (spacing_pos _), ← Int.cast_sub,
    show spacing 1021 = 1 / 2^53 by norm_num [spacing]]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs diff)

/-- The two facts needed from a rounded significand. The zero sign
does not enter either real comparison. -/
structure DigitRound (x : ℝ) (w : U64) : Prop where
  nearest : ∀ y : U64, exponent y < 2047 → Preferred x (realValue w) (realValue y) w.val
  error : |realValue w - x| ≤ errorBound x

theorem remote {x : U64} (unit : exponent x = 1023) {d : ℝ} (tiny : |d| < 1 / 2^54)
    {w : U64} {sgn : Bool} (finite : exponent w < 2047)
    (add : Correct (realValue x) sgn w) : DigitRound (realValue x + d) w := by
  have eq : realValue w = realValue x := by
    have same := (add.nearest finite x (by omega)).minimal
    rw [sub_self, abs_zero] at same
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp same)).symm
  constructor
  · intro y _
    rw [eq]
    by_cases same : realValue x = realValue y
    · exact ⟨by rw [same], fun _ => Or.inl same⟩
    have apart := separation unit y same
    have triangle := abs_sub_le (realValue x) (realValue x + d) (realValue y)
    rw [sub_add_cancel_left, abs_neg] at triangle
    have lt : |realValue x + d - realValue x| < |realValue x + d - realValue y| := by
      rw [add_sub_cancel_left]
      linarith
    exact ⟨lt.le, fun h => (lt.ne h).elim⟩
  · rw [eq, sub_add_cancel_left, abs_neg, errorBound]
    have lo := abs_sub_abs_le_abs_sub (realValue x) (realValue x + d)
    rw [sub_add_cancel_left, abs_neg] at lo
    exact le_max_of_le_right (by linarith [(unit_digits unit).1])

/-- info: 'Navier.WideCapture.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separation

/-- info: 'Navier.WideCapture.remote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remote

end
end Navier.WideCapture
