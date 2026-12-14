import Navier.FreeSurfaceResponseCurl.GraphKinetic.ReportWords
import Mathlib.Data.Nat.Sqrt

/-! Integer rounding of the real displacement radius and the signed endpoint interval. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open GraphKinetic (SignedWords)

set_option autoImplicit false
set_option warningAsError true

/-- One integer square root followed by a check against the exact rational. -/
def ceilSqrt (q : ℚ) : ℕ :=
  let n := Nat.sqrt ⌊q⌋₊
  if q ≤ (n : ℚ)^2 then n else n + 1

theorem ceilSqrt_denotes (q : ℚ) (nonnegative : 0 ≤ q) :
    (ceilSqrt q : ℤ) = ⌈Real.sqrt (q : ℝ)⌉ := by
  let n := Nat.sqrt ⌊q⌋₊
  have lo : (n : ℚ)^2 ≤ q :=
    (show (n : ℚ)^2 ≤ (⌊q⌋₊ : ℚ) by exact_mod_cast Nat.sqrt_le' _).trans
      (Nat.floor_le nonnegative)
  have hi : q < ((n + 1 : ℕ) : ℚ)^2 :=
    (Nat.lt_floor_add_one q).trans_le (by
      exact_mod_cast Nat.succ_le_of_lt (Nat.sqrt_lt'.mp (Nat.lt_succ_self n)))
  change ((if q ≤ (n : ℚ)^2 then n else n + 1 : ℕ) : ℤ) = _
  split_ifs with hn
  · rw [show q = (n : ℚ)^2 from le_antisymm hn lo, Rat.cast_pow,
      Rat.cast_natCast, Real.sqrt_sq (by positivity), Int.ceil_natCast]
  · symm
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor
    · rw [add_sub_cancel_right]
      exact (Real.lt_sqrt (by positivity)).mpr (by exact_mod_cast lt_of_not_ge hn)
    · apply (Real.sqrt_le_left (by positivity)).mpr
      exact_mod_cast hi.le

/-- The upper error in Q96 units uses the exact square before rounding. -/
def upperErrorWord (radiusSquared : ℚ) : ℕ :=
  ceilSqrt ((2 : ℚ)^192 * radiusSquared)

theorem upperErrorWord_denotes (radiusSquared : ℚ) (nonnegative : 0 ≤ radiusSquared) :
    (upperErrorWord radiusSquared : ℤ) = ⌈(2 : ℝ)^96 * Real.sqrt (radiusSquared : ℝ)⌉ := by
  rw [upperErrorWord, ceilSqrt_denotes _ (by positivity), Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    Real.sqrt_mul (by positivity)]
  rw [show (2 : ℝ)^192 = ((2 : ℝ)^96)^2 by rw [← pow_mul], Real.sqrt_sq (by positivity)]

theorem upperErrorWord_error_le (radiusSquared : ℚ) (nonnegative : 0 ≤ radiusSquared) :
    Real.sqrt (radiusSquared : ℝ) ≤ (upperErrorWord radiusSquared : ℝ) / 2 ^ 96 := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 96), mul_comm, ← Int.cast_natCast,
    upperErrorWord_denotes radiusSquared nonnegative]
  exact Int.le_ceil _

def widenWords (words : SignedWords) (radius : ℕ) : SignedWords :=
  ⟨words.lower - radius, words.upper + radius⟩

theorem widenWords_encloses (words : SignedWords) (radius : ℕ) {cubic exact : ℝ}
    (bounds : words.Encloses cubic) (error : |exact - cubic| ≤ (radius : ℝ) / 2 ^ 96) :
    (widenWords words radius).Encloses exact := by
  obtain ⟨lo, hi⟩ := bounds
  obtain ⟨errlo, errhi⟩ := abs_le.mp error
  simp only [SignedWords.Encloses, widenWords, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    sub_div, add_div]
  exact ⟨by linarith only [lo, errlo], by linarith only [hi, errhi]⟩

/-- A zero-containing interval certifies equality only when both words vanish. -/
def enclosedSign (words : SignedWords) : Option Ordering :=
  if 0 < words.lower then some .gt
  else if words.upper < 0 then some .lt
  else if words.lower = 0 ∧ words.upper = 0 then some .eq
  else none

theorem enclosedSign_sound {words : SignedWords} {x : ℝ} {sign : Ordering}
    (encloses : words.Encloses x) (readout : enclosedSign words = some sign) :
    sign = compare x 0 := by
  unfold enclosedSign at readout
  split_ifs at readout with pos neg zero <;> simp only [Option.some.injEq] at readout
  · subst sign
    exact ((compare_gt_iff_gt).mpr (lt_of_lt_of_le
      (div_pos (by exact_mod_cast pos) (by positivity)) encloses.1)).symm
  · subst sign
    exact ((compare_lt_iff_lt).mpr (lt_of_le_of_lt encloses.2
      (div_neg_of_neg_of_pos (by exact_mod_cast neg) (by positivity)))).symm
  · subst sign
    have xzero : x = 0 := le_antisymm
      (by simpa only [zero.2, Int.cast_zero, zero_div] using encloses.2)
      (by simpa only [zero.1, Int.cast_zero, zero_div] using encloses.1)
    simp [xzero]

end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
