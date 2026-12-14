import Navier.FreeSurfaceResponseCurl.Continuation.Quadratic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-! The integer-square-root bracket and outward Q96 words used in the report. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def rootFloor : ℕ := Nat.sqrt (2 ^ 383)

private def rootLower : ℚ := (rootFloor : ℚ) / 2 ^ 192
private def rootUpper : ℚ := ((rootFloor : ℚ) + 1) / 2 ^ 192

set_option exponentiation.threshold 512 in
private theorem rootBounds :
    (rootLower : ℝ) ≤ inverseRootTwo ∧ inverseRootTwo ≤ (rootUpper : ℝ) := by
  let scale : ℝ := 2 ^ 192
  have scalePositive : 0 < scale := by unfold scale; positivity
  have rootNonnegative : 0 ≤ inverseRootTwo := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have scaledSquare : (scale * inverseRootTwo) ^ 2 = (2 : ℝ) ^ 383 := by
    rw [mul_pow, inverseRootTwo_sq]
    norm_num [scale]
  have lowerSquare : (rootFloor : ℝ) ^ 2 ≤ (2 : ℝ) ^ 383 := by
    exact_mod_cast Nat.sqrt_le' (2 ^ 383)
  have upperSquare : (2 : ℝ) ^ 383 < ((rootFloor : ℝ) + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' (2 ^ 383)
    rw [Nat.succ_eq_add_one] at h
    exact_mod_cast h
  have scaledNonnegative := mul_nonneg scalePositive.le rootNonnegative
  rw [← scaledSquare] at lowerSquare upperSquare
  have lower := (sq_le_sq₀ (by positivity : 0 ≤ (rootFloor : ℝ)) scaledNonnegative).mp lowerSquare
  have upper := (sq_lt_sq₀ scaledNonnegative (by positivity : 0 ≤ (rootFloor : ℝ) + 1)).mp upperSquare
  simp only [rootLower, rootUpper, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast,
    Rat.cast_add, Rat.cast_one]
  change (rootFloor : ℝ) / scale ≤ inverseRootTwo ∧ inverseRootTwo ≤ ((rootFloor : ℝ) + 1) / scale
  exact ⟨(div_le_iff₀ scalePositive).2 (by simpa only [mul_comm] using lower),
    (le_div_iff₀ scalePositive).2 (by simpa only [mul_comm] using upper.le)⟩

def Quadratic.bounds (q : Quadratic) : ℚ × ℚ :=
  let value (root : ℚ) := q.rational + q.inverseRootTwoCoefficient * root
  if q.inverseRootTwoCoefficient < 0 then (value rootUpper, value rootLower)
  else (value rootLower, value rootUpper)

theorem Quadratic.bounds_correct (q : Quadratic) :
    (q.bounds.1 : ℝ) ≤ q.denote ∧ q.denote ≤ (q.bounds.2 : ℝ) := by
  have result (r : ℚ) : ((q.rational + q.inverseRootTwoCoefficient * r : ℚ) : ℝ) =
      (q.rational : ℝ) + (q.inverseRootTwoCoefficient : ℝ) * (r : ℝ) := by push_cast; rfl
  unfold Quadratic.bounds Quadratic.denote
  split_ifs with negative <;> simp only [result, mul_comm inverseRootTwo]
  · have hc : (q.inverseRootTwoCoefficient : ℝ) ≤ 0 := by exact_mod_cast negative.le
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonpos_left rootBounds.2 hc),
      add_le_add le_rfl (mul_le_mul_of_nonpos_left rootBounds.1 hc)⟩
  · have hc : 0 ≤ (q.inverseRootTwoCoefficient : ℝ) := by exact_mod_cast le_of_not_gt negative
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left rootBounds.1 hc),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left rootBounds.2 hc)⟩

def outwardQ96 (lower upper : ℚ) : ℤ × ℤ :=
  (⌊lower * 2 ^ 96⌋, ⌈upper * 2 ^ 96⌉)

def decodeQ96 (word : ℤ) : ℝ := (word : ℝ) / 2 ^ 96

theorem outwardQ96_correct (lower upper : ℚ) (value : ℝ) (hl : (lower : ℝ) ≤ value) (hu : value ≤ (upper : ℝ)) :
    decodeQ96 (outwardQ96 lower upper).1 ≤ value ∧ value ≤ decodeQ96 (outwardQ96 lower upper).2 := by
  have scale : 0 < (2 : ℝ) ^ 96 := by positivity
  unfold decodeQ96 outwardQ96
  constructor
  · apply (div_le_iff₀ scale).2
    have rounded : (⌊lower * 2 ^ 96⌋ : ℝ) ≤ (lower : ℝ) * 2 ^ 96 := by
      have bound : ((⌊lower * 2 ^ (96 : ℕ)⌋ : ℤ) : ℚ) ≤ lower * 2 ^ (96 : ℕ) := Int.floor_le _
      exact_mod_cast bound
    exact rounded.trans (mul_le_mul_of_nonneg_right hl scale.le)
  · apply (le_div_iff₀ scale).2
    have rounded : (upper : ℝ) * 2 ^ 96 ≤ (⌈upper * 2 ^ 96⌉ : ℝ) := by
      have bound : upper * 2 ^ (96 : ℕ) ≤ ((⌈upper * 2 ^ (96 : ℕ)⌉ : ℤ) : ℚ) := Int.le_ceil _
      exact_mod_cast bound
    exact (mul_le_mul_of_nonneg_right hu scale.le).trans rounded

def Quadratic.q96 (q : Quadratic) : ℤ × ℤ :=
  outwardQ96 q.bounds.1 q.bounds.2

theorem Quadratic.q96_correct (q : Quadratic) :
    decodeQ96 q.q96.1 ≤ q.denote ∧ q.denote ≤ decodeQ96 q.q96.2 :=
  outwardQ96_correct _ _ _ q.bounds_correct.1 q.bounds_correct.2

end
end Navier.FreeSurfaceResponseCurl.Continuation
