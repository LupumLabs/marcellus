import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.NatSqrt

/-! Integer square-root rounding for the graph report's exact Q96 words. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

set_option autoImplicit false
set_option warningAsError true

/-- Floor of the signed radical limb, before division by the common denominator. -/
def signedRadicalFloor (b : ℤ) : ℤ :=
  let root : ℤ := Nat.sqrt (2 * b.natAbs ^ 2)
  if b < 0 then -root - 1 else root

private theorem natSqrtFloor (n : ℕ) :
    (Nat.sqrt (2 * n ^ 2) : ℤ) = ⌊(n : ℝ) * Real.sqrt 2⌋ := by
  have square : ((n : ℝ) * Real.sqrt 2) ^ 2 = 2 * (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have lower : (Nat.sqrt (2 * n ^ 2) : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.sqrt_le' (2 * n ^ 2)
  have upper : 2 * (n : ℝ) ^ 2 < ((Nat.sqrt (2 * n ^ 2) : ℝ) + 1) ^ 2 := by
    have bound := Nat.lt_succ_sqrt' (2 * n ^ 2)
    rw [Nat.succ_eq_add_one] at bound
    exact_mod_cast bound
  rw [← square] at lower upper
  symm
  apply Int.floor_eq_iff.2
  push_cast
  exact ⟨(sq_le_sq₀ (by positivity) (by positivity)).1 lower,
    (sq_lt_sq₀ (by positivity) (by positivity)).1 upper⟩

private theorem irrational_not_intCast {x : ℝ} (h : Irrational x) :
    x ∉ Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨m, rfl⟩
  exact m.not_irrational h

theorem signedRadicalFloor_eq_floor (b : ℤ) :
    signedRadicalFloor b = ⌊(b : ℝ) * Real.sqrt 2⌋ := by
  by_cases hb : b < 0
  · have nonzero : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.ne
    have irrational := irrational_sqrt_two.natCast_mul nonzero
    have ceil := (Int.ceil_eq_floor_add_one_iff_notMem _).2
      (irrational_not_intCast irrational)
    have hneg : (b : ℝ) < 0 := by exact_mod_cast hb
    have abs_value : (b.natAbs : ℝ) * Real.sqrt 2 = -((b : ℝ) * Real.sqrt 2) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg hneg, neg_mul]
    calc
      _ = -(⌊(b.natAbs : ℝ) * Real.sqrt 2⌋ + 1) := by
        rw [signedRadicalFloor, if_pos hb, natSqrtFloor]
        omega
      _ = _ := by rw [← ceil, abs_value, Int.ceil_neg, neg_neg]
  · have hnonneg : 0 ≤ (b : ℝ) := by exact_mod_cast le_of_not_gt hb
    rw [signedRadicalFloor, if_neg hb, natSqrtFloor, Nat.cast_natAbs, Int.cast_abs,
      abs_of_nonneg hnonneg]

private def lowerWord (a b d : ℤ) : ℤ := (a + signedRadicalFloor b) / d

private def upperWord (a b d : ℤ) : ℤ :=
  if b = 0 then -((-a) / d) else lowerWord a b d + 1

private theorem lowerWord_eq_floor (a b d : ℤ) (hd : 0 < d) :
    lowerWord a b d = ⌊((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)⌋ := by
  rw [lowerWord, Int.floor_div_cast_of_nonneg hd.le, Int.floor_intCast_add,
    signedRadicalFloor_eq_floor]

private theorem upperWord_eq_ceil (a b d : ℤ) (hd : 0 < d) :
    upperWord a b d = ⌈((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)⌉ := by
  by_cases hb : b = 0
  · rw [upperWord, if_pos hb, hb]
    simp only [Int.cast_zero, zero_mul, add_zero]
    have floorNeg : ⌊-((a : ℝ) / (d : ℝ))⌋ = (-a) / d := by
      rw [← neg_div, ← Int.cast_neg, Int.floor_div_cast_of_nonneg hd.le, Int.floor_intCast]
    rw [Int.floor_neg] at floorNeg
    rw [← floorNeg, neg_neg]
  · have irrational :=
      (((irrational_sqrt_two.intCast_mul hb).intCast_add a).div_intCast hd.ne')
    rw [upperWord, if_neg hb, lowerWord_eq_floor a b d hd,
      (Int.ceil_eq_floor_add_one_iff_notMem _).2 (irrational_not_intCast irrational)]

/-- Lower integer word of the Q96 graph mean square. -/
def q96Lower (a b d : ℤ) : ℤ := lowerWord (2 ^ 96 * a) (2 ^ 96 * b) d

/-- Upper integer word of the Q96 graph mean square. -/
def q96Upper (a b d : ℤ) : ℤ := upperWord (2 ^ 96 * a) (2 ^ 96 * b) d

private theorem scale_value (a b d : ℤ) :
    (((2 ^ 96 * a : ℤ) : ℝ) + ((2 ^ 96 * b : ℤ) : ℝ) * Real.sqrt 2) / (d : ℝ) =
      (2 : ℝ) ^ 96 * (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)) := by
  push_cast
  ring

theorem q96Lower_eq_floor (a b d : ℤ) (hd : 0 < d) :
    q96Lower a b d = ⌊(2 : ℝ) ^ 96 * (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ))⌋ := by
  rw [q96Lower, lowerWord_eq_floor _ _ _ hd, scale_value]

theorem q96Upper_eq_ceil (a b d : ℤ) (hd : 0 < d) :
    q96Upper a b d = ⌈(2 : ℝ) ^ 96 * (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ))⌉ := by
  rw [q96Upper, upperWord_eq_ceil _ _ _ hd, scale_value]

theorem q96_encloses (a b d : ℤ) (hd : 0 < d) :
    (q96Lower a b d : ℝ) / 2 ^ 96 ≤ ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ) ∧
    ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ) ≤ (q96Upper a b d : ℝ) / 2 ^ 96 := by
  have hscale : 0 < (2 : ℝ) ^ 96 := by positivity
  constructor
  · rw [div_le_iff₀ hscale, q96Lower_eq_floor _ _ _ hd, mul_comm]
    exact Int.floor_le _
  · rw [le_div_iff₀ hscale, q96Upper_eq_ceil _ _ _ hd, mul_comm]
    exact Int.le_ceil _

theorem q96_exact_rational_control :
    (q96Lower 5 0 (2 ^ 96), q96Upper 5 0 (2 ^ 96)) = (5, 5) := by
  norm_num [q96Lower, q96Upper, lowerWord, upperWord, signedRadicalFloor]

theorem q96_positive_radical_control :
    (q96Lower 3 2 (2 ^ 96), q96Upper 3 2 (2 ^ 96)) = (5, 6) := by
  norm_num [q96Lower, q96Upper, lowerWord, upperWord, signedRadicalFloor]

/-- The two numerator terms nearly cancel since 19601^2 - 2 * 13860^2 = 1. -/
theorem q96_near_cancellation_control :
    (q96Lower 19601 (-13860) (2 ^ 96), q96Upper 19601 (-13860) (2 ^ 96)) = (0, 1) := by
  norm_num [q96Lower, q96Upper, lowerWord, upperWord, signedRadicalFloor]

end Navier.FreeSurfaceResponseCurl.GraphFlux
