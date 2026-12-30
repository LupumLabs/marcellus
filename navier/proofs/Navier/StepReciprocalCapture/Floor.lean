import Navier.StepReciprocalCapture.Grid
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! The exact acceptance set of the final conversion. Infinity is an
unrestricted sentinel, never used as a real number. -/

namespace Navier.StepReciprocalCapture

open Aeneas Aeneas.Std Result WP NavierStepReciprocalCapture Navier.SourceProofs.Word

set_option autoImplicit false
set_option exponentiation.threshold 4096
noncomputable section

/-- Real interpretation for a nonnegative finite input word. -/
def seconds (w : U64) : ℝ := (magnitude w : ℝ) * 2 ^ (-1074 : ℤ)

def rate (m : ℕ) (e : ℤ) : ℝ := (m : ℝ) * 2 ^ (e - 52)

theorem duration_nonneg (w : U64) : 0 ≤ seconds w := by
  unfold seconds
  positivity

private theorem product (w : U64) (m : ℕ) (e : ℤ) :
    seconds w * rate m e = ((magnitude w * m : ℕ) : ℝ) / 2 ^ (1126 - e) := by
  rw [seconds, rate, Nat.cast_mul, mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show (-1074 : ℤ) + (e - 52) = -(1126 - e) by omega, zpow_neg, div_eq_mul_inv]

theorem integer_test (w : U64) (m : ℕ) (e : ℤ) (small : e ≤ 1126) :
    seconds w * rate m e ≤ 1 ↔ magnitude w * m ≤ 2 ^ (1126 - e).toNat := by
  rw [product, div_le_one (zpow_pos (by norm_num : (0:ℝ) < 2) _)]
  have pow : (2 : ℝ) ^ (1126 - e) = ((2 ^ (1126 - e).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [pow, Nat.cast_le]

theorem code_range (m : ℕ) (e : ℤ) (lo : bit ≤ m) :
    code m e ≤ infinity ∧ (code m e = infinity ↔ e < -1024 ∨ (e = -1024 ∧ m = bit)) := by
  unfold code
  by_cases high : 1074 < e
  · rw [if_pos high]
    unfold infinity bit
    omega
  rw [if_neg high]
  by_cases low : e < -1024
  · simp [low]
  rw [if_neg low]
  by_cases subnormal : 1022 ≤ e
  · rw [if_pos subnormal]
    have bound := quotient_le m (1126 - e).toNat lo (by omega)
    unfold infinity bit at *
    omega
  rw [if_neg subnormal]
  have bound := quotient_le m 105 lo le_rfl
  have exactTop : 2 ^ 105 / m = 2 * bit ↔ m = bit := by
    have pos : m > 0 := lt_of_lt_of_le (by decide : 0 < bit) lo
    rw [le_antisymm_iff, and_iff_right bound, Nat.le_div_iff_mul_le pos]
    unfold bit at *
    omega
  unfold infinity bit at *
  omega

private theorem overflow (w : U64) (hw : w.val < infinity)
    (m : ℕ) (e : ℤ) (hi : m < 2 * bit)
    (small : e < -1024 ∨ (e = -1024 ∧ m = bit)) :
    seconds w * rate m e < 1 := by
  have exp : exponent w < 2047 := by
    exact lt_of_le_of_lt (Nat.mod_le _ _) ((Nat.div_lt_iff_lt_mul (by decide : 0 < bit)).mpr hw)
  have mag := magnitude_bound w exp
  rw [product, div_lt_one (zpow_pos (by norm_num : (0:ℝ) < 2) _)]
  have ee : e ≤ 1126 := by omega
  have pow : (2 : ℝ) ^ (1126 - e) = ((2 ^ (1126 - e).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [pow, Nat.cast_lt]
  rcases small with tiny | ⟨rfl, rfl⟩
  · calc
      _ < 2 ^ 2098 * 2 ^ 53 := Nat.mul_lt_mul_of_lt_of_le mag hi.le (by decide)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.mul_lt_mul_of_pos_right mag (by decide : 0 < bit)

private theorem underflow (w : U64) (hw : w.val < infinity)
    (m : ℕ) (e : ℤ) (lo : bit ≤ m) (large : 1074 < e) :
    seconds w * rate m e ≤ 1 ↔ w.val = 0 := by
  constructor
  · intro fits
    have earlier : seconds w * rate m 1075 ≤ 1 := by
      apply le_trans _ fits
      apply mul_le_mul_of_nonneg_left _ (duration_nonneg _)
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
    have small := (integer_test w m 1075 (by decide)).mp earlier
    change magnitude w * m ≤ 2 ^ 51 at small
    have zero : magnitude w = 0 := by
      by_contra! pos
      have := Nat.mul_le_mul_right m (Nat.one_le_iff_ne_zero.mpr pos)
      unfold bit at *
      omega
    obtain ⟨i, x, raw, val, _, normal, _⟩ := decompose w hw
    have hx : x = 0 := (Nat.mul_eq_zero.mp (val.symm.trans zero)).resolve_right
      (Nat.ne_of_gt (Nat.two_pow_pos _))
    unfold bit at *
    omega
  · intro zero
    simp [seconds, magnitude, exponent, fraction, zero]

theorem floor_iff (w : U64) (finite : w.val < infinity) (m : ℕ) (e : ℤ)
    (lo : bit ≤ m) (hi : m < 2 * bit) :
    w.val ≤ code m e ↔ seconds w * rate m e ≤ 1 := by
  unfold code
  by_cases high : 1074 < e
  · rw [if_pos high, underflow w finite m e lo high, Nat.le_zero]
  rw [if_neg high]
  by_cases low : e < -1024
  · exact iff_of_true (by rw [if_pos low]; exact finite.le) (overflow w finite m e hi (.inl low)).le
  rw [if_neg low, integer_test w m e (by omega)]
  have pos : 0 < m := lt_of_lt_of_le (by decide : 0 < bit) lo
  by_cases subnormal : 1022 ≤ e
  · rw [if_pos subnormal]
    simpa only [zero_mul, zero_add, add_zero] using
      grid_floor w finite 0 (1126 - e).toNat m pos (by omega)
        (quotient_le _ _ lo (by omega))
  rw [if_neg subnormal, show (1126 - e).toNat = 105 + (1021 - e).toNat by omega]
  refine grid_floor w finite _ _ _ pos (fun _ => ?_) (quotient_le _ _ lo le_rfl)
  rw [Nat.le_div_iff_mul_le pos]
  unfold bit at *
  omega

/-- For every finite nonnegative candidate, comparing to the returned
word accepts exactly the steps on or below the reciprocal of this rate.
In particular no rounding error at either end can admit a larger step. -/
theorem reciprocal_floor (s : U64) (e : I32) (m : ℕ) (norm : Normal s m) :
    ∃ bound, reciprocal.bits s e = ok bound ∧ bound.val ≤ infinity ∧
      ∀ dt : U64, dt.val < infinity →
        (dt.val ≤ bound.val ↔ seconds dt * rate m e.val ≤ 1) ∧
        (bound.val = infinity → seconds dt * rate m e.val < 1) := by
  obtain ⟨bound, run, bits⟩ := spec_imp_exists (bits_spec s e m norm)
  have range := code_range m e.val norm.low
  refine ⟨bound, run, bits ▸ range.1, fun dt finite => ?_⟩
  rw [bits]
  exact ⟨floor_iff dt finite m e.val norm.low norm.high,
    fun h => overflow dt finite m e.val norm.high (range.2.mp h)⟩


/-- Connect the precondition to a raw normalized `Scaled.sig` word. -/
theorem normalized (s : U64) (low : 1023 * bit ≤ s.val) (high : s.val < 1024 * bit) :
    ∃ m, Normal s m := by
  unfold bit at *
  exact ⟨s.val - 1022 * bit, by constructor <;> unfold bit <;> omega⟩

theorem normal_value (s : U64) (m : ℕ) (norm : Normal s m) (e : ℤ) :
    rate m e = seconds s * 2 ^ e := by
  obtain ⟨lo, hi, raw⟩ := norm
  have q : s.val / bit = 1023 := by
    apply Nat.div_eq_of_lt_le <;> unfold bit at * <;> omega
  have exp : exponent s = 1023 := (congrArg (· % 2 ^ 11) q).trans (by decide)
  have digits : bit + fraction s = m := by
    have h := Nat.div_add_mod s.val bit
    change bit * (s.val / bit) + fraction s = s.val at h
    rw [q] at h
    unfold bit at *
    omega
  have mag : magnitude s = m * 2 ^ 1022 := by
    rw [magnitude, exp, if_neg (by decide), digits]
  rw [rate, seconds, mag, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (2:ℝ) ^ (1022 : ℕ) = 2 ^ (1022 : ℤ) by rw [← zpow_natCast]; rfl,
    mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), show (1022 : ℤ) + (-1074 + e) = e - 52 by omega]

/-- Rate overestimation composes with flooring, including both sentinel
branches. This is the interface to the stability inequalities. -/
theorem accepts_only_safe (s : U64) (e : I32)
    (low : 1023 * bit ≤ s.val) (high : s.val < 1024 * bit)
    (exactRate : ℝ) (encloses : exactRate ≤ seconds s * 2 ^ e.val) :
    reciprocal.bits s e ⦃ bound => bound.val ≤ infinity ∧
      ∀ dt : U64, dt.val < infinity → dt.val ≤ bound.val → seconds dt * exactRate ≤ 1 ⦄ := by
  obtain ⟨m, normal⟩ := normalized s low high
  obtain ⟨bound, run, finite, fits⟩ := reciprocal_floor s e m normal
  rw [run, spec_ok]
  refine ⟨finite, fun dt live allowed => ?_⟩
  rw [← normal_value s m normal] at encloses
  exact le_trans (mul_le_mul_of_nonneg_left encloses (duration_nonneg dt))
    ((fits dt live).1.mp allowed)

end
/-- info: 'Navier.StepReciprocalCapture.bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bits_spec

/-- info: 'Navier.StepReciprocalCapture.code_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms code_range

/-- info: 'Navier.StepReciprocalCapture.reciprocal_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_floor

/-- info: 'Navier.StepReciprocalCapture.accepts_only_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepts_only_safe

end Navier.StepReciprocalCapture
