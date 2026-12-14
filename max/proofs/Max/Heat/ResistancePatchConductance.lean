import Max.Generated.ResistancePatchSource
import Max.Arithmetic.CompactBinary64
import Mathlib.Tactic.FieldSimp

/-! Exact binding of the conductance counts to the original binary64 words. -/

namespace Max.ResistancePatchConductance

open Aeneas Aeneas.Std Result WP
open MaxResistancePatchSource.resistance_patch
open Max.CompactBinary64 (FiniteWord valueUnits isNegative magnitudeCode magnitudeCode_eq)

set_option autoImplicit false

theorem matches_bounds (bits : U64) (count q : U32)
    (accepted : conductance.matches bits count q = ok true) :
    0 < count.val ∧ count.val ≤ 2 ^ 23 ∧ q.val ≤ 31 := by
  unfold conductance.matches at accepted
  split at accepted
  · simp at accepted
  · rename_i nonzero
    split at accepted
    · simp at accepted
    · rename_i countBound
      split at accepted
      · simp at accepted
      · rename_i exponentBound
        have positive : 0 < count.val :=
          Nat.pos_of_ne_zero (fun h => nonzero (UScalar.eq_of_val_eq h))
        have countFits : ¬ (2 : Nat) ^ 23 < count.val :=
          fun h => countBound ((UScalar.lt_equiv _ _).mpr h)
        have qFits : ¬ (31 : Nat) < q.val :=
          fun h => exponentBound ((UScalar.lt_equiv _ _).mpr h)
        exact ⟨positive, Nat.le_of_not_gt countFits, Nat.le_of_not_gt qFits⟩

private theorem radix_val : conductance.RADIX.val = 2 ^ 52 := by
  rw [conductance.RADIX.eq_1]
  rfl

private theorem matches_word_spec (bits : U64) (count q : U32)
    (nonzero : 0 < count.val) (countBound : count.val ≤ 2 ^ 23) (qBound : q.val ≤ 31) :
    conductance.matches bits count q ⦃ yes => yes = true →
      let exp := bits.val / 2 ^ 52
      1023 ≤ exp + q.val ∧ exp + q.val ≤ 1046 ∧
      count.val * 2 ^ (1075 - (exp + q.val)) = 2 ^ 52 + bits.val % 2 ^ 52 ⦄ := by
  have countNe : count ≠ 0#u32 := fun h => (Nat.ne_of_gt nonzero) (UScalar.val_eq_of_eq h)
  have countFits : ¬ count > 8388608#u32 :=
    fun h => (Nat.not_lt.mpr countBound) ((UScalar.lt_equiv _ _).mp h)
  have qFits : ¬ q > 31#u32 :=
    fun h => (Nat.not_lt.mpr qBound) ((UScalar.lt_equiv _ _).mp h)
  simp only [conductance.matches, countNe, countFits, qFits, if_false]
  have radixNonzero : conductance.RADIX.val ≠ 0 := by rw [radix_val]; decide
  step as ⟨exp, expVal⟩
  step as ⟨q64, qCast⟩
  have qVal : q64.val = q.val := qCast ▸ UScalar.cast_val_mod_pow_greater_numBits_eq .U64 q (by decide)
  have quotientBound : exp.val < 4096 := by
    rw [expVal, radix_val]
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    exact bits.bv.isLt
  step as ⟨adjusted, adjustedVal⟩
  by_cases lower : adjusted < 1023#u64
  · simp [lower]
  simp only [lower, if_false]
  by_cases upper : adjusted > 1046#u64
  · simp [upper]
  simp only [upper, if_false]
  have lowerVal : 1023 ≤ adjusted.val :=
    Nat.le_of_not_gt fun h => lower ((UScalar.lt_equiv _ _).mpr h)
  have upperVal : adjusted.val ≤ 1046 :=
    Nat.le_of_not_gt fun h => upper ((UScalar.lt_equiv _ _).mpr h)
  step as ⟨fraction, fractionVal⟩
  have fractionBound : fraction.val < 2 ^ 52 := by
    rw [fractionVal, radix_val]
    exact Nat.mod_lt _ (by decide)
  have significandFits : conductance.RADIX.val + fraction.val ≤ U64.max := by
    rw [radix_val, U64.max_eq]
    omega
  step as ⟨significand, significandVal⟩
  have subFits : adjusted.val ≤ (1075#u64 : U64).val := upperVal.trans (by decide)
  step as ⟨shift, shiftVal, _⟩
  change shift.val = 1075 - adjusted.val at shiftVal
  have shiftBound : shift.val ≤ 52 := by rw [shiftVal]; omega
  step as ⟨scale, scaleVal, _⟩
  have powBound : 2 ^ shift.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have scaleExact : scale.val = 2 ^ shift.val := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul, U64.size, U64.numBits, UScalarTy.U64_numBits_eq,
      Nat.mod_eq_of_lt powBound] using scaleVal
  step as ⟨countWide, countCast⟩
  step as ⟨scaleWide, scaleCast⟩
  have countWideVal : countWide.val = count.val :=
    countCast ▸ UScalar.cast_val_mod_pow_greater_numBits_eq .U128 count (by decide)
  have scaleWideVal : scaleWide.val = scale.val :=
    scaleCast ▸ UScalar.cast_val_mod_pow_greater_numBits_eq .U128 scale (by decide)
  have productBound : countWide.val * scaleWide.val ≤ 2 ^ 75 := by
    rw [countWideVal, scaleWideVal, scaleExact, show (2 : Nat) ^ 75 = 2 ^ 23 * 2 ^ 52 by decide]
    exact Nat.mul_le_mul countBound (Nat.pow_le_pow_right (by decide) shiftBound)
  step as ⟨product, productVal⟩
  step as ⟨significandWide, significandCast⟩
  have significandWideVal : significandWide.val = significand.val :=
    significandCast ▸ UScalar.cast_val_mod_pow_greater_numBits_eq .U128 significand (by decide)
  simp only [UScalar.eq_equiv, decide_eq_true_eq]
  intro equal
  rw [productVal, countWideVal, scaleWideVal, scaleExact, shiftVal, significandWideVal,
    significandVal, fractionVal, adjustedVal, expVal, qVal, radix_val] at equal
  rw [adjustedVal, expVal, qVal, radix_val] at lowerVal upperVal
  exact ⟨lowerVal, upperVal, equal⟩

theorem matches_sound (bits : U64) (count q : U32)
    (accepted : conductance.matches bits count q = ok true) :
    FiniteWord bits ∧ (valueUnits bits : ℚ) / (2 ^ 1074 : ℚ) = (count.val : ℚ) / (2 ^ q.val : ℚ) := by
  obtain ⟨countPositive, countBound, qBound⟩ := matches_bounds bits count q accepted
  obtain ⟨yes, ran, expected⟩ := spec_imp_exists (matches_word_spec bits count q countPositive countBound qBound)
  have yesTrue : yes = true := by rw [ran] at accepted; simpa using accepted
  let exponent := bits.val / 2 ^ 52
  obtain ⟨lower, upper, mantissa⟩ := expected yesTrue
  change 1023 ≤ exponent + q.val at lower
  change exponent + q.val ≤ 1046 at upper
  change count.val * 2 ^ (1075 - (exponent + q.val)) =
    2 ^ 52 + bits.val % 2 ^ 52 at mantissa
  have exponentPositive : 0 < exponent := by omega
  have exponentSmall : exponent < 2047 := by omega
  have exponentBound : bits.val < 2047 * 2 ^ 52 := (Nat.div_lt_iff_lt_mul (by decide)).mp exponentSmall
  have signBound : bits.val < 2 ^ 63 := exponentBound.trans (by decide)
  have sign : isNegative bits = false := by
    cases hs : isNegative bits
    · rfl
    · exact False.elim ((Nat.not_le_of_gt signBound) (BitVec.toNat_ge_of_msb_true hs))
  have code : magnitudeCode bits = bits.val := by rw [magnitudeCode_eq, Nat.mod_eq_of_lt signBound]
  constructor
  · change magnitudeCode bits < 2047 * 2 ^ 52
    rwa [code]
  · have valueNonnegative : 0 ≤ valueUnits bits := by simp [valueUnits, sign]
    have exactUnits : (valueUnits bits).natAbs = (2 ^ 52 + bits.val % 2 ^ 52) * 2 ^ (exponent - 1) := by
      rw [Max.CompactBinary64.natAbs_valueUnits_fields]
      rw [show bits.val / 2 ^ 52 = exponent by rfl, Nat.mod_eq_of_lt (show exponent < 2 ^ 11 by omega)]
      simp [Nat.ne_of_gt exponentPositive]
    have balance : 1075 - (exponent + q.val) + (exponent - 1) = 1074 - q.val := by omega
    have value : (valueUnits bits : ℚ) = (count.val : ℚ) * 2 ^ (1074 - q.val) := by
      rw [← Int.natAbs_of_nonneg valueNonnegative, exactUnits, ← mantissa, Nat.mul_assoc,
        ← Nat.pow_add, balance]
      push_cast
      rfl
    have combine : (2 : ℚ) ^ (1074 - q.val) * 2 ^ q.val = 2 ^ 1074 := by
      rw [← pow_add, Nat.sub_add_cancel (show q.val ≤ 1074 by omega)]
    rw [value]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_assoc, combine]

end Max.ResistancePatchConductance
