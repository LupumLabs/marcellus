import Navier.XPatchPressureStencilCapture.Funs
import Navier.Stokes3DyadicProductCapture.RoundLow
import Navier.Stokes3DyadicProductCapture.IntervalProduct

open Aeneas Aeneas.Std Result
open NavierXPatchPressureStencilCapture
open Navier.Stokes3DyadicAddMath
open NavierStokes3DyadicShiftCapture (NormalizedWord value)
open NavierStokes3DyadicProductCapture (round_low_returns upward wordMeaning NormalizedEndpoints)

namespace Navier.XPatchPressureStencilCapture.Integer

open cartesian.stokes3.certificate.dyadic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem no_dropped_bits (n : Nat) (small : n < 2 ^ 120) : droppedBits n = 0 := by
  by_cases zero : n = 0
  · simp [droppedBits, bitLength, zero]
  · have log := Nat.log_lt_of_lt_pow zero small
    unfold droppedBits bitLength
    rw [if_neg zero]
    omega

private theorem exact_word (n : Nat) (negative up : Bool) (small : n < 2 ^ 120) :
    ∃ mantissa exponent, roundWords 0 n negative up false = some (mantissa, exponent) ∧
      (if mantissa = 0 then exponent = 0 else NormalMantissa mantissa) ∧
      dyadicValue mantissa exponent = signed negative (n : ℚ) := by
  have noDrop := no_dropped_bits n small
  have bumped : bumpedMagnitude negative up n false = n := by
    simp [bumpedMagnitude, keptMagnitude, bumpsMagnitude, lostBits, noDrop, Nat.mod_one]
  have spec := round_words_spec 0 n negative up false 0 (by decide) (by decide)
    (lt_of_lt_of_le small (by decide)) (by simp) (by simp [Fractions])
  by_cases zero : n = 0
  · have called : roundWords 0 n negative up false = some (0, 0) := by
      unfold roundWords
      dsimp only
      rw [bumped, if_pos zero]
    exact ⟨0, 0, called, by simp, by simp [dyadicValue, signed, zero]⟩
  · have noCarry : carryBit n = 0 := if_neg (Nat.ne_of_lt small)
    have lifted : normalizeLift n ≤ 120 := Nat.sub_le _ _
    have exponentEq : packedExponent 0 n n = -(normalizeLift n : ℤ) := by
      simp [packedExponent, noDrop, noCarry]
    have inside : -(2 ^ 31) ≤ packedExponent 0 n n ∧ packedExponent 0 n n < 2 ^ 31 := by
      rw [exponentEq]
      omega
    have called : roundWords 0 n negative up false =
        some (dyadicMantissa negative (packedMantissa n), packedExponent 0 n n) := by
      unfold roundWords
      dsimp only
      rw [bumped, if_neg zero, if_pos inside]
    rw [called] at spec
    refine ⟨_, _, called, spec.1, ?_⟩
    rw [pack_value, noDrop]
    simp

private theorem round_small (n : U128) (negative : Bool) (direction : Direction)
    (small : n.val < 2 ^ 120) :
    ∃ output, Dyadic.round negative (0#u128, n) 0#i64 false direction = ok (.Ok output) ∧
      NormalizedWord output.mantissa output.exponent ∧ value output = signed negative (n.val : ℚ) := by
  obtain ⟨returned, called, meaning⟩ := round_low_returns negative false n 0#i64 direction
    (lt_of_lt_of_le small (by decide)) (by simp) (by decide) (by decide)
  obtain ⟨m, e, exactWords, normal, numeric⟩ := exact_word n.val negative (upward direction) small
  change wordMeaning (roundWords 0 n.val negative (upward direction) false) returned at meaning
  rw [exactWords] at meaning
  obtain ⟨output, same, mEq, eEq⟩ := meaning
  refine ⟨output, same ▸ called, ?_, ?_⟩
  · simpa only [NormalizedWord, mEq, eEq, NormalMantissa] using normal
  · simpa only [value, mEq, eEq, dyadicValue] using numeric

private theorem sign_abs (integer : ℤ) :
    signed (decide (integer < 0)) (integer.natAbs : ℚ) = (integer : ℚ) := by
  cases integer <;> simp [signed]

/-- The emitted integer normalizer is exact when no magnitude bits are lost. -/
theorem dyadic_integer_exact (input : I128) (direction : Direction)
    (small : input.val.natAbs < 2 ^ 120) :
    ∃ output, Dyadic.integer input direction = ok (.Ok output) ∧
      NormalizedWord output.mantissa output.exponent ∧ value output = (input.val : ℚ) := by
  let magnitude : U128 := ⟨BitVec.ofNat 128 input.val.natAbs⟩
  have absoluteCall : core.num.I128.unsigned_abs input = ok magnitude := rfl
  have magnitudeValue : magnitude.val = input.val.natAbs := by
    change (BitVec.ofNat 128 input.val.natAbs).toNat = input.val.natAbs
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le small (by decide))]
  have signEq : decide (input < 0#i128) = decide (input.val < 0) := by
    have equivalent : input < 0#i128 ↔ input.val < 0 := by scalar_tac
    by_cases negative : input.val < 0
    · simp [negative, equivalent.mpr negative]
    · simp [negative, mt equivalent.mp negative]
  obtain ⟨output, called, normal, denoted⟩ := round_small magnitude (decide (input < 0#i128))
    direction (magnitudeValue.symm ▸ small)
  refine ⟨output, ?_, normal, ?_⟩
  · simp only [Dyadic.integer, absoluteCall, bind_tc_ok, called]
  · simpa only [magnitudeValue, signEq, sign_abs] using denoted

theorem enclosure_integer_exact (input : I128) (small : input.val.natAbs < 2 ^ 120) :
    ∃ output, Enclosure.integer input = ok (.Ok output) ∧ NormalizedEndpoints output ∧
      value output.lo = (input.val : ℚ) ∧ value output.hi = (input.val : ℚ) := by
  obtain ⟨lo, loCall, loNormal, loValue⟩ := dyadic_integer_exact input .Down small
  obtain ⟨hi, hiCall, hiNormal, hiValue⟩ := dyadic_integer_exact input .Up small
  refine ⟨⟨lo, hi⟩, ?_, ⟨loNormal, hiNormal⟩, loValue, hiValue⟩
  simp only [Enclosure.integer, loCall, hiCall, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

end Navier.XPatchPressureStencilCapture.Integer

/-- info: 'Navier.XPatchPressureStencilCapture.Integer.enclosure_integer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureStencilCapture.Integer.enclosure_integer_exact
