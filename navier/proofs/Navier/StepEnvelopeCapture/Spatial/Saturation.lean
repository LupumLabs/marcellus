import Navier.StepEnvelopeCapture.Spatial
import Navier.ExactSumCapture.Total
import Navier.ExactSumCapture.FaceTerms

/-! The scan clamps a rounded infinity to the largest finite
magnitude. Its signed extension is still nearest among finite words. -/

namespace Navier.StepEnvelopeCapture.Spatial

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Correct signedBy value_eq)
open Navier.SourceProofs

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (raw finite_iff overflow overflow_eq spacing spacing_pos)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (decoded_word)
open Navier.Semantics.BinaryEncoding (decode_strict_mono)
open Worker (negated negated_spec)

namespace Saturation

def largest : U64 := 9218868437227405311#u64

theorem finite : Word.exponent largest < 2047 := by decide

theorem largest_value : realValue largest = 2^1024 - 2^971 := by
  have digits : Word.magnitude largest = (2^53-1) * 2^2045 := by decide
  rw [value_eq, signedBy, if_neg (by decide), digits, Nat.cast_mul, Nat.cast_sub (by decide),
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_assoc]
  have unit : (2:ℝ)^2045 * spacing 0 = 2^971 := by
    rw [spacing, Nat.cast_zero, zero_sub, zpow_neg,
      show (2:ℝ)^(1074:ℤ) = 2^(1074:ℕ) from zpow_natCast 2 1074,
      ← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add]
  rw [unit, sub_mul, one_mul, ← pow_add]

theorem maximum (x : U64) (h : Word.exponent x < 2047) : |realValue x| ≤ realValue largest := by
  have le : raw x ≤ raw largest := by
    have bound : raw x < 9218868437227405312 := (finite_iff x).mp h
    change raw x ≤ 9218868437227405311
    omega
  have mag : Word.magnitude x ≤ Word.magnitude largest := by
    rcases le.eq_or_lt with eq | lt
    · have a := decoded_word x h
      rw [show x.val % 2^63 = largest.val % 2^63 from eq, decoded_word largest finite] at a
      exact (Option.some.inj a).symm.le
    · exact (decode_strict_mono (decoded_word x h) (decoded_word largest finite) lt).le
  rw [value_eq, value_eq, signedBy, signedBy, if_neg (by decide : ¬negative largest = true)]
  have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Word.magnitude x)) (spacing_pos 0).le
  have bound := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr mag) (spacing_pos 0).le
  split <;> simpa [abs_of_nonneg nonneg] using bound

def clamp (x : U64) : U64 :=
  if Word.exponent x < 2047 then x else if negative x then negated largest else largest

theorem clamp_finite (x : U64) : Word.exponent (clamp x) < 2047 := by
  unfold clamp
  split
  next h => exact h
  next => split <;> simpa only [(negated_spec _).1] using finite

theorem nearest {x : ℝ} {w : U64} (correct : Correct x (decide (x < 0)) w)
    (y : U64) (hy : Word.exponent y < 2047) :
    |x - realValue (clamp w)| ≤ |x - realValue y| := by
  rw [clamp]
  split
  next live => exact (correct.nearest live y hy).minimal
  next inf =>
    have far : overflow ≤ |x| := not_lt.mp (mt correct.finite.mpr inf)
    have edge : realValue largest ≤ overflow := by
      rw [largest_value, overflow_eq]
      exact sub_le_sub_left (pow_le_pow_right₀ (by norm_num) (by decide)) _
    have bound := maximum y hy
    simp only [correct.sign, decide_eq_true_eq]
    split
    next neg =>
      rw [abs_of_neg neg] at far
      rw [(negated_spec _).2, abs_of_nonpos (by linarith)]
      linarith [neg_le_abs (realValue y), neg_le_abs (x - realValue y)]
    next pos =>
      rw [abs_of_nonneg (not_lt.mp pos)] at far
      rw [abs_of_nonneg (by linarith)]
      linarith [le_abs_self (realValue y), le_abs_self (x - realValue y)]

theorem zero_value : realValue 0#u64 = 0 := by
  rw [value_eq, show Word.magnitude 0#u64 = 0 by decide]
  simp [signedBy]

/-- Extend the certified values to a total nearest projection. The
choice off the accumulator grid cannot change any measured endpoint. -/
private theorem select (x : ℝ) :
    ∃ w : U64, Word.exponent w < 2047 ∧
      (∀ y, Word.exponent y < 2047 → |x - realValue w| ≤ |x - realValue y|) ∧
      ∀ a, Correct x (decide (x < 0)) a → w = clamp a := by
  classical
  by_cases reached : ∃ a, Correct x (decide (x < 0)) a
  · obtain ⟨a, ha⟩ := reached
    exact ⟨_, clamp_finite a, nearest ha, fun b hb => congrArg clamp (ha.unique hb)⟩
  let embed : U64 → Fin (2^64) := fun w => ⟨w.val, w.hBounds⟩
  letI : Finite U64 := Finite.of_injective embed (fun a b h =>
    UScalar.eq_of_val_eq (congrArg Fin.val h))
  letI : Fintype U64 := Fintype.ofFinite U64
  let words := Finset.univ.filter (fun w : U64 => Word.exponent w < 2047)
  have mem (a : U64) : a ∈ words ↔ Word.exponent a < 2047 := by simp [words]
  obtain ⟨w, hw, best⟩ := words.exists_min_image (fun a => |x - realValue a|)
    ⟨largest, (mem _).mpr finite⟩
  exact ⟨w, (mem w).mp hw, fun y hy => best y ((mem _).mpr hy),
    fun a h => (reached ⟨a, h⟩).elim⟩

def rounding : Buoyancy.Rounding where
  round x := realValue (select x).choose
  zero := by
    have h := (select 0).choose_spec.2.1 0#u64 (by decide)
    simpa [zero_value] using h
  nearest x y := (select x).choose_spec.2.1 _ (select y).choose_spec.1

theorem measured {x : ℝ} {w : U64} (h : Correct x (decide (x < 0)) w) :
    rounding.round x = realValue (clamp w) :=
  congrArg realValue ((select x).choose_spec.2.2 w h)

theorem applied {x : ℝ} {w : U64} (h : Correct x (decide (x < 0)) w)
    (live : Word.exponent w < 2047) : rounding.round x = realValue w := by
  rw [measured h, clamp, if_pos live]

end Saturation

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Saturation.maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saturation.maximum

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Saturation.nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saturation.nearest

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Saturation.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saturation.measured

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Saturation.applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saturation.applied

end
end Navier.StepEnvelopeCapture.Spatial
