import Navier.StepEnvelopeCapture.Spatial.Saturation

/-! A scan takes the larger of the two absolute endpoint words and
decodes that finite word for the step envelope. -/

namespace Navier.StepEnvelopeCapture.Spatial

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Correct signedBy value_eq)
open Navier.SourceProofs

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (raw finite_iff spacing)
open Navier.StepReciprocalCapture (infinity seconds)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (decoded_word)

namespace Saturation

/-- `total().abs().min(f64::MAX)` for a result known not to be NaN. -/
def absolute (w : U64) : U64 :=
  UScalar.ofNatCore (min (raw w) largest.val)
    ((min_le_right _ _).trans_lt largest.hBounds)

theorem absolute_lt (w : U64) : (absolute w).val < infinity := by
  have eq : (absolute w).val = min (raw w) largest.val := UScalar.ofNatCore_val_eq _
  rw [eq]
  exact (min_le_right _ _).trans_lt (by decide)

theorem absolute_value (w : U64) : seconds (absolute w) = |realValue (clamp w)| := by
  have eq : (absolute w).val = min (raw w) largest.val := UScalar.ofNatCore_val_eq _
  have live : Word.exponent (absolute w) < 2047 :=
    (finite_iff _).mpr ((Nat.mod_le _ _).trans_lt (absolute_lt w))
  have abs_value (a : U64) : |realValue a| = seconds a := by
    rw [value_eq, signedBy, spacing, Nat.cast_zero, zero_sub, seconds]
    split <;> simp only [abs_neg, abs_of_nonneg (show 0 ≤ (Word.magnitude a:ℝ) * 2^(-1074:ℤ) by positivity)]
  rw [clamp]
  split
  next small =>
    have lo : raw w ≤ largest.val := by
      have : raw w < 9218868437227405312 := (finite_iff w).mp small
      change raw w ≤ 9218868437227405311
      omega
    have h := decoded_word (absolute w) live
    rw [eq, min_eq_left lo, Navier.ExactRoundCapture.raw, Nat.mod_mod, decoded_word w small] at h
    rw [abs_value, seconds, seconds, Option.some.inj h]
  next large =>
    have hi : largest.val ≤ raw w := by
      have : 9218868437227405312 ≤ raw w := not_lt.mp (mt (finite_iff w).mpr large)
      change 9218868437227405311 ≤ raw w
      omega
    have maxWord : absolute w = largest := UScalar.eq_of_val_eq (by rw [eq, min_eq_right hi])
    rw [maxWord]
    split
    · rw [(Worker.negated_spec _).2, abs_neg, abs_value]
    · rw [abs_value]

def peak (lo hi : U64) : U64 :=
  if seconds (absolute lo) ≤ seconds (absolute hi) then absolute hi else absolute lo

theorem peak_eq (lo hi : U64) :
    (peak lo hi).val < infinity ∧
    seconds (peak lo hi) = max |realValue (clamp lo)| |realValue (clamp hi)| := by
  rw [← absolute_value, ← absolute_value, peak]
  split
  next high => exact ⟨absolute_lt _, (max_eq_right high).symm⟩
  next low => exact ⟨absolute_lt _, (max_eq_left (not_le.mp low).le).symm⟩

/-- Produce the policy input and discharge its rounding and measurement
obligations from the two actual calls to `ExactSum::total`. -/
theorem measurement (lo hi offset : ℝ) {a b : U64}
    (ha : Correct (lo - offset) (decide (lo - offset < 0)) a)
    (hb : Correct (hi - offset) (decide (hi - offset < 0)) b) :
    ∃ p : Applied, p.low = lo ∧ p.high = hi ∧ p.offset = offset ∧ p.rounding = rounding ∧
      decode (peak a b) = ok p.reported.stored ∧
      ∀ (x : ℝ) (w : U64), lo ≤ x → x ≤ hi →
        Correct (x - offset) (decide (x - offset < 0)) w → Word.exponent w < 2047 →
        |realValue w| ≤ p.sample.value := by
  obtain ⟨finite, eq⟩ := peak_eq a b
  obtain ⟨m, call, value⟩ := magnitude (peak a b) finite
  let p : Applied := ⟨lo, hi, offset, rounding, m, by rw [value, eq, measured ha, measured hb]⟩
  refine ⟨p, rfl, rfl, rfl, rfl, call, ?_⟩
  intro x w lower upper correct live
  rw [← applied correct live]
  exact p.face lower upper

end Saturation

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Saturation.absolute_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saturation.absolute_value

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Saturation.peak_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saturation.peak_eq

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Saturation.measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saturation.measurement

end
end Navier.StepEnvelopeCapture.Spatial
