import Navier.ExactRoundCapture.Correct

/-! Two signed results meeting the same global rounding specification have identical bits. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (negative realValue)
open Navier.SourceProofs.Word (exponent)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (decoded_word)

private theorem fields (w : U64) :
    w.val = (if negative w then 2^63 else 0) + raw w := by
  have bound : w.val < 2^64 := w.hBounds
  simp only [negative, decide_eq_true_eq, raw]
  split <;> omega

private theorem ordered {a b : U64} (fa : exponent a < 2047) (fb : exponent b < 2047)
    (same : negative a = negative b) (lt : a.val < b.val) :
    if negative a then realValue b < realValue a else realValue a < realValue b := by
  have rawLt : raw a < raw b := by
    have ha := fields a
    rw [same] at ha
    have hb := fields b
    omega
  have mag := decode_strict_mono (decoded_word a fa) (decoded_word b fb) rawLt
  have le := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr mag) (spacing_pos 0)
  rw [value_eq a, value_eq b, same]
  cases negative b <;> simp [signedBy, le]

private theorem inside {x y z v : ℝ} (lt : y < v) (gt : v < z)
    (left : |x - y| ≤ |x - v|) (right : |x - z| ≤ |x - v|) : False := by
  rcases le_total v x with lo | hi
  · rw [abs_of_nonneg (sub_nonneg.mpr lo)] at left
    linarith [le_abs_self (x - y)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hi)] at right
    linarith [neg_le_abs (x - z)]

private theorem adjacent {a b : U64} (fa : exponent a < 2047) (fb : exponent b < 2047)
    (same : negative a = negative b) (gap : a.val + 1 < b.val) :
    ∃ c : U64, exponent c < 2047 ∧
      ((realValue a < realValue c ∧ realValue c < realValue b) ∨
        (realValue b < realValue c ∧ realValue c < realValue a)) := by
  let c : U64 := UScalar.ofNatCore (a.val + 1) (gap.trans b.hBounds)
  have step : c.val = a.val + 1 := UScalar.ofNatCore_val_eq _
  have sc : negative a = negative c := by
    simp only [negative, decide_eq_decide, step] at same ⊢
    omega
  have cs := sc.symm.trans same
  have fc : exponent c < 2047 := by
    have hc := fields c
    rw [cs] at hc
    have hb := fields b
    exact (finite_iff c).mpr (lt_trans (show raw c < raw b by omega) ((finite_iff b).mp fb))
  have l := ordered fa fc sc (by omega)
  have r := ordered fc fb cs (by omega)
  rw [sc] at l
  refine ⟨c, fc, ?_⟩
  split at l <;> rename_i h
  · exact Or.inr ⟨by rwa [if_pos h] at r, l⟩
  · exact Or.inl ⟨l, by rwa [if_neg h] at r⟩

private theorem no_second {x : ℝ} {neg : Bool} {a b : U64}
    (ha : Correct x neg a) (hb : Correct x neg b) (lt : a.val < b.val) : False := by
  have same := ha.sign.trans hb.sign.symm
  have small : |x| < overflow := by
    by_contra! over
    have left := fields a
    have right := fields b
    rw [same, ha.infinite.mpr over] at left
    rw [hb.infinite.mpr over] at right
    omega
  have fa := ha.finite.mpr small
  have fb := hb.finite.mpr small
  have ab := ha.nearest fa b fb
  have ba := hb.nearest fb a fa
  have eq := le_antisymm ab.minimal ba.minimal
  have distinct : realValue a ≠ realValue b := by
    have ord := ordered fa fb same lt
    split at ord
    · exact ord.ne'
    · exact ord.ne
  have evenA := (ab.even eq).resolve_left distinct
  have evenB := (ba.even eq.symm).resolve_left distinct.symm
  obtain ⟨c, fc, order⟩ := adjacent fa fb same (by omega)
  have left := (ha.nearest fa c fc).minimal
  have right := (hb.nearest fb c fc).minimal
  rcases order with ⟨l, r⟩ | ⟨l, r⟩
  · exact inside l r left right
  · exact inside l r right left

/-- Distinct finite choices could only tie at adjacent words. Their low
bits have opposite parity. Zero and infinity also have a fixed sign. -/
theorem Correct.unique {x : ℝ} {neg : Bool} {a b : U64}
    (ha : Correct x neg a) (hb : Correct x neg b) : a = b := by
  apply UScalar.eq_of_val_eq
  exact le_antisymm (le_of_not_gt (no_second hb ha)) (le_of_not_gt (no_second ha hb))

/-- info: 'Navier.ExactRoundCapture.Correct.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Correct.unique

end
end Navier.ExactRoundCapture
