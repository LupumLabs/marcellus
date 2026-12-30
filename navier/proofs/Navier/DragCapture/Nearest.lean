import Navier.DragCapture.Peak
import Navier.StepEnvelopeCapture.Rescan

/-! Supply the drag ceiling with nearest-rounding witnesses, including
comparison with the virtual next grid point at the top of binary64. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture (realValue negative)
open Navier.ExactRoundCapture
open Navier.StepReciprocalCapture (seconds infinity bit)
open Navier.StepSignificandCapture.Drag (velocity unit)
open Navier.SourceProofs.Word (exponent)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (unsigned unsigned_value unsigned_magnitude)
open Navier.Semantics.BinaryEncoding (Valid)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

theorem velocity_eq (w : U64) : velocity w = realValue w := by
  rw [velocity, Navier.SourceProofs.Arithmetic.Signed.signedWord, value_eq,
    negative, signedBy, unit, spacing, pow_zero, one_mul, Nat.cast_zero, zero_sub]
  split <;> simp_all

theorem absolute_eq (w : U64) : seconds (unsigned w) = |realValue w| := by
  rw [value_eq, signedBy, spacing, Nat.cast_zero, zero_sub, seconds, unsigned_magnitude]
  split <;> simp only [abs_neg, abs_of_nonneg (show 0 ≤
    (Navier.SourceProofs.Word.magnitude w:ℝ) * 2^(-1074:ℤ) by positivity)]

theorem live {w : U64} (finite : exponent w < 2047) : (unsigned w).val < infinity := by
  rw [unsigned_value]
  exact (finite_iff _).mp finite

theorem nearest {x : ℝ} {z : Bool} {w : U64}
    (ok : Correct x (resultSign x z) w) (finite : exponent w < 2047) :
    StepSignificandCapture.Drag.Nearest |x| (unsigned w) := by
  refine ⟨live finite, ?_⟩
  intro i q top lo hi
  have valid : Valid .binary64 i q := ⟨top, hi, or_iff_not_imp_left.mpr
    (fun nonzero => lo (Nat.pos_of_ne_zero nonzero))⟩
  have unitEq : unit i = spacing i := by
    rw [spacing_mul 0 i (Nat.zero_le _), Nat.sub_zero, spacing, Nat.cast_zero, zero_sub, unit]
  have chosen : Rounded |x| (resultSign x z) w := by
    rw [← nearestEven_iff.mpr ok]
    exact (rounded_exists |x| (resultSign x z) (abs_nonneg x)).choose_spec
  cases chosen with
  | lattice s n lattice _ lower _ near encoding =>
    have value : seconds (unsigned w) = n * spacing s := by
      rw [absolute_eq, encoded_value lattice (raw_eq lattice encoding) finite, signedBy]
      split <;> simp only [abs_neg, abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg n) (spacing_pos s).le)]
    rw [value, unitEq]
    exact (near.compare lower valid).minimal
  | beyond huge =>
    have small := ok.finite.mp finite
    rw [overflow_eq] at small
    exact False.elim ((lt_irrefl _) (small.trans_le
      ((sub_le_self _ (by positivity)).trans huge)))

theorem nearest_pull (b : Block) (f : Face) (hf : f ∈ b.held.val)
    (ok : exponent (pull b.field f) < 2047) :
    let d := unsigned (Op.sub.word f.velocity (speed b.field f))
    StepSignificandCapture.Drag.Nearest
      |velocity f.velocity - velocity (speed b.field f)| d ∧
    StepSignificandCapture.Drag.Nearest (realValue f.rate * seconds d)
      (unsigned (pull b.field f)) := by
  have pos := (b.valid f hf).2.2.2
  unfold pull at ok
  have valid := (Op.operands ok).2
  have subRounded := nearest (Op.observed valid) valid
  have mulRounded := nearest (Op.observed ok) ok
  dsimp only
  constructor
  · rw [velocity_eq, velocity_eq]
    exact subRounded
  · rw [absolute_eq]
    rw [Op.exact, Op.eval, abs_mul, abs_of_pos pos] at mulRounded
    exact mulRounded

end
end Navier.DragCapture
