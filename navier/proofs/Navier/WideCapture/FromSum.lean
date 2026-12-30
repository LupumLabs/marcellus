import Navier.WideCapture.Split
import Navier.ExactRoundCapture.Extended

/-! From a finite Kulisch accumulator to one extended significand. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (spacing errorBound)
open Navier.ExactRoundCapture.Extended (Scaled)
open Navier.ExactSumCapture.Worker (Acc Good)
open Navier.ExactSumCapture.Stage (NormalDigits)
open NavierExactSumCapture

/-- The normalized result has one relative rounding error, even when
the exact row is smaller than the least subnormal or exceeds MAX. -/
structure Rounded (x : ℝ) (pair : U64 × I32) : Prop where
  normal : NormalDigits pair.1 pair.2
  sign : negative pair.1 = decide (x < 0)
  error : |realValue pair.1 * 2^pair.2.val - x| ≤ |x| / 2^53

private theorem finite {x : ℝ} {neg : Bool} {y : U64} {k : I64} (h : Scaled x neg y k) :
    exponent y < 2047 :=
  h.rounded.finite.mpr (h.unit.trans (by
    rw [Navier.ExactRoundCapture.overflow_eq]
    norm_num))

private theorem relative {x : ℝ} {neg : Bool} {y : U64} {k : I64} (h : Scaled x neg y k) :
    |realValue y - x / 2^k.val| ≤ |x / 2^k.val| / 2^53 := by
  rcases h.grid with zero | far
  · have nearest := (h.rounded.nearest (finite h) 0#u64 (by decide)).minimal
    have z : realValue 0#u64 = 0 := by
      rw [Navier.ExactRoundCapture.value_eq, show magnitude 0#u64 = 0 by decide]
      simp [signedBy]
    rw [zero, z, zero_div, zero_sub, abs_neg, sub_zero, abs_zero] at nearest
    simpa only [zero, zero_div, sub_zero, abs_zero] using nearest
  apply (h.rounded.error (finite h)).trans
  rw [errorBound]
  apply max_le _ le_rfl
  have size : 1 / (2:ℝ)^64 ≤ |x / 2^k.val| := (div_le_iff₀ (by positivity)).mpr far
  apply le_trans _ (div_le_div_of_nonneg_right size (by positivity : (0:ℝ) ≤ 2^53))
  norm_num [spacing]

private theorem restore {x : ℝ} {y : U64} {k : I64} (h : Scaled x (decide (x < 0)) y k) :
    normalize.split y k ⦃ pair => Rounded x pair ⦄ := by
  have hf := finite h
  have room : InRange y k := by
    have shift := h.power
    by_cases zero : magnitude y = 0
    · exact Or.inl zero
    right
    rw [total, binade]
    split
    next hz =>
      rw [magnitude, if_pos hz] at zero
      have bound := Nat.log_lt_of_lt_pow zero (Navier.SourceProofs.Word.fraction_bound y)
      omega
    next => omega
  obtain ⟨⟨digits, power⟩, call, norm, sign, eq⟩ :=
    spec_imp_exists (exact_in_range y k hf room)
  rw [call, spec_ok]
  refine ⟨norm, sign.trans h.rounded.sign, ?_⟩
  change |realValue digits * 2^power.val - x| ≤ _
  change realValue digits * 2^power.val = _ at eq
  have pos := zpow_pos (by norm_num : (0:ℝ) < 2) k.val
  have e := mul_le_mul_of_nonneg_right (relative h) pos.le
  rw [eq, show realValue y * 2^k.val - x = (realValue y - x / 2^k.val) * 2^k.val by
    rw [sub_mul, div_mul_cancel₀ _ pos.ne'], abs_mul, abs_of_pos pos]
  rwa [abs_div, abs_of_pos pos, div_right_comm, div_mul_cancel₀ _ pos.ne'] at e

def fromSum (acc : Acc) (buf : Storage) : Result (U64 × I32) := do
  let (m, _) ← kulisch.magnitude acc.2 acc.1 buf
  let (word, shift) ← NavierExactRoundCapture.rounding.extended m.words m.base m.negative
  normalize.split word shift

theorem from_sum (acc : Acc) (buf : Storage) (good : Good acc) :
    fromSum acc buf ⦃ p => Rounded (Worker.amount acc / 2^4352) p ⦄ := by
  obtain ⟨⟨m, _⟩, magnitude, rep⟩ := spec_imp_exists (magnitude_spec acc.2 acc.1 buf good)
  change Represents _ _ m at rep
  obtain ⟨⟨word, shift⟩, convert, scaled⟩ := spec_imp_exists
    (Navier.ExactRoundCapture.Extended.extended _ _ _ rep.width rep.bit.1 rep.bit.2)
  change Scaled (signedBy m.negative (Navier.ExactRoundCapture.amount m.words m.base.val 0))
    m.negative word shift at scaled
  rw [rep.exact, rep.sign, sign_of_stored] at scaled
  simp! only [fromSum, magnitude, convert, bind_tc_ok]
  exact restore scaled

/-- info: 'Navier.WideCapture.from_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_sum

end
end Navier.WideCapture
