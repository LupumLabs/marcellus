import Navier.PoissonCapture.Funs
import Navier.ProbeCapture.Weights
import Navier.ExactSumCapture.FaceTerms

/-! A tiny input can round to zero if normalized before dividing by a
small eigenvalue. On the normal output range, either selected order
has relative error at most three unit roundoffs for the supplied words. -/

namespace Navier.PoissonCapture.Binary

open Aeneas Aeneas.Std Result WP NavierPoissonCapture
open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (Correct Op overflow overflow_eq errorBound spacing)
open Navier.ProbeCapture (Finite cp byte interval)
open Navier.ExactSumCapture.Worker (negated negated_spec)
open Navier.SourceProofs.Word (magnitude)
open Navier.ExactSumCapture (negative)
open Navier.ExactRoundCapture (value_eq integer signedBy nearestEven)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

def mul : core.ops.arith.Mul U64 U64 U64 := ⟨fun x y => ok (Op.mul.word x y)⟩
def div : core.ops.arith.Div U64 U64 U64 := ⟨fun x y => ok (Op.div.word x y)⟩

def normal : ℝ := 1 / 2^1022
def cutoff : ℝ := 1 / 2^958
def tiny (x : U64) : Result Bool := ok (decide (|realValue x| < cutoff))

def neg : core.ops.arith.Neg U64 U64 := ⟨fun x => ok (negated x)⟩

theorem threshold : realValue 292733975779082240#u64 = cutoff := by
  rw [value_eq, show magnitude 292733975779082240#u64 = 2^116 by decide,
    show negative 292733975779082240#u64 = false by decide]
  norm_num [signedBy, spacing, cutoff]

theorem scale {n : U64} (f : Finite n) (lower : 1 ≤ realValue n) (upper : realValue n ≤ 2^64) :
    mode.scale byte neg div n ⦃ s =>
      Finite s ∧ 1 / 2^64 ≤ |realValue s| ∧ |realValue s| ≤ 1 ∧ realValue s < 0 ⦄ := by
  let a := nearestEven 1 false
  let b := 4318952042648305664#u64
  have base : Finite a ∧ realValue a = 1 := by
    simpa only [a, Navier.ProbeCapture.Finite, Nat.cast_one] using integer 1 (by decide)
  have fb : Finite b := by unfold Navier.ProbeCapture.Finite; decide
  have val : realValue b = 1 / 2^64 := by
    rw [value_eq, show magnitude b = 2^1010 by decide, show negative b = false by decide]
    norm_num [signedBy, spacing]
  have flip (w : U64) (hw : Finite w) : Finite (negated w) := by
    unfold Navier.ProbeCapture.Finite
    rw [(negated_spec w).1]
    exact hw
  have pos := zero_lt_one.trans_le lower
  have low : realValue (negated a) ≤ realValue (negated a) / realValue n := by
    rw [(negated_spec a).2, base.2, neg_div, neg_le_neg_iff]
    exact (div_le_one pos).mpr lower
  have high : realValue (negated a) / realValue n ≤ realValue (negated b) := by
    rw [(negated_spec a).2, (negated_spec b).2, base.2, val, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le pos upper
  obtain ⟨finite, l, h⟩ := interval (flip a base.1) (flip b fb) low high
    (Op.div.correct (negated a) n (flip a base.1) f (.inr pos.ne'))
  rw [(negated_spec a).2, base.2] at l
  rw [(negated_spec b).2, val] at h
  have sign := h.trans_lt (by norm_num : -(1 / (2:ℝ)^64) < 0)
  have one : byte.from 1#u8 = ok a := by simp [byte, a, show (1#u8).val = 1 by rfl]
  simp only [mode.scale, one, neg, div, bind_tc_ok, spec_ok, abs_of_neg sign]
  exact ⟨finite, by linarith, by linarith, sign⟩

def Accurate (exact : ℝ) (w : U64) : Prop :=
  Finite w ∧ realValue w ≠ 0 ∧ |realValue w - exact| ≤ 3 * |exact| / 2^53

private theorem absolute : spacing 0 / 2 = normal / 2^53 := by
  norm_num [spacing, normal]

private theorem two_rounds {x c : ℝ} {a b : U64} {sa sb : Bool}
    (lo : normal ≤ |x|) (hi : |x| < overflow)
    (low : normal ≤ |x * c|) (high : |x * c| ≤ 2^1023)
    (first : Correct x sa a) (last : Correct (realValue a * c) sb b) :
    Accurate (x * c) b := by
  have positive : 0 < |x * c| := lt_of_lt_of_le (by norm_num [normal]) low
  have step := first.error (first.finite.mpr hi)
  rw [errorBound, absolute, max_eq_right (div_le_div_of_nonneg_right lo (by positivity))] at step
  have carry : |realValue a * c - x * c| ≤ |x * c| / 2^53 := by
    rw [← sub_mul, abs_mul, abs_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right step (abs_nonneg _)
  have size : |realValue a * c| ≤ 3 / 2 * |x * c| := by
    have h := abs_sub_abs_le_abs_sub (realValue a * c) (x * c)
    linarith
  have finite : Finite b := by
    apply last.finite.mpr
    rw [overflow_eq]
    exact size.trans_lt ((mul_le_mul_of_nonneg_left high (by norm_num : (0:ℝ) ≤ 3/2)).trans_lt
      (by norm_num))
  have finish := last.error finite
  have bound : errorBound (realValue a * c) ≤ 2 * |x * c| / 2^53 := by
    rw [errorBound, absolute]
    exact max_le (by linarith) (by linarith)
  have final : |realValue b - x * c| ≤ 3 * |x * c| / 2^53 := by
    have tri := abs_sub_le (realValue b) (realValue a * c) (x * c)
    linarith
  refine ⟨finite, ?_, final⟩
  intro zero
  rw [zero, zero_sub, abs_neg] at final
  linarith

theorem solve {z s e : U64} (fz : Finite z) (fs : Finite s) (fe : Finite e)
    (hs : 1 / 2^64 ≤ |realValue s|) (size : |realValue s| ≤ 1)
    (he : normal ≤ realValue e)
    (low : normal ≤ |realValue z * realValue s / realValue e|)
    (high : |realValue z * realValue s / realValue e| ≤ 2^1023) :
    mode.solve cp mul div (BuiltinFn _ _) z s e tiny
      ⦃ w => Accurate (realValue z * realValue s / realValue e) w ⦄ := by
  have pos : 0 < realValue e := lt_of_lt_of_le (by norm_num [normal]) he
  simp only [mode.solve, BuiltinFn, mul, div, tiny, bind_tc_ok, decide_eq_true_eq]
  split
  next small =>
    have eq : realValue z * realValue s / realValue e =
        realValue s / realValue e * realValue z := by ring
    rw [eq] at low high
    have lo : normal ≤ |realValue s / realValue e| := by
      rw [abs_mul] at low
      exact low.trans (mul_le_of_le_one_right (abs_nonneg _) (small.le.trans (by norm_num [cutoff])))
    have hi : |realValue s / realValue e| < overflow := by
      rw [abs_div, abs_of_pos pos, overflow_eq]
      apply (div_le_div_of_nonneg_right size pos.le).trans_lt
      exact (one_div_le_one_div_of_le (by norm_num [normal]) he).trans_lt (by norm_num [normal])
    have first := Op.div.correct s e fs fe (.inr pos.ne')
    have last := Op.mul.correct z _ fz (first.finite.mpr hi) (.inl (by decide))
    simp only [Op.exact, Op.eval] at last
    rw [mul_comm (realValue z)] at last
    rw [spec_ok, eq]
    exact two_rounds lo hi low high first last
  next large =>
    have lo : normal ≤ |realValue z * realValue s| := by
      rw [abs_mul]
      exact le_trans (by norm_num [normal, cutoff] : normal ≤ cutoff * (1 / 2^64))
        (mul_le_mul (le_of_not_gt large) hs (by positivity) (abs_nonneg _))
    have hi : |realValue z * realValue s| < overflow := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) size).trans_lt fz.bound
    have first := Op.mul.correct z s fz fs (.inl (by decide))
    have last := Op.div.correct _ e (first.finite.mpr hi) fe (.inr pos.ne')
    simp only [Op.exact, Op.eval] at last
    rw [div_eq_mul_inv] at last
    rw [div_eq_mul_inv] at low high
    rw [spec_ok, div_eq_mul_inv]
    exact two_rounds lo hi low high first last

end
/-- info: 'Navier.PoissonCapture.Binary.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms threshold

/-- info: 'Navier.PoissonCapture.Binary.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale

/-- info: 'Navier.PoissonCapture.Binary.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solve

end Navier.PoissonCapture.Binary
