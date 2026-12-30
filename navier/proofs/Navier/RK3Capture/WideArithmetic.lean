import Navier.RK3Capture.WideInputs
import Navier.WideCapture.Roundoff

/-! Finite operations on the Wide stage reductions, before the RK3 weights. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open NavierWideCapture
open Navier.WideCapture (DigitRound Resolved roundoff roundoff_nonneg split_error)
open Navier.ExactRoundCapture (value_eq spacing)
open Navier.SourceProofs.Word (magnitude)

namespace Weighted.Wide

def zero : Wide := ⟨0#u64, (-536870912)#i32, Or.inl ⟨by decide, by decide⟩⟩

theorem zero_value : zero.value = 0 := by
  rw [value, zero, value_eq, show magnitude 0#u64 = 0 by decide]
  simp [ExactRoundCapture.signedBy]

def Loads (s : Sample) (x : Wide) : Prop :=
  normalize.split s.bits 0#i64 = ok (x.digits, x.power)

theorem Loads.exact {s : Sample} {x : Wide} (load : Loads s x) : x.value = s.value := by
  have h := WideCapture.from_word _ s.finite
  rw [Loads] at load
  rw [load, spec_ok] at h
  exact h.2.2

/-- The only floating-point observation in the nontrivial branch of
either operation. The stored result must come from the captured split. -/
def Stored (input : ℝ) (sgn : Bool) (power : I64) (out : Wide) : Prop :=
  ∃ word : Sample, Correct input sgn word.bits ∧
    normalize.split word.bits power = ok (out.digits, out.power)

def Hardware (input : ℝ) (power : I64) (out : Wide) : Prop :=
  ∃ sgn, Stored input sgn power out

variable {x y z : Wide}

private theorem unit (a : Wide) (nz : realValue a.digits ≠ 0) : exponent a.digits = 1023 := by
  rcases a.normal with ⟨sub, zero⟩ | full
  · exfalso
    apply nz
    rw [value_eq, magnitude, if_pos sub, zero]
    simp [ExactRoundCapture.signedBy]
  · exact full.1

/-- `Wide::add_assign` copies the other operand when just one is zero.
When both vanish it still performs the addition to get the zero sign. -/
inductive Added : Wide → Wide → Wide → Prop
  | zeros (a b : Wide) {c : Wide} (ha : realValue a.digits = 0) (hb : realValue b.digits = 0)
      (run : Stored (realValue a.digits + realValue b.digits)
        (negative a.digits && negative b.digits) 0#i64 c) : Added a b c
  | left (a b : Wide) (ha : realValue a.digits = 0) (hb : realValue b.digits ≠ 0) : Added a b b
  | right (a b : Wide) (ha : realValue a.digits ≠ 0) (hb : realValue b.digits = 0) : Added a b a
  | aligned (a b : Wide) {c : Wide} (ha : realValue a.digits ≠ 0) (hb : realValue b.digits ≠ 0)
      {large small : U64} {p : I64}
      (align : normalize.align (a.digits, a.power) (b.digits, b.power) = ok (large, small, p))
      (run : Hardware (realValue large + realValue small) p c) : Added a b c

theorem Added.error (add : Added x y z) :
    |z.value - (x.value + y.value)| ≤ roundoff (x.value + y.value) := by
  cases add with
  | left ha _ =>
    simpa only [value, ha, zero_mul, zero_add, sub_self, abs_zero] using
      roundoff_nonneg (x.value + y.value)
  | right _ hb =>
    simpa only [value, hb, zero_mul, add_zero, sub_self, abs_zero] using
      roundoff_nonneg (x.value + y.value)
  | zeros ha hb run =>
    obtain ⟨s, correct, split⟩ := run
    rw [ha, hb, add_zero] at correct
    have digit : DigitRound 0 s.bits := ⟨correct.nearest s.finite, correct.error s.finite⟩
    simpa only [value, ha, hb, zero_mul, add_zero] using
      split_error s.finite z.normal split digit (Or.inl rfl)
  | @aligned _ ha hb _ _ p align run =>
    have h := WideCapture.align_spec _ _ x.power y.power (unit x ha) (unit y hb)
    rw [align, spec_ok] at h
    obtain ⟨sum, equation, range, rounded⟩ := h
    obtain ⟨_, s, correct, split⟩ := run
    change x.value + y.value = sum * 2^p.val at equation
    rw [equation]
    exact split_error s.finite z.normal split (rounded s.finite correct) range

def productPower (a b : I32) : Result I64 :=
  core.convert.num.FromI64I32.from a + core.convert.num.FromI64I32.from b

theorem product_power (a b : I32) : productPower a b ⦃ p => p.val = a.val + b.val ⦄ := by
  have ca := core.convert.num.FromI64I32.from_val_eq a
  have cb := core.convert.num.FromI64I32.from_val_eq b
  obtain ⟨p, call, eq⟩ := spec_imp_exists (I64.add_spec
    (x := core.convert.num.FromI64I32.from a) (y := core.convert.num.FromI64I32.from b)
    (by scalar_tac) (by scalar_tac))
  rw [productPower, call, spec_ok, eq, ca, cb]

def Multiplied (a b c : Wide) : Prop :=
  ∃ p, productPower a.power b.power = ok p ∧ Hardware (realValue a.digits * realValue b.digits) p c

theorem Multiplied.error (mul : Multiplied x y z) :
    |z.value - x.value * y.value| ≤ roundoff (x.value * y.value) := by
  obtain ⟨p, call, _, s, correct, split⟩ := mul
  have power := product_power x.power y.power
  rw [call, spec_ok] at power
  have equation : x.value * y.value = realValue x.digits * realValue y.digits * 2^p.val := by
    rw [value, value, power, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_mul_mul_comm]
  have range : Resolved (realValue x.digits * realValue y.digits) := by
    by_cases a : realValue x.digits = 0
    · exact Or.inl (by rw [a, zero_mul])
    by_cases b : realValue y.digits = 0
    · exact Or.inl (by rw [b, mul_zero])
    right
    rw [abs_mul]
    apply le_trans (by norm_num [spacing] : spacing 968 ≤ 1)
    exact one_le_mul_of_one_le_of_one_le (WideCapture.unit_digits (unit x a)).1
      (WideCapture.unit_digits (unit y b)).1
  rw [equation]
  exact split_error s.finite z.normal split
    ⟨correct.nearest s.finite, correct.error s.finite⟩ range

private theorem preserve_nonneg {u v : ℝ} (bound : |v - u| ≤ roundoff u) (h : 0 ≤ u) : 0 ≤ v := by
  have le : roundoff u ≤ u := by
    rw [roundoff, abs_of_nonneg h]
    split <;> linarith
  linarith [neg_le_abs (v - u)]

theorem Added.nonneg (add : Added x y z) (a : 0 ≤ x.value) (b : 0 ≤ y.value) :
    0 ≤ z.value := preserve_nonneg add.error (add_nonneg a b)

theorem Multiplied.nonneg (mul : Multiplied x y z) (a : 0 ≤ x.value) (b : 0 ≤ y.value) :
    0 ≤ z.value := preserve_nonneg mul.error (mul_nonneg a b)

end Weighted.Wide

/-- info: 'Navier.RK3Capture.Weighted.Wide.Added.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.Added.error

/-- info: 'Navier.RK3Capture.Weighted.Wide.Multiplied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.Multiplied.error

/-- info: 'Navier.RK3Capture.Weighted.Wide.Added.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.Added.nonneg

/-- info: 'Navier.RK3Capture.Weighted.Wide.Multiplied.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.Multiplied.nonneg

end
end Navier.RK3Capture
