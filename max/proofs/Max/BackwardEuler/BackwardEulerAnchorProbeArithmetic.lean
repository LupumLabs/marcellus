import Max.BackwardEuler.BackwardEulerAnchorSupportCompleteness

/-! Checked arithmetic refusals return native options through the capture. -/

namespace Max.BackwardEulerAnchorProbeArithmetic

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorSupportCompleteness (new_eq_reducedNode reducedNode)
open Max.BackwardEulerAnchorWidthCompleteness (mul_returns combine_returns lt_eq_decide from_parts_run)

set_option autoImplicit false

theorem div_returns {x y : Fraction} (hx : fractionValid x) :
    ∃ out, Fraction.div x y = ok out := by
  by_cases zero : y.numerator = 0#u128
  · exact ⟨none, by simp [Fraction.div, Fraction.is_zero, zero]⟩
  let reciprocal : Fraction := ⟨y.denominator, y.numerator⟩
  have valid : fractionValid reciprocal := Nat.pos_of_ne_zero fun h =>
    zero (UScalar.eq_of_val_eq h)
  obtain ⟨out, run⟩ := mul_returns hx valid
  exact ⟨out, by
    simpa only [Fraction.div, Fraction.is_zero, bind_tc_ok, zero, decide_false,
      Bool.false_eq_true, if_false, reciprocal] using run⟩

theorem signed_new_returns (input : SignedRatio) :
    ∃ out, SignedFraction.new input = ok out := by
  by_cases zero : input.magnitude.denominator = 0#u128
  · exact ⟨none, by simp [SignedFraction.new, Fraction.new, zero]⟩
  have positive : 0 < input.magnitude.denominator.val :=
    Nat.pos_of_ne_zero fun h => zero (UScalar.eq_of_val_eq h)
  let x := reducedNode input.magnitude
  refine ⟨some ⟨input.negative && decide (x.numerator ≠ 0#u128), x⟩, ?_⟩
  have run : Fraction.new input.magnitude = ok (some x) := new_eq_reducedNode positive
  cases h : input.negative <;>
    simp [SignedFraction.new, run, SignedFraction.from_parts, Fraction.is_zero, h,
      UScalar.eq_equiv]

private theorem signed_add_returns {x y : SignedFraction}
    (hx : fractionValid x.magnitude) (hy : fractionValid y.magnitude) :
    ∃ out, SignedFraction.add x y = ok out := by
  by_cases sign : x.negative = y.negative
  · obtain ⟨candidate, run⟩ := combine_returns (x := x.magnitude) false hy
    cases candidate <;> simp [SignedFraction.add, sign, Fraction.add, run, from_parts_run]
  · by_cases order : fractionValue x.magnitude < fractionValue y.magnitude
    · obtain ⟨candidate, run⟩ := combine_returns (x := y.magnitude) true hx
      cases candidate <;>
        simp [SignedFraction.add, sign, lt_eq_decide hx hy, order, Fraction.sub, run, from_parts_run]
    · obtain ⟨candidate, run⟩ := combine_returns (x := x.magnitude) true hy
      cases candidate <;>
        simp [SignedFraction.add, sign, lt_eq_decide hx hy, order, Fraction.sub, run, from_parts_run]

theorem signed_sub_returns {x y : SignedFraction}
    (hx : fractionValid x.magnitude) (hy : fractionValid y.magnitude) :
    ∃ out, SignedFraction.sub x y = ok out := by
  have flip : decide (¬ y.negative = true) = !y.negative := by cases y.negative <;> rfl
  simpa only [SignedFraction.sub, from_parts_run, bind_tc_ok, flip] using
    (signed_add_returns (x := x)
      (y := ⟨!y.negative && decide (y.magnitude.numerator ≠ 0#u128), y.magnitude⟩) hx hy)

end Max.BackwardEulerAnchorProbeArithmetic
