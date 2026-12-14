import Navier.HangingFaceFluxSource.Generated

/-! Checked arithmetic for the exact translated hanging-face pressure stencil. -/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource

open NavierHangingFaceFluxSource

/-- The upper numerator in the order of the five native pressure words. -/
def upperWord (coarse fineLower fineUpper farLower farUpper : ℤ) : ℤ :=
  4 * coarse - 5 * fineLower + 3 * fineUpper + 3 * farLower - 5 * farUpper

private theorem widen (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem upper_numerator_spec (coarse fineLower fineUpper farLower farUpper : I64) :
    leaf.upper_numerator coarse fineLower fineUpper farLower farUpper ⦃ q =>
      q.val = upperWord coarse.val fineLower.val fineUpper.val farLower.val farUpper.val ⦄ := by
  have hc := widen coarse
  have hl := widen fineLower
  have hu := widen fineUpper
  have hfl := widen farLower
  have hfu := widen farUpper
  unfold leaf.upper_numerator upperWord
  step*

private theorem wordBounds (x : I64) :
    -((2 : ℤ) ^ 63) ≤ x.val ∧ x.val ≤ (2 : ℤ) ^ 63 := by
  constructor <;> scalar_tac

/-- The coefficients' absolute values sum to twenty. -/
theorem upper_word_bound (coarse fineLower fineUpper farLower farUpper : I64) :
    |upperWord coarse.val fineLower.val fineUpper.val farLower.val farUpper.val|
      ≤ 20 * (2 : ℤ) ^ 63 := by
  have hc := wordBounds coarse
  have hl := wordBounds fineLower
  have hu := wordBounds fineUpper
  have hfl := wordBounds farLower
  have hfu := wordBounds farUpper
  rw [abs_le]
  unfold upperWord
  omega

/-- The generated endpoint kernel succeeds on every signed input word. -/
theorem upper_range_spec (coarse fineLower fineUpper farLower farUpper : I64 × I64) :
    leaf.upper_numerator_range coarse fineLower fineUpper farLower farUpper ⦃ q =>
      q.1.val = upperWord coarse.1.val fineLower.2.val fineUpper.1.val farLower.1.val farUpper.2.val ∧
      q.2.val = upperWord coarse.2.val fineLower.1.val fineUpper.2.val farLower.2.val farUpper.1.val ⦄ := by
  rcases coarse with ⟨cLo, cHi⟩
  rcases fineLower with ⟨lLo, lHi⟩
  rcases fineUpper with ⟨uLo, uHi⟩
  rcases farLower with ⟨flLo, flHi⟩
  rcases farUpper with ⟨fuLo, fuHi⟩
  unfold leaf.upper_numerator_range
  step with upper_numerator_spec
  step with upper_numerator_spec
  simp_all

/-- The lower kernel calls the upper kernel with reflected interval labels. -/
theorem lower_range_spec (coarse fineLower fineUpper farLower farUpper : I64 × I64) :
    leaf.lower_numerator_range coarse fineLower fineUpper farLower farUpper ⦃ q =>
      q.1.val = upperWord coarse.1.val fineUpper.2.val fineLower.1.val farUpper.1.val farLower.2.val ∧
      q.2.val = upperWord coarse.2.val fineUpper.1.val fineLower.2.val farUpper.2.val farLower.1.val ⦄ := by
  exact upper_range_spec coarse fineUpper fineLower farUpper farLower

/-- A nonsingleton interval touching or crossing zero leaves the sign unresolved. -/
def SignClassification (lo hi : ℤ) : leaf.HangingFaceFluxSign → Prop
  | .Positive => 0 < lo
  | .Negative => lo ≤ 0 ∧ hi < 0
  | .ExactZero => lo = 0 ∧ hi = 0
  | .Unresolved => lo ≤ 0 ∧ 0 ≤ hi ∧ (lo ≠ 0 ∨ hi ≠ 0)

private theorem zeroValue : (0#i128 : I128).val = 0 := rfl

/-- The exact four outcomes of the generated comparison. -/
theorem interval_sign_spec (lo hi : I128) :
    leaf.interval_sign (lo, hi) ⦃ sign => SignClassification lo.val hi.val sign ⦄ := by
  change (if 0#i128 < lo then _ else _) ⦃ sign => SignClassification lo.val hi.val sign ⦄
  by_cases positive : 0#i128 < lo
  · have sign : 0 < lo.val := by simpa only [IScalar.lt_equiv, zeroValue] using positive
    simpa only [if_pos positive, WP.spec_ok, SignClassification] using sign
  have loNonpositive : lo.val ≤ 0 := le_of_not_gt
    (by simpa only [IScalar.lt_equiv, zeroValue] using positive)
  by_cases negative : hi < 0#i128
  · have sign : hi.val < 0 := by simpa only [IScalar.lt_equiv, zeroValue] using negative
    simp only [if_neg positive, if_pos negative, WP.spec_ok, SignClassification]
    exact ⟨loNonpositive, sign⟩
  have hiNonnegative : 0 ≤ hi.val := le_of_not_gt
    (by simpa only [IScalar.lt_equiv, zeroValue] using negative)
  by_cases loZero : lo = 0#i128
  · by_cases hiZero : hi = 0#i128
    · simp only [if_neg positive, if_neg negative, if_pos loZero, if_pos hiZero, WP.spec_ok,
        SignClassification]
      exact ⟨by rw [loZero, zeroValue], by rw [hiZero, zeroValue]⟩
    have hiNe : hi.val ≠ 0 := by simpa only [IScalar.neq_to_neq_val, zeroValue] using hiZero
    simp only [if_neg positive, if_neg negative, if_pos loZero, if_neg hiZero, WP.spec_ok,
      SignClassification]
    exact ⟨loNonpositive, hiNonnegative, Or.inr hiNe⟩
  have loNe : lo.val ≠ 0 := by simpa only [IScalar.neq_to_neq_val, zeroValue] using loZero
  simp only [if_neg positive, if_neg negative, if_neg loZero, WP.spec_ok, SignClassification]
  exact ⟨loNonpositive, hiNonnegative, Or.inl loNe⟩

/-- A positive unsigned 64-bit pressure divisor remains positive and fits
in an unsigned 128-bit word when multiplied by the stencil factor eight. -/
theorem denominator_bounds (D : U64) (positive : 0 < D.val) :
    0 < 8 * D.val ∧ 8 * D.val ≤ U128.max := by
  have limit := U64.le_max D
  constructor <;> scalar_tac

end Navier.HangingFaceFluxSource
