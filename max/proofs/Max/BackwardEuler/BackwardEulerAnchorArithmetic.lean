import Max.BackwardEuler.BackwardEulerWindowArithmetic
import Mathlib.Tactic.Ring

/-! Rational semantics of the extracted signed anchor arithmetic and dyadic powers. -/

namespace Max.BackwardEulerAnchorArithmetic

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.SwitchedQuadraticReadCapture (bind_ok_iff loop_post)

set_option autoImplicit false

/-- The rational value of an extracted signed input. -/
def signedRatioValue (x : SignedRatio) : ℚ :=
  if x.negative then -ratioValue x.magnitude else ratioValue x.magnitude

/-- The rational value of an internal signed fraction. -/
def signedValue (x : SignedFraction) : ℚ :=
  if x.negative then -fractionValue x.magnitude else fractionValue x.magnitude

/-- The absolute fraction has a positive denominator and zero has a nonnegative sign. -/
def signedValid (x : SignedFraction) : Prop :=
  fractionValid x.magnitude ∧ (x.negative = true → 0 < fractionValue x.magnitude)

private theorem signed_from_parts_spec {negative : Bool} {magnitude : Fraction}
    {out : SignedFraction} (valid : fractionValid magnitude)
    (run : SignedFraction.from_parts negative magnitude = ok out) :
    signedValid out ∧ signedValue out =
      if negative then -fractionValue magnitude else fractionValue magnitude := by
  cases negative with
  | false =>
    simp only [SignedFraction.from_parts, Bool.false_eq_true, if_false, Result.ok.injEq] at run
    subst out
    simp [signedValid, signedValue, valid]
  | true =>
    simp only [SignedFraction.from_parts, if_true] at run
    obtain ⟨zero, zeroRun, finish⟩ := bind_ok_iff.mp run
    cases finish
    cases zero with
    | false =>
      simp [signedValid, signedValue, valid, fractionValue_pos_of_is_zero_false valid zeroRun]
    | true =>
      simp [signedValid, signedValue, valid, (is_zero_spec valid zeroRun).mp rfl]

/-- Decoding preserves the submitted signed ratio, including either sign of zero. -/
theorem signed_new_spec {input : SignedRatio} {out : SignedFraction}
    (run : SignedFraction.new input = ok (some out)) :
    signedValid out ∧ signedValue out = signedRatioValue input := by
  unfold SignedFraction.new at run
  obtain ⟨decoded, decode, finish⟩ := bind_ok_iff.mp run
  cases decoded with
  | none => cases finish
  | some magnitude =>
    obtain ⟨actual, parts, result⟩ := bind_ok_iff.mp finish
    cases result
    obtain ⟨valid, value⟩ := new_spec decode
    simpa only [signedRatioValue, value] using signed_from_parts_spec valid parts

/-- Embedding an unsigned fraction preserves its rational value. -/
theorem signed_from_unsigned_spec {x : Fraction} {out : SignedFraction}
    (valid : fractionValid x) (run : SignedFraction.from_unsigned x = ok out) :
    signedValid out ∧ signedValue out = fractionValue x := by
  have eq := Result.ok.inj run
  subst out
  simp [signedValue, signedValid, valid]

/-- Embedding an unsigned word gives the corresponding whole number. -/
theorem signed_whole_spec {n : U128} {out : SignedFraction}
    (run : SignedFraction.whole n = ok out) :
    signedValid out ∧ signedValue out = (n.val : ℚ) := by
  unfold SignedFraction.whole at run
  obtain ⟨magnitude, wholeRun, unsignedRun⟩ := bind_ok_iff.mp run
  obtain ⟨valid, value⟩ := whole_spec wholeRun
  obtain ⟨outValid, outValue⟩ := signed_from_unsigned_spec valid unsignedRun
  exact ⟨outValid, outValue.trans value⟩

/-- The positivity test excludes negative fractions and zero. -/
theorem signed_is_positive_spec {x : SignedFraction} {b : Bool} (valid : signedValid x)
    (run : SignedFraction.is_positive x = ok b) : b = true ↔ 0 < signedValue x := by
  cases sign : x.negative with
  | false =>
    simp only [SignedFraction.is_positive, sign, Bool.false_eq_true, if_false] at run
    obtain ⟨zero, zeroRun, finish⟩ := bind_ok_iff.mp run
    cases finish
    cases zero with
    | false => simp [signedValue, sign, fractionValue_pos_of_is_zero_false valid.1 zeroRun]
    | true => simp [signedValue, sign, (is_zero_spec valid.1 zeroRun).mp rfl]
  | true =>
    simp only [SignedFraction.is_positive, sign, if_true, Result.ok.injEq] at run
    subst b
    have nonpositive := neg_nonpos.mpr (fractionValue_nonneg x.magnitude)
    simp [signedValue, sign, not_lt.mpr nonpositive]

/-- Equal signed words represent equal rational values. -/
theorem signed_same_spec {x y : SignedFraction}
    (run : SignedFraction.same x y = ok true) : signedValue x = signedValue y := by
  by_cases sign : x.negative = y.negative
  · simp only [SignedFraction.same, if_pos sign] at run
    simp only [signedValue, sign, same_spec run]
  · simp [SignedFraction.same, sign] at run

/-- The returned magnitude is the rational absolute value. -/
theorem signed_abs_spec {x : SignedFraction} {out : Fraction} (valid : signedValid x)
    (run : SignedFraction.abs x = ok out) :
    fractionValid out ∧ fractionValue out = |signedValue x| := by
  have eq := Result.ok.inj run
  subst out
  exact ⟨valid.1, by cases sign : x.negative <;>
    simp [signedValue, sign, abs_of_nonneg (fractionValue_nonneg x.magnitude)]⟩

/-- Signed addition either adds magnitudes or subtracts the smaller magnitude from the larger. -/
theorem signed_add_spec {x y out : SignedFraction} (hx : signedValid x) (hy : signedValid y)
    (run : SignedFraction.add x y = ok (some out)) :
    signedValid out ∧ signedValue out = signedValue x + signedValue y := by
  unfold SignedFraction.add at run
  obtain ⟨⟨negative, candidate⟩, choose, finish⟩ := bind_ok_iff.mp run
  cases candidate with
  | none => cases finish
  | some magnitude =>
    obtain ⟨actual, parts, finish⟩ := bind_ok_iff.mp finish
    cases finish
    suffices spec : fractionValid magnitude ∧
        (if negative then -fractionValue magnitude else fractionValue magnitude) =
          signedValue x + signedValue y by
      obtain ⟨valid, value⟩ := signed_from_parts_spec spec.1 parts
      exact ⟨valid, value.trans spec.2⟩
    by_cases sign : x.negative = y.negative
    · simp only [if_pos sign] at choose
      obtain ⟨candidate, fractionRun, branch⟩ := bind_ok_iff.mp choose
      simp only [Result.ok.injEq, Prod.mk.injEq] at branch
      rcases branch with ⟨rfl, rfl⟩
      obtain ⟨valid, value⟩ := add_spec hx.1 hy.1 fractionRun
      refine ⟨valid, ?_⟩
      cases ySign : y.negative
      · simp [signedValue, sign, ySign, value]
      · simp [signedValue, sign, ySign, value, add_comm]
    · simp only [if_neg sign] at choose
      obtain ⟨less, _, choose⟩ := bind_ok_iff.mp choose
      cases less with
      | false =>
        simp only [Bool.false_eq_true, if_false] at choose
        obtain ⟨candidate, fractionRun, branch⟩ := bind_ok_iff.mp choose
        simp only [Result.ok.injEq, Prod.mk.injEq] at branch
        rcases branch with ⟨rfl, rfl⟩
        obtain ⟨valid, value⟩ := sub_spec hx.1 hy.1 fractionRun
        refine ⟨valid, ?_⟩
        cases xSign : x.negative <;> cases ySign : y.negative <;>
          simp_all only [signedValue, Bool.false_eq_true, if_false, if_true, not_true_eq_false] <;>
          ring
      | true =>
        simp only [if_true] at choose
        obtain ⟨candidate, fractionRun, branch⟩ := bind_ok_iff.mp choose
        simp only [Result.ok.injEq, Prod.mk.injEq] at branch
        rcases branch with ⟨rfl, rfl⟩
        obtain ⟨valid, value⟩ := sub_spec hy.1 hx.1 fractionRun
        refine ⟨valid, ?_⟩
        cases xSign : x.negative <;> cases ySign : y.negative <;>
          simp_all only [signedValue, Bool.false_eq_true, if_false, if_true, not_true_eq_false] <;>
          ring

/-- Signed subtraction adds the additive inverse. -/
theorem signed_sub_spec {x y out : SignedFraction} (hx : signedValid x) (hy : signedValid y)
    (run : SignedFraction.sub x y = ok (some out)) :
    signedValid out ∧ signedValue out = signedValue x - signedValue y := by
  unfold SignedFraction.sub at run
  obtain ⟨negated, parts, addRun⟩ := bind_ok_iff.mp run
  obtain ⟨valid, value⟩ := signed_from_parts_spec hy.1 parts
  obtain ⟨outValid, outValue⟩ := signed_add_spec hx valid addRun
  refine ⟨outValid, ?_⟩
  rw [outValue, value]
  cases sign : y.negative <;> simp [signedValue, sign, sub_eq_add_neg]

/-- Signed multiplication multiplies magnitudes and combines their signs. -/
theorem signed_mul_spec {x y out : SignedFraction} (hx : signedValid x) (hy : signedValid y)
    (run : SignedFraction.mul x y = ok (some out)) :
    signedValid out ∧ signedValue out = signedValue x * signedValue y := by
  unfold SignedFraction.mul at run
  obtain ⟨candidate, fractionRun, finish⟩ := bind_ok_iff.mp run
  cases candidate with
  | none => cases finish
  | some magnitude =>
    obtain ⟨actual, parts, finish⟩ := bind_ok_iff.mp finish
    cases finish
    obtain ⟨valid, value⟩ := mul_spec hx.1 hy.1 fractionRun
    obtain ⟨outValid, outValue⟩ := signed_from_parts_spec valid parts
    refine ⟨outValid, ?_⟩
    rw [outValue, value]
    cases xSign : x.negative <;> cases ySign : y.negative <;>
      simp [signedValue, xSign, ySign]

private def tickValue (grid tick : U128) : ℚ := (tick.val : ℚ) / grid.val

private def DyadicContains (grid : U128) (bounds : DyadicBounds) (value : ℚ) : Prop :=
  tickValue grid bounds.lower ≤ value ∧ value ≤ tickValue grid bounds.upper

private theorem tickValue_nonneg (grid tick : U128) : 0 ≤ tickValue grid tick :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem floor_div_le {numerator denominator floor : U128}
    (positive : 0 < denominator.val) (run : numerator / denominator = ok floor) :
    (floor.val : ℚ) ≤ (numerator.val : ℚ) / denominator.val := by
  obtain ⟨actual, division, value⟩ := spec_imp_exists (U128.div_spec numerator positive.ne')
  cases Result.ok.inj (division.symm.trans run)
  have hden : (0 : ℚ) < denominator.val := by exact_mod_cast positive
  apply (le_div_iff₀ hden).mpr
  exact_mod_cast (value ▸ Nat.div_mul_le_self numerator.val denominator.val)

private theorem le_ceil_scaled {numerator denominator upper : U128}
    (positive : 0 < denominator.val) (run : ceil_scaled numerator denominator = ok (some upper)) :
    (numerator.val : ℚ) / denominator.val ≤ (upper.val : ℚ) := by
  obtain ⟨floor, division, floorValue⟩ := spec_imp_exists (U128.div_spec numerator positive.ne')
  obtain ⟨remainder, modulo, remValue⟩ := spec_imp_exists (U128.rem_spec numerator positive.ne')
  simp only [ceil_scaled, division, modulo, bind_tc_ok] at run
  have decomp : remainder.val + denominator.val * floor.val = numerator.val := by
    rw [floorValue, remValue, Nat.mod_add_div]
  have hden : (0 : ℚ) < denominator.val := by exact_mod_cast positive
  apply (div_le_iff₀ hden).mpr
  by_cases zero : remainder = 0#u128
  · simp only [if_pos zero, Result.ok.injEq, Option.some.injEq] at run
    subst upper
    have remZero : remainder.val = 0 := by simp [zero]
    rw [remZero, zero_add, Nat.mul_comm] at decomp
    exact_mod_cast decomp.ge
  · simp only [if_neg zero, Result.ok.injEq] at run
    have checked := U128.checked_add_bv_spec floor 1#u128
    rw [run] at checked
    have upperValue : upper.val = floor.val + 1 := checked.2.1
    have remLt := Nat.mod_lt numerator.val positive
    rw [← remValue] at remLt
    have bound : numerator.val ≤ upper.val * denominator.val := by
      rw [upperValue, Nat.add_mul, one_mul, Nat.mul_comm floor.val]
      omega
    exact_mod_cast bound

private theorem scaled_product_value {grid a b product : U128}
    (run : U128.checked_mul a b = some product) :
    ((product.val : ℚ) / grid.val) / grid.val = tickValue grid a * tickValue grid b := by
  simp only [tickValue, checked_mul_of_some run, Nat.cast_mul, div_div, div_mul_div_comm]

private theorem dyadic_mul_spec {grid : U128} {a b out : DyadicBounds} {x y : ℚ}
    (gridPos : 0 < grid.val) (hx : DyadicContains grid a x) (hy : DyadicContains grid b y)
    (run : DyadicBounds.mul a b grid = ok (some out)) : DyadicContains grid out (x * y) := by
  unfold DyadicBounds.mul at run
  cases lowRun : U128.checked_mul a.lower b.lower with
  | none => simp [lift, lowRun] at run
  | some low =>
    cases highRun : U128.checked_mul a.upper b.upper with
    | none => simp [lift, lowRun, highRun] at run
    | some high =>
      simp only [lift, lowRun, highRun, bind_tc_ok] at run
      obtain ⟨candidate, ceilingRun, finish⟩ := bind_ok_iff.mp run
      cases candidate with
      | none => cases finish
      | some upper =>
        obtain ⟨lower, floorRun, finish⟩ := bind_ok_iff.mp finish
        cases finish
        have lowBound : tickValue grid lower ≤ tickValue grid a.lower * tickValue grid b.lower :=
          (div_le_div_of_nonneg_right (floor_div_le gridPos floorRun) (Nat.cast_nonneg _)).trans_eq
            (scaled_product_value lowRun)
        have highBound : tickValue grid a.upper * tickValue grid b.upper ≤ tickValue grid upper :=
          (scaled_product_value highRun).symm.trans_le
            (div_le_div_of_nonneg_right (le_ceil_scaled gridPos ceilingRun) (Nat.cast_nonneg _))
        exact ⟨lowBound.trans (mul_le_mul hx.1 hy.1 (tickValue_nonneg _ _)
            ((tickValue_nonneg _ _).trans hx.1)),
          (mul_le_mul hx.2 hy.2 ((tickValue_nonneg _ _).trans hy.1)
            (tickValue_nonneg _ _)).trans highBound⟩

private abbrev PowState := DyadicBounds × DyadicBounds × U64

private def PowInvariant (grid : U128) (value : ℚ) (state : PowState) : Prop :=
  ∃ x y : ℚ, DyadicContains grid state.1 x ∧ DyadicContains grid state.2.1 y ∧
    x * y ^ state.2.2.val = value

private def PowStep (grid : U128) (remaining : U64) (value : ℚ) :
    ControlFlow PowState (Option DyadicBounds) → Prop
  | cont next => PowInvariant grid value next ∧ next.2.2.val < remaining.val
  | done none => True
  | done (some out) => DyadicContains grid out value

/-- On a continuing step, the factor is squared when the half exponent is nonzero. -/
private theorem pow_advance_spec {grid : U128} {power factor : DyadicBounds}
    {remaining half : U64} {x y value : ℚ} {c : ControlFlow PowState (Option DyadicBounds)}
    (gridPos : 0 < grid.val) (hp : DyadicContains grid power x)
    (hf : DyadicContains grid factor y) (smaller : half.val < remaining.val)
    (valueEq : x * y ^ (2 * half.val) = value)
    (run : (if half ≠ 0#u64 then
      do
        let result ← DyadicBounds.mul factor factor grid
        match result with
        | none => ok (done none)
        | some square => ok (cont (power, square, half))
      else ok (cont (power, factor, half))) = ok c) :
    PowStep grid remaining value c := by
  by_cases zero : half = 0#u64
  · simp only [if_neg (not_not_intro zero), Result.ok.injEq] at run
    subst c
    refine ⟨⟨x, y, hp, hf, ?_⟩, smaller⟩
    simpa [zero] using valueEq
  · simp only [if_pos zero] at run
    obtain ⟨result, resultRun, step⟩ := bind_ok_iff.mp run
    cases result with
    | none => cases step; trivial
    | some square =>
      cases step
      refine ⟨⟨x, y * y, hp, dyadic_mul_spec gridPos hf hf resultRun, ?_⟩, smaller⟩
      change x * (y * y) ^ half.val = value
      rw [← pow_two, ← pow_mul, valueEq]

/-- Each square-and-multiply step encloses the exact rebalanced state. -/
private theorem pow_body_spec {grid : U128} {power factor : DyadicBounds} {remaining : U64}
    {x y : ℚ} {c : ControlFlow PowState (Option DyadicBounds)}
    (gridPos : 0 < grid.val) (hp : DyadicContains grid power x)
    (hf : DyadicContains grid factor y)
    (run : DyadicBounds.pow_loop.body grid power factor remaining = ok c) :
    PowStep grid remaining (x * y ^ remaining.val) c := by
  by_cases zero : remaining = 0#u64
  · simp only [DyadicBounds.pow_loop.body, bne_iff_ne, if_neg (not_not_intro zero),
      Result.ok.injEq] at run
    subst c
    simpa [PowStep, zero] using hp
  have positive : 0 < remaining.val := Nat.pos_of_ne_zero fun h =>
    zero (UScalar.eq_of_val_eq h)
  obtain ⟨half, halfRun, halfValue, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec remaining (1#i32) (by decide) (by decide))
  change half.val = remaining.val >>> 1 at halfValue
  have halfDiv : half.val = remaining.val / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using halfValue
  have smaller : half.val < remaining.val := halfDiv ▸ Nat.div_lt_self positive (by decide)
  have lowBit : (remaining &&& 1#u64) ≠ 0#u64 ↔ remaining.val % 2 = 1 := by
    simp only [ne_eq, UScalar.eq_equiv, UScalar.val_and]
    change remaining.val &&& 1 ≠ 0 ↔ _
    rw [Nat.and_one_is_mod]
    omega
  simp only [DyadicBounds.pow_loop.body, bne_iff_ne, if_pos zero, lift, bind_tc_ok, lowBit] at run
  by_cases odd : remaining.val % 2 = 1
  · simp only [if_pos odd] at run
    obtain ⟨result, resultRun, step⟩ := bind_ok_iff.mp run
    cases result with
    | none => cases step; trivial
    | some product =>
      simp only [halfRun, bind_tc_ok] at step
      refine pow_advance_spec gridPos (dyadic_mul_spec gridPos hp hf resultRun) hf smaller ?_ step
      have splitExponent : remaining.val = 2 * half.val + 1 := by omega
      rw [splitExponent, pow_succ]
      ac_rfl
  · simp only [if_neg odd, halfRun, bind_tc_ok] at run
    refine pow_advance_spec gridPos hp hf smaller ?_ run
    have splitExponent : remaining.val = 2 * half.val := by omega
    rw [splitExponent]

private theorem dyadic_pow_spec {grid : U128} {base out : DyadicBounds} {degree : U64} {x : ℚ}
    (gridPos : 0 < grid.val) (baseContains : DyadicContains grid base x)
    (run : DyadicBounds.pow base degree grid = ok (some out)) :
    DyadicContains grid out (x ^ degree.val) := by
  let value := x ^ degree.val
  let initial : DyadicBounds := ⟨grid, grid⟩
  have gridNonzero : (grid.val : ℚ) ≠ 0 := by exact_mod_cast gridPos.ne'
  have initialContains : DyadicContains grid initial 1 := by
    simp [DyadicContains, initial, tickValue, gridNonzero]
  refine loop_post (fun s : PowState => DyadicBounds.pow_loop.body grid s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val) (PowInvariant grid value)
    (fun result => ∀ out, result = some out → DyadicContains grid out value)
    ?_ ?_ (initial, base, degree) ⟨1, x, initialContains, baseContains, one_mul _⟩
    (some out) run out rfl
  · rintro ⟨power, factor, remaining⟩ next ⟨p, f, hp, hf, current⟩ step
    have post := pow_body_spec gridPos hp hf step
    change PowInvariant grid (p * f ^ remaining.val) next ∧ next.2.2.val < remaining.val at post
    change p * f ^ remaining.val = value at current
    rwa [current] at post
  · rintro ⟨power, factor, remaining⟩ _ ⟨p, f, hp, hf, current⟩ step result rfl
    have post := pow_body_spec gridPos hp hf step
    change DyadicContains grid result (p * f ^ remaining.val) at post
    change p * f ^ remaining.val = value at current
    rwa [current] at post

private theorem scaled_node_value {node : Fraction} {grid scaled : U128}
    (gridPos : 0 < grid.val) (run : U128.checked_mul node.numerator grid = some scaled) :
    ((scaled.val : ℚ) / node.denominator.val) / grid.val = fractionValue node := by
  have gridNonzero : (grid.val : ℚ) ≠ 0 := by exact_mod_cast gridPos.ne'
  rw [div_div, checked_mul_of_some run, Nat.cast_mul, fractionValue]
  exact mul_div_mul_right _ _ gridNonzero

/-- A successful native power calculation encloses the exact rational power. -/
theorem power_bounds_spec {node lower upper : Fraction} {degree : U64} {precision : U32}
    (nodeValid : fractionValid node)
    (run : power_bounds node degree precision = ok (some (lower, upper))) :
    fractionValid lower ∧ fractionValid upper ∧
      fractionValue lower ≤ fractionValue node ^ degree.val ∧
      fractionValue node ^ degree.val ≤ fractionValue upper := by
  by_cases precisionTooLarge : MAX_ANCHOR_PRECISION < precision
  · simp [power_bounds, precisionTooLarge] at run
  simp only [power_bounds, if_neg precisionTooLarge, Fraction.as_ratio, bind_tc_ok] at run
  by_cases outside : node.denominator < node.numerator
  · simp [outside] at run
  simp only [if_neg outside] at run
  have precisionBound : precision.val ≤ 63 := by
    simpa [UScalar.le_equiv, MAX_ANCHOR_PRECISION] using le_of_not_gt precisionTooLarge
  have shiftBound : precision.val < 128 := by omega
  obtain ⟨grid, shift, gridShift, _⟩ := spec_imp_exists
    (U128.ShiftLeft_spec (1#u128) precision shiftBound)
  have fits : 2 ^ precision.val < U128.size := by
    rw [U128.size, U128.numBits, UScalarTy.U128_numBits_eq]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) shiftBound
  have gridValue : grid.val = 2 ^ precision.val := by
    simpa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits] using gridShift
  have gridPos : 0 < grid.val := gridValue ▸ Nat.two_pow_pos _
  cases scaling : U128.checked_mul node.numerator grid with
  | none => simp [shift, lift, scaling] at run
  | some scaled =>
    simp only [shift, bind_tc_ok, lift, scaling] at run
    obtain ⟨ceiling, ceilRun, finish⟩ := bind_ok_iff.mp run
    cases ceiling with
    | none => cases finish
    | some baseUpper =>
      obtain ⟨baseLower, floorRun, finish⟩ := bind_ok_iff.mp finish
      obtain ⟨candidate, powRun, finish⟩ := bind_ok_iff.mp finish
      cases candidate with
      | none => cases finish
      | some power =>
        have baseContains : DyadicContains grid ⟨baseLower, baseUpper⟩ (fractionValue node) := by
          have value := scaled_node_value gridPos scaling
          exact ⟨(div_le_div_of_nonneg_right (floor_div_le nodeValid floorRun)
              (Nat.cast_nonneg _)).trans_eq value,
            value.symm.trans_le (div_le_div_of_nonneg_right (le_ceil_scaled nodeValid ceilRun)
              (Nat.cast_nonneg _))⟩
        have bounds := dyadic_pow_spec gridPos baseContains powRun
        obtain ⟨newLower, lowerRun, finish⟩ := bind_ok_iff.mp finish
        cases newLower with
        | none => cases finish
        | some decodedLower =>
          obtain ⟨newUpper, upperRun, finish⟩ := bind_ok_iff.mp finish
          cases newUpper with
          | none => cases finish
          | some decodedUpper =>
            cases finish
            obtain ⟨lowerValid, lowerValue⟩ := new_spec lowerRun
            obtain ⟨upperValid, upperValue⟩ := new_spec upperRun
            exact ⟨lowerValid, upperValid, lowerValue.trans_le bounds.1,
              bounds.2.trans_eq upperValue.symm⟩

end Max.BackwardEulerAnchorArithmetic
