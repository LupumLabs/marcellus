import Navier.Stokes3NarrowDotFixedPilot.Funs

/-! The emitted scalar step checks the unsigned casts and every intermediate
signed operation before adding the signed term to the prefix. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.Stokes3NarrowDotFixedPilot.NarrowTerm

open NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate

set_option autoImplicit false
set_option warningAsError true

def Fits (x : Int) : Prop := I128.min ≤ x ∧ x ≤ I128.max

abbrev numeratorValue (n : U128) : Int := Int.ofNat n.val
abbrev scaleValue (common d : U128) : Int := Int.ofNat (common.val / d.val)
abbrev weighted (weight : I128) (n : U128) : Int := weight.val * numeratorValue n
abbrev scaled (weight : I128) (n common d : U128) : Int := weighted weight n * scaleValue common d
abbrev signed (negative : Bool) (x : Int) : Int := if negative then -x else x

/-- The checks follow the operation order of the actual emitted body. -/
def AllFit (sum weight : I128) (negative : Bool) (n d common : U128) : Prop :=
  Fits (numeratorValue n) ∧ Fits (scaleValue common d) ∧ Fits (weighted weight n) ∧
    Fits (scaled weight n common d) ∧ Fits (signed negative (scaled weight n common d)) ∧
    Fits (sum.val + signed negative (scaled weight n common d))

def Meaning (x : Int) (result : Option I128) : Prop :=
  match result with
  | none => ¬ Fits x
  | some value => Fits x ∧ value.val = x

private theorem inBounds_iff (x : Int) : IScalar.inBounds .I128 x ↔ Fits x := by
  simp only [Fits, IScalar.inBounds, I128.min_eq, I128.max_eq, IScalarTy.numBits]
  omega

private theorem word_fits (x : I128) : Fits x.val := (inBounds_iff _).mp x.hBounds

private theorem tryMk_meaning (x : Int) : Meaning x (IScalar.tryMkOpt .I128 x) := by
  have exactValue := IScalar.tryMkOpt_eq .I128 x
  cases called : IScalar.tryMkOpt .I128 x with
  | none => simpa only [called, Meaning, inBounds_iff] using exactValue
  | some output =>
      rw [called] at exactValue
      exact ⟨(inBounds_iff _).mp exactValue.2, exactValue.1⟩

def CastMeaning (value : U128) (result : core.result.Result I128 core.num.error.TryFromIntError) : Prop :=
  match result with
  | .Err _ => ¬ Fits (Int.ofNat value.val)
  | .Ok word => Fits (Int.ofNat value.val) ∧ word.val = Int.ofNat value.val

abbrev cast := NavierStokes3NarrowDotFixedPilot.I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from

/-- Exact total behavior of the emitted U128-to-I128 cast. -/
theorem cast_returns (value : U128) : ∃ result : core.result.Result I128 core.num.error.TryFromIntError,
    cast value = ok result ∧ CastMeaning value result := by
  unfold cast NavierStokes3NarrowDotFixedPilot.I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  unfold CastMeaning
  generalize Int.ofNat value.val = x
  have classified := tryMk_meaning x
  generalize IScalar.tryMkOpt .I128 x = result at classified ⊢
  cases result with
  | none => exact ⟨.Err (), rfl, classified⟩
  | some word => exact ⟨.Ok word, rfl, classified⟩

attribute [local irreducible]
  NavierStokes3NarrowDotFixedPilot.I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from

theorem mul_spec (x y : I128) : Meaning (x.val * y.val) (x.checked_mul y) := by
  have exactValue := I128.checked_mul_bv_spec x y
  change Meaning (x.val * y.val) (core.num.checked_mul_IScalar x y)
  generalize core.num.checked_mul_IScalar x y = returned at exactValue ⊢
  cases returned with
  | none => exact exactValue
  | some output => exact ⟨⟨exactValue.1, exactValue.2.1⟩, exactValue.2.2.1⟩

theorem add_spec (x y : I128) : Meaning (x.val + y.val) (x.checked_add y) := by
  have exactValue := I128.checked_add_bv_spec x y
  change Meaning (x.val + y.val) (core.num.checked_add_IScalar x y)
  generalize core.num.checked_add_IScalar x y = returned at exactValue ⊢
  cases returned with
  | none => exact exactValue
  | some output => exact ⟨⟨exactValue.1, exactValue.2.1⟩, exactValue.2.2.1⟩

theorem neg_spec (value : I128) :
    NavierStokes3NarrowDotFixedPilot.core.num.I128.checked_neg value ⦃ output => Meaning (-value.val) output ⦄ := by
  unfold NavierStokes3NarrowDotFixedPilot.core.num.I128.checked_neg
  rw [spec_ok]
  exact tryMk_meaning _

def ResultMeaning (sum weight : I128) (negative : Bool) (n d common : U128)
    (result : Option I128) : Prop :=
  match result with
  | none => ¬ AllFit sum weight negative n d common
  | some value => AllFit sum weight negative n d common ∧
      value.val = sum.val + signed negative (scaled weight n common d)

/-- Classify the checked prefix addition after the signed word has been constructed. -/
theorem add_finish (sum weight : I128) (negative : Bool) (n d common : U128) (term : I128)
    (nFit : Fits (numeratorValue n)) (scaleFit : Fits (scaleValue common d))
    (weightedFit : Fits (weighted weight n)) (scaledFit : Fits (scaled weight n common d))
    (termValue : term.val = signed negative (scaled weight n common d)) :
    ResultMeaning sum weight negative n d common (sum.checked_add term) := by
  have termFit : Fits (signed negative (scaled weight n common d)) := termValue ▸ word_fits term
  have exactValue := add_spec sum term
  rw [termValue] at exactValue
  cases called : sum.checked_add term with
  | none =>
      rw [called] at exactValue
      exact fun fits => exactValue fits.2.2.2.2.2
  | some output =>
      rw [called] at exactValue
      exact ⟨⟨nFit, scaleFit, weightedFit, scaledFit, termFit, exactValue.1⟩, exactValue.2⟩

private theorem numerator_branch_equation (sum weight : I128) (negative : Bool) (n d common : U128)
    (error : core.num.error.TryFromIntError) (called : cast n = ok (.Err error)) :
    reference.add_narrow_term sum weight (negative, n, d) common = ok none := by
  unfold reference.add_narrow_term
  simp only [Aeneas.Std.uncurry_apply_pair]
  unfold cast at called
  rw [called, bind_tc_ok]

/-- The first checked conversion refuses an out-of-range numerator before division. -/
theorem add_narrow_term_numerator_overflow (sum weight : I128) (negative : Bool) (n d common : U128)
    (overflow : ¬ Fits (numeratorValue n)) :
    reference.add_narrow_term sum weight (negative, n, d) common = ok none := by
  obtain ⟨result, called, meaning⟩ := cast_returns n
  cases result with
  | Ok _ => exact False.elim (overflow meaning.1)
  | Err error => exact numerator_branch_equation sum weight negative n d common error called

private theorem unsigned_division_by_zero (common d : U128) (zero : d.val = 0) :
    common / d = fail .divisionByZero := by
  have bitsZero : d.bv = 0 := BitVec.eq_of_toNat_eq zero
  change UScalar.div common d = fail .divisionByZero
  simp [UScalar.div, bitsZero]

/-- A zero denominator reaches the modeled division failure after the first
conversion succeeds. An overflowing numerator is handled before that division. -/
theorem add_narrow_term_division_by_zero (sum weight : I128) (negative : Bool) (n d common : U128)
    (zero : d.val = 0) (numeratorFits : Fits (numeratorValue n)) :
    reference.add_narrow_term sum weight (negative, n, d) common = fail .divisionByZero := by
  obtain ⟨returned, called, meaning⟩ := cast_returns n
  cases returned with
  | Err _ => exact False.elim (meaning numeratorFits)
  | Ok _ =>
      unfold reference.add_narrow_term
      simp only [Aeneas.Std.uncurry_apply_pair]
      unfold cast at called
      simp only [called, bind_tc_ok, unsigned_division_by_zero common d zero, bind_tc_fail]

private abbrev branch := @_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch I128
private abbrev fromResidual := _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual I128
private abbrev checkedNeg := NavierStokes3NarrowDotFixedPilot.core.num.I128.checked_neg

private theorem branch_some (word : I128) : branch (some word) = ok (.Continue word) := rfl
private theorem lift_option (value : Option I128) : lift value = ok value := rfl

private theorem branch_none : branch none = ok (.Break none) := rfl
private theorem residual_none : fromResidual none = ok none := rfl

private def checkedSign (negative : Bool) (term : I128) : Result (Option I128) :=
  if negative then checkedNeg term else ok (some term)

private def afterCasts (sum weight numerator scale : I128) (negative : Bool) : Result (Option I128) :=
  match weight.checked_mul numerator with
  | none => ok none
  | some product =>
      match product.checked_mul scale with
      | none => ok none
      | some term => do
          let adjusted ← checkedSign negative term
          ok (adjusted.bind sum.checked_add)

private theorem scale_branch_equation (sum weight : I128) (negative : Bool) (n d common quotient : U128)
    (numerator : I128) (error : core.num.error.TryFromIntError)
    (castN : cast n = ok (.Ok numerator)) (divided : common / d = ok quotient)
    (castQ : cast quotient = ok (.Err error)) :
    reference.add_narrow_term sum weight (negative, n, d) common = ok none := by
  unfold reference.add_narrow_term
  simp only [Aeneas.Std.uncurry_apply_pair]
  unfold cast at castN castQ
  simp only [castN, divided, castQ, bind_tc_ok]

private theorem add_narrow_term_after_casts (sum weight : I128) (negative : Bool) (n d common quotient : U128)
    (numerator scale : I128) (castN : cast n = ok (.Ok numerator)) (divided : common / d = ok quotient)
    (castQ : cast quotient = ok (.Ok scale)) :
    reference.add_narrow_term sum weight (negative, n, d) common = afterCasts sum weight numerator scale negative := by
  unfold reference.add_narrow_term
  simp only [Aeneas.Std.uncurry_apply_pair]
  unfold cast at castN castQ
  simp only [castN, divided, castQ, bind_tc_ok]
  unfold afterCasts
  cases weight.checked_mul numerator with
  | none => simp only [lift_option, bind_tc_ok, branch_none, residual_none]
  | some product =>
      simp only [lift_option, bind_tc_ok, branch_some]
      cases product.checked_mul scale with
      | none => simp only [bind_tc_ok, branch_none, residual_none]
      | some term =>
          simp only [bind_tc_ok, branch_some]
          cases negative with
          | false =>
              simp only [checkedSign, Bool.false_eq_true, if_false, bind_tc_ok]
              rfl
          | true =>
              simp only [checkedSign, if_true]
              obtain ⟨returned, called, _⟩ := spec_imp_exists (neg_spec term)
              cases returned with
              | none =>
                  simp only [called, bind_tc_ok, branch_none, residual_none]
                  rfl
              | some _ =>
                  simp only [called, bind_tc_ok, branch_some]
                  rfl

theorem add_narrow_term_success_prefix (sum weight : I128) (negative : Bool) (n d common quotient : U128)
    (numerator scale product term signedTerm : I128)
    (castN : cast n = ok (.Ok numerator)) (divided : common / d = ok quotient)
    (castQ : cast quotient = ok (.Ok scale)) (first : weight.checked_mul numerator = some product)
    (second : product.checked_mul scale = some term)
    (sign : (if negative then checkedNeg term else ok (some term)) = ok (some signedTerm)) :
    reference.add_narrow_term sum weight (negative, n, d) common = ok (sum.checked_add signedTerm) := by
  unfold reference.add_narrow_term
  simp only [Aeneas.Std.uncurry_apply_pair]
  unfold cast at castN castQ
  simp only [castN, divided, castQ, bind_tc_ok]
  simp only [first, lift_option, bind_tc_ok, branch_some]
  simp only [second, bind_tc_ok, branch_some]
  cases negative with
  | false =>
      simp only [Bool.false_eq_true, if_false] at sign ⊢
      cases sign
      rfl
  | true =>
      simp only [if_true] at sign ⊢
      simp only [sign, bind_tc_ok, branch_some]

private theorem fitting_cast (value : U128) (fit : Fits (numeratorValue value)) :
    ∃ word : I128, cast value = ok (.Ok word) ∧ word.val = numeratorValue value := by
  obtain ⟨returned, called, meaning⟩ := cast_returns value
  cases returned with
  | Err _ => exact False.elim (meaning fit)
  | Ok word => exact ⟨word, called, meaning.2⟩

private theorem fitting_word (x : Int) (returned : Option I128)
    (meaning : Meaning x returned) (fit : Fits x) :
    ∃ word, returned = some word ∧ word.val = x := by
  cases returned with
  | none => exact False.elim (meaning fit)
  | some word => exact ⟨word, rfl, meaning.2⟩

private theorem fitting_sign (negative : Bool) (term : I128) (fit : Fits (signed negative term.val)) :
    ∃ word, (if negative then checkedNeg term else ok (some term)) = ok (some word) ∧
      word.val = signed negative term.val := by
  cases negative with
  | false => exact ⟨term, rfl, rfl⟩
  | true =>
      obtain ⟨returned, called, meaning⟩ := spec_imp_exists (neg_spec term)
      obtain ⟨word, fitted, value⟩ := fitting_word (-term.val) returned meaning fit
      exact ⟨word, called.trans (congrArg ok fitted), value⟩

/-- When every signed intermediate fits and the denominator is positive, the
unchanged emitted scalar step returns the exact mathematical signed update. -/
theorem add_narrow_term_success (sum weight : I128) (negative : Bool) (n d common : U128)
    (positive : 0 < d.val) (fits : AllFit sum weight negative n d common) :
    ∃ word, reference.add_narrow_term sum weight (negative, n, d) common = ok (some word) ∧
      word.val = sum.val + signed negative (scaled weight n common d) := by
  obtain ⟨quotient, divided, quotientValue⟩ := UScalar.div_spec common (y := d) positive.ne'
  have scaleValueEq : numeratorValue quotient = scaleValue common d := congrArg Int.ofNat quotientValue
  obtain ⟨numerator, castN, numeratorEq⟩ := fitting_cast n fits.1
  obtain ⟨scale, castQ, scaleEq⟩ := fitting_cast quotient (scaleValueEq ▸ fits.2.1)
  have weightedEq : weight.val * numerator.val = weighted weight n := congrArg (weight.val * ·) numeratorEq
  obtain ⟨product, first, productEq⟩ := fitting_word _ _ (mul_spec weight numerator) (weightedEq ▸ fits.2.2.1)
  have scaledEq : product.val * scale.val = scaled weight n common d := by rw [productEq, weightedEq, scaleEq, scaleValueEq]
  obtain ⟨term, second, termEq⟩ := fitting_word _ _ (mul_spec product scale) (scaledEq ▸ fits.2.2.2.1)
  have signedEq : signed negative term.val = signed negative (scaled weight n common d) :=
    congrArg (signed negative) (termEq.trans scaledEq)
  obtain ⟨signedTerm, sign, signedTermEq⟩ := fitting_sign negative term (signedEq ▸ fits.2.2.2.2.1)
  have totalEq : sum.val + signedTerm.val = sum.val + signed negative (scaled weight n common d) :=
    congrArg (sum.val + ·) (signedTermEq.trans signedEq)
  obtain ⟨word, added, wordEq⟩ := fitting_word _ _ (add_spec sum signedTerm) (totalEq ▸ fits.2.2.2.2.2)
  have called := add_narrow_term_success_prefix sum weight negative n d common quotient
    numerator scale product term signedTerm castN divided castQ first second sign
  exact ⟨word, called.trans (congrArg ok added), wordEq.trans totalEq⟩

private theorem checked_sign_meaning (negative : Bool) (term : I128) :
    ∃ returned, checkedSign negative term = ok returned ∧ Meaning (signed negative term.val) returned := by
  cases negative with
  | false => exact ⟨some term, rfl, word_fits term, rfl⟩
  | true => exact spec_imp_exists (neg_spec term)

private theorem after_casts_meaning (sum weight numerator scale : I128) (negative : Bool)
    (n d common : U128) (numeratorMeaning : CastMeaning n (.Ok numerator))
    (scaleFit : Fits (scaleValue common d)) (scaleEq : scale.val = scaleValue common d) :
    ∃ result, afterCasts sum weight numerator scale negative = ok result ∧
      ResultMeaning sum weight negative n d common result := by
  have firstMeaning := mul_spec weight numerator
  rw [numeratorMeaning.2] at firstMeaning
  unfold afterCasts
  cases first : weight.checked_mul numerator with
  | none =>
      rw [first] at firstMeaning
      exact ⟨none, rfl, fun fits => firstMeaning fits.2.2.1⟩
  | some product =>
      rw [first] at firstMeaning
      have secondMeaning := mul_spec product scale
      rw [firstMeaning.2, scaleEq] at secondMeaning
      dsimp only
      cases second : product.checked_mul scale with
      | none =>
          rw [second] at secondMeaning
          exact ⟨none, rfl, fun fits => secondMeaning fits.2.2.2.1⟩
      | some term =>
          rw [second] at secondMeaning
          obtain ⟨adjusted, sign, signMeaning⟩ := checked_sign_meaning negative term
          rw [secondMeaning.2] at signMeaning
          cases adjusted with
          | none =>
              refine ⟨none, ?_, fun fits => signMeaning fits.2.2.2.2.1⟩
              simp only [sign, bind_tc_ok]
              rfl
          | some signedTerm =>
              refine ⟨sum.checked_add signedTerm, ?_, add_finish sum weight negative n d common signedTerm
                numeratorMeaning.1 scaleFit firstMeaning.1 secondMeaning.1 signMeaning.2⟩
              simp only [sign, bind_tc_ok]
              rfl

/-- For a nonzero denominator every checked refusal returns `ok none`. The
payload, when present, is the exact signed sum after all stages fit. -/
theorem add_narrow_term_positive_spec (sum weight : I128) (negative : Bool) (n d common : U128)
    (positive : 0 < d.val) :
    ∃ result, reference.add_narrow_term sum weight (negative, n, d) common = ok result ∧
      ResultMeaning sum weight negative n d common result := by
  obtain ⟨castResult, castN, numeratorMeaning⟩ := cast_returns n
  cases castResult with
  | Err error =>
      exact ⟨none, numerator_branch_equation sum weight negative n d common error castN,
        fun fits => numeratorMeaning fits.1⟩
  | Ok numerator =>
      obtain ⟨quotient, divided, quotientEq⟩ := UScalar.div_spec common (y := d) positive.ne'
      have scaleValueEq : numeratorValue quotient = scaleValue common d := congrArg Int.ofNat quotientEq
      obtain ⟨castResult, castQ, scaleMeaning⟩ := cast_returns quotient
      cases castResult with
      | Err error =>
          have scaleOverflow : ¬ Fits (scaleValue common d) := by
            change ¬ Fits (numeratorValue quotient) at scaleMeaning
            rwa [scaleValueEq] at scaleMeaning
          exact ⟨none, scale_branch_equation sum weight negative n d common quotient numerator error castN divided castQ,
            fun fits => scaleOverflow fits.2.1⟩
      | Ok scale =>
          obtain ⟨result, evaluated, meaning⟩ := after_casts_meaning sum weight numerator scale negative n d common
            numeratorMeaning (scaleValueEq ▸ scaleMeaning.1) (scaleMeaning.2.trans scaleValueEq)
          have called := add_narrow_term_after_casts sum weight negative n d common quotient numerator scale
            castN divided castQ
          exact ⟨result, called.trans evaluated, meaning⟩

/-- Classify the three possible outcomes over all emitted inputs. The initial
cast precedes division, and all later signed checks follow division. -/
def OutcomeMeaning (sum weight : I128) (negative : Bool) (n d common : U128)
    (result : Result (Option I128)) : Prop :=
  match result with
  | ok none => ¬ Fits (numeratorValue n) ∨ (0 < d.val ∧ ¬ AllFit sum weight negative n d common)
  | ok (some value) => 0 < d.val ∧ AllFit sum weight negative n d common ∧
      value.val = sum.val + signed negative (scaled weight n common d)
  | fail error => error = .divisionByZero ∧ d.val = 0 ∧ Fits (numeratorValue n)
  | div => False

private theorem outcome_unique (sum weight : I128) (negative : Bool) (n d common : U128)
    {left right : Result (Option I128)}
    (leftMeaning : OutcomeMeaning sum weight negative n d common left)
    (rightMeaning : OutcomeMeaning sum weight negative n d common right) : left = right := by
  cases left <;> cases right <;> try simp only [OutcomeMeaning] at leftMeaning rightMeaning <;> try contradiction
  case ok.ok first second =>
    cases first <;> cases second
    case none.none => rfl
    case none.some _ =>
      rcases leftMeaning with overflow | ⟨_, overflow⟩
      · exact (overflow rightMeaning.2.1.1).elim
      · exact (overflow rightMeaning.2.1).elim
    case some.none _ =>
      rcases rightMeaning with overflow | ⟨_, overflow⟩
      · exact (overflow leftMeaning.2.1.1).elim
      · exact (overflow leftMeaning.2.1).elim
    case some.some _ _ =>
      have wordEq := IScalar.eq_of_val_eq (leftMeaning.2.2.trans rightMeaning.2.2.symm)
      exact congrArg (fun word => ok (some word)) wordEq
  case ok.fail returned _ =>
    cases returned with
    | none =>
        rcases leftMeaning with overflow | ⟨positive, _⟩
        · exact (overflow rightMeaning.2.2).elim
        · exact (positive.ne' rightMeaning.2.1).elim
    | some _ => exact (leftMeaning.1.ne' rightMeaning.2.1).elim
  case fail.ok _ returned =>
    cases returned with
    | none =>
        rcases rightMeaning with overflow | ⟨positive, _⟩
        · exact (overflow leftMeaning.2.2).elim
        · exact (positive.ne' leftMeaning.2.1).elim
    | some _ => exact (rightMeaning.1.ne' leftMeaning.2.1).elim
  case fail.fail _ _ => exact congrArg fail (leftMeaning.1.trans rightMeaning.1.symm)

private theorem add_narrow_term_outcome (sum weight : I128) (negative : Bool) (n d common : U128) :
    OutcomeMeaning sum weight negative n d common (reference.add_narrow_term sum weight (negative, n, d) common) := by
  by_cases nFits : Fits (numeratorValue n)
  · by_cases zero : d.val = 0
    · rw [add_narrow_term_division_by_zero sum weight negative n d common zero nFits]
      exact ⟨rfl, zero, nFits⟩
    · have positive := Nat.pos_of_ne_zero zero
      obtain ⟨returned, called, meaning⟩ := add_narrow_term_positive_spec sum weight negative n d common positive
      rw [called]
      cases returned with
      | none => exact Or.inr ⟨positive, meaning⟩
      | some value => exact ⟨positive, meaning⟩
  · rw [add_narrow_term_numerator_overflow sum weight negative n d common nFits]
    exact Or.inl nFits

/-- Exact characterization of the unchanged emitted scalar helper. A result
has the specified semantics exactly when the helper returns that result. -/
theorem add_narrow_term_spec (sum weight : I128) (negative : Bool) (n d common : U128)
    (result : Result (Option I128)) :
    reference.add_narrow_term sum weight (negative, n, d) common = result ↔
      OutcomeMeaning sum weight negative n d common result := by
  have meaning := add_narrow_term_outcome sum weight negative n d common
  exact ⟨fun returned => returned ▸ meaning, outcome_unique sum weight negative n d common meaning⟩

end Navier.Stokes3NarrowDotFixedPilot.NarrowTerm

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.cast_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.cast_returns

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.mul_spec

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_spec

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.neg_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.neg_spec

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_finish

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_numerator_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_numerator_overflow

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_division_by_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_division_by_zero

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_success_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_success_prefix

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_success

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_positive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_positive_spec

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.NarrowTerm.add_narrow_term_spec
