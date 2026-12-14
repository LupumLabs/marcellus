import Navier.Stokes3ViscosityProducerCapture.RegisterBasics
import Navier.Stokes3ViscosityProducerCapture.RationalMath
import Navier.Stokes3ViscosityProducerCapture.LimbInput
import Navier.Stokes3ViscosityProducerCapture.LimbGcd
import Navier.Stokes3ViscosityProducerCapture.LimbDivide

/-! The actual rational reduction preserves a common positive integer factor. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private def finishReduce (negative : Bool) (a d : Words) : Result Rational := do
  let sign ← if negative then do
    let zero ← is_zero a
    ok (¬ zero)
  else ok false
  let num ← reference.Register.from_limbs a
  let den ← reference.Register.from_limbs d
  let option ← reference.NonZeroRegister.new den
  let nonzero ← NavierStokes3ViscosityProducerCapture.core.option.Option.unwrap_or_else
    CertificateRational.reduce.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroRegister160 option ()
  ok { negative := sign, numerator := num, denominator := nonzero }

private theorem finish_reduce_returns (negative : Bool) (a d : Words) (positive : 0 < wordsValue d) :
    ∃ out, finishReduce negative a d = ok out ∧ numerator out = wordsValue a ∧
      denominator out = wordsValue d ∧ (out.negative = negative ∨ wordsValue a = 0) ∧
      (negative = false → out.negative = false) := by
  obtain ⟨zero, zeroCall, zeroValue⟩ := spec_imp_exists (is_zero_spec a)
  let sign : Bool := if negative then ¬ zero else false
  have signCall : (if negative then do let z ← is_zero a; ok (¬ z) else ok false) = ok sign := by
    cases negative <;> simp only [sign, Bool.false_eq_true, reduceIte, zeroCall, bind_tc_ok]
  let den : reference.Register 160#usize := ⟨d⟩
  obtain ⟨option, optionCall, optionValue⟩ := spec_imp_exists (nonzero_new_spec den)
  have nonzero : wordsValue d ≠ 0 := Nat.ne_of_gt positive
  have optionSame : option = some den := by
    change option = (if wordsValue d = 0 then none else some den) at optionValue
    simpa only [if_neg nonzero] using optionValue
  rw [optionSame] at optionCall
  dsimp only [den] at optionCall
  let out : Rational := { negative := sign, numerator := ⟨a⟩, denominator := den }
  refine ⟨out, ?_, rfl, rfl, ?_, ?_⟩
  · unfold finishReduce
    simp only [signCall, bind_tc_ok, reference.Register.from_limbs, optionCall,
      NavierStokes3ViscosityProducerCapture.core.option.Option.unwrap_or_else]
    rfl
  · by_cases aZero : wordsValue a = 0
    · exact Or.inr aZero
    · left
      have zeroFalse : zero = false := by rw [zeroValue]; simp only [aZero, decide_false]
      change sign = negative
      cases negative <;> simp only [sign, reduceIte, zeroFalse, Bool.false_eq_true, not_false_eq_true, decide_true]
  · intro clear
    subst negative
    rfl

private def reduceMagnitudes (a d : Words) (zero : Bool) : Result (Words × Words) := do
  if zero then do
    let one ← from_u128 1#u128
    ok (a, one)
  else do
    let common ← gcd a d
    let one ← is_one common
    if one then ok (a, d) else do
      let num ← divide a common
      let den ← divide d common
      ok (num, den)

private theorem reduce_magnitudes_returns (a d : Words) (positive : 0 < wordsValue d)
    (zero : Bool) (zeroValue : zero = decide (wordsValue a = 0)) :
    ∃ num den factor, reduceMagnitudes a d zero = ok (num, den) ∧ 0 < factor ∧
      wordsValue num * factor = wordsValue a ∧ wordsValue den * factor = wordsValue d := by
  unfold reduceMagnitudes
  cases zero with
  | true =>
      have aZero : wordsValue a = 0 := of_decide_eq_true zeroValue.symm
      obtain ⟨one, oneCall, oneValue, _⟩ := spec_imp_exists (from_u128_spec 1#u128)
      simp only [reduceIte, oneCall, bind_tc_ok]
      refine ⟨a, one, wordsValue d, rfl, positive, ?_, ?_⟩
      · rw [aZero, zero_mul]
      · change wordsValue one = 1 at oneValue
        rw [oneValue, one_mul]
  | false =>
      have aNonzero : wordsValue a ≠ 0 := by
        intro equal
        rw [equal] at zeroValue
        contradiction
      have dNonzero : wordsValue d ≠ 0 := Nat.ne_of_gt positive
      obtain ⟨common, commonCall, commonValue⟩ := spec_imp_exists (gcd_spec a d aNonzero dNonzero)
      have commonPositive : 0 < wordsValue common := by
        rw [commonValue]
        exact Nat.gcd_pos_of_pos_right _ positive
      have numDivides : wordsValue common ∣ wordsValue a := by rw [commonValue]; exact Nat.gcd_dvd_left _ _
      have denDivides : wordsValue common ∣ wordsValue d := by rw [commonValue]; exact Nat.gcd_dvd_right _ _
      obtain ⟨one, oneCall, oneValue⟩ := spec_imp_exists (is_one_spec common)
      simp only [Bool.false_eq_true, reduceIte, commonCall, bind_tc_ok, oneCall]
      cases one with
      | true =>
          simp only [reduceIte]
          exact ⟨a, d, 1, rfl, by decide, by rw [mul_one], by rw [mul_one]⟩
      | false =>
          obtain ⟨num, numCall, numValue⟩ := spec_imp_exists (divide_spec a common commonPositive)
          obtain ⟨den, denCall, denValue⟩ := spec_imp_exists (divide_spec d common commonPositive)
          simp only [Bool.false_eq_true, reduceIte, numCall, bind_tc_ok, denCall]
          refine ⟨num, den, wordsValue common, rfl, commonPositive, ?_, ?_⟩
          · rw [numValue, Nat.div_mul_cancel numDivides]
          · rw [denValue, Nat.div_mul_cancel denDivides]

/-- No canonical-form premise is needed: the emitted reduction preserves value and denominator divisibility. -/
theorem reduce_spec (negative : Bool) (a d : Words) (positive : 0 < wordsValue d) :
    CertificateRational.reduce negative a d ⦃ out =>
      Valid out ∧ denominator out ∣ wordsValue d ∧
        rationalValue out = RationalMath.signedFraction negative (wordsValue a) (wordsValue d) ∧
        (negative = false → out.negative = false) ⦄ := by
  obtain ⟨zero, zeroCall, zeroValue⟩ := spec_imp_exists (is_zero_spec a)
  obtain ⟨num, den, factor, magnitudesCall, factorPositive, numFactor, denFactor⟩ :=
    reduce_magnitudes_returns a d positive zero zeroValue
  have denPositive : 0 < wordsValue den := by
    by_contra! notPositive
    have equal : wordsValue den = 0 := by omega
    rw [equal, zero_mul] at denFactor
    omega
  obtain ⟨out, outCall, outNum, outDen, outSign, outCleared⟩ := finish_reduce_returns negative num den denPositive
  have called : CertificateRational.reduce negative a d = ok out := by
    unfold CertificateRational.reduce
    rw [zeroCall, bind_tc_ok]
    change (do let (num, den) ← reduceMagnitudes a d zero; finishReduce negative num den) = ok out
    rw [magnitudesCall, bind_tc_ok]
    dsimp! only
    exact outCall
  rw [called, spec_ok]
  obtain ⟨valid, divides, value⟩ := RationalMath.common_factor negative a d out factor factorPositive positive
    (by rw [outNum]; exact numFactor) (by rw [outDen]; exact denFactor) (by
      rcases outSign with same | noNum
      · exact Or.inl same
      · exact Or.inr (outNum.trans noNum))
  exact ⟨valid, divides, value, outCleared⟩

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.reduce_spec
