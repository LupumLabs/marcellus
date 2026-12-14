import Navier.Stokes3ViscosityProducerCapture.RationalReduce
import Navier.Stokes3ViscosityProducerCapture.TrySuccess

/-! Successful source ceilings preserve the dyadic grid and both directed inequalities. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem array_ne_false (a b : Words)
    (called : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a b = ok false) : a = b := by
  let ra : reference.Register 160#usize := ⟨a⟩
  let rb : reference.Register 160#usize := ⟨b⟩
  obtain ⟨equal, equalCall, equalValue⟩ := spec_imp_exists (register_eq_spec ra rb)
  change core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok equal at equalCall
  unfold core.array.equality.PartialEqArray.ne at called
  rw [equalCall, bind_tc_ok] at called
  have same : ra = rb := by
    apply equalValue.mp
    cases equal <;> simp_all
  exact congrArg reference.Register.limbs same

private def reduceCeil (num den : Words) : Result (core.result.Result Rational Capacity) := do
  let out ← CertificateRational.reduce false num den
  ok (.Ok out)

private def finishCeil (num one : Words) (shift : U32) :
    Result (core.result.Result Rational Capacity) := do
  let result ← shift_left one shift
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | .Continue den => reduceCeil num den
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Rational
      (core.convert.FromSame Capacity) residual

private def chooseCeil (quotient scaled : Words) (shift : U32) (product : Words) :
    Result (core.result.Result Rational Capacity) := do
  let different ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 product scaled
  if different then
    let one ← from_u128 1#u128
    let reply ← add quotient one
    let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
    match flow with
    | .Continue sum => finishCeil sum one shift
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Rational (core.convert.FromSame Capacity) residual
  else
    let one ← from_u128 1#u128
    finishCeil quotient one shift

private def divideCeil (d : Words) (shift : U32) (scaled : Words) :
    Result (core.result.Result Rational Capacity) := do
  let quotient ← divide scaled d
  let reply ← multiply quotient d
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | .Continue product => chooseCeil quotient scaled shift product
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Rational (core.convert.FromSame Capacity) residual

private theorem finish_ceil_successful (num one : Words) (shift : U32) (out : Rational)
    (oneValue : wordsValue one = 1) (called : finishCeil num one shift = ok (.Ok out)) :
    Valid out ∧ out.negative = false ∧ denominator out ∣ 2 ^ shift.val ∧
      ((2 ^ shift.val : Nat) : ℚ) * rationalValue out = (wordsValue num : ℚ) := by
  unfold finishCeil at called
  obtain ⟨result, shiftCall, continuation⟩ := bind_successful _ _ _ called
  obtain ⟨den, resultOk, continuation⟩ :=
    try_successful (core.convert.FromSame Capacity) result (reduceCeil num) out
      (by cases result <;>
        simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
  rw [resultOk] at shiftCall
  have denValue := shift_left_successful one den shift shiftCall
  rw [oneValue, one_mul] at denValue
  have positive : 0 < wordsValue den := by rw [denValue]; exact Nat.two_pow_pos _
  unfold reduceCeil at continuation
  obtain ⟨actual, reduceCall, final⟩ := bind_successful _ _ _ continuation
  have same : actual = out := by simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using final
  rw [same] at reduceCall
  have meaning := reduce_spec false num den positive
  rw [reduceCall, spec_ok] at meaning
  obtain ⟨valid, divides, value, clear⟩ := meaning
  rw [denValue] at divides value
  refine ⟨valid, clear rfl, divides, ?_⟩
  simp only [RationalMath.signedFraction, Bool.false_eq_true, reduceIte, one_mul] at value
  rw [value]
  have nonzero : (((2 ^ shift.val : Nat) : ℚ)) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos shift.val).ne'
  field_simp

private theorem ceiling_data (a d : Words) (shift : U32) (out : Rational)
    (positive : 0 < wordsValue d)
    (called : CertificateRational.ceiling_quotient a d shift = ok (.Ok out)) :
    ∃ selected : Nat, Valid out ∧ out.negative = false ∧ denominator out ∣ 2 ^ shift.val ∧
      ((2 ^ shift.val : Nat) : ℚ) * rationalValue out = (selected : ℚ) ∧
      (selected = (wordsValue a * 2 ^ shift.val) / wordsValue d + 1 ∨
        (selected = (wordsValue a * 2 ^ shift.val) / wordsValue d ∧
          ((wordsValue a * 2 ^ shift.val) / wordsValue d) * wordsValue d = wordsValue a * 2 ^ shift.val)) := by
  unfold CertificateRational.ceiling_quotient at called
  obtain ⟨shiftResult, shiftCall, continuation⟩ := bind_successful _ _ _ called
  change (do
    let flow ← core.result.Result.Insts.CoreOpsTry.branch shiftResult
    match flow with
    | .Continue scaled => divideCeil d shift scaled
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Rational (core.convert.FromSame Capacity) residual) = ok (.Ok out) at continuation
  obtain ⟨scaled, shiftOk, continuation⟩ :=
    try_successful (core.convert.FromSame Capacity) shiftResult (divideCeil d shift) out
      (by cases shiftResult <;>
        simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
  rw [shiftOk] at shiftCall
  have scaledValue := shift_left_successful a scaled shift shiftCall
  unfold divideCeil at continuation
  obtain ⟨quotient, quotientCall, continuation⟩ := bind_successful _ _ _ continuation
  have quotientValue := divide_successful scaled d quotient positive quotientCall
  rw [scaledValue] at quotientValue
  obtain ⟨productResult, productCall, continuation⟩ := bind_successful _ _ _ continuation
  obtain ⟨product, productOk, continuation⟩ :=
    try_successful (core.convert.FromSame Capacity) productResult (chooseCeil quotient scaled shift) out
      (by cases productResult <;>
        simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
  rw [productOk] at productCall
  have productValue := multiply_successful quotient d product productCall
  unfold chooseCeil at continuation
  obtain ⟨different, differentCall, continuation⟩ := bind_successful _ _ _ continuation
  cases different with
  | true =>
      simp only [reduceIte] at continuation
      obtain ⟨one, oneCall, continuation⟩ := bind_successful _ _ _ continuation
      have oneValue := from_u128_successful 1#u128 one oneCall
      change wordsValue one = 1 at oneValue
      obtain ⟨sumResult, sumCall, continuation⟩ := bind_successful _ _ _ continuation
      obtain ⟨sum, sumOk, continuation⟩ :=
        try_successful (core.convert.FromSame Capacity) sumResult (fun sum => finishCeil sum one shift) out
          (by cases sumResult <;>
            simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
      rw [sumOk] at sumCall
      have sumValue := add_successful quotient one sum sumCall
      change finishCeil sum one shift = ok (.Ok out) at continuation
      obtain ⟨valid, clear, divides, value⟩ := finish_ceil_successful sum one shift out oneValue continuation
      refine ⟨wordsValue sum, valid, clear, divides, value, Or.inl ?_⟩
      rw [sumValue, quotientValue, oneValue]
  | false =>
      simp only [Bool.false_eq_true, reduceIte] at continuation
      have same := array_ne_false product scaled differentCall
      have exactProduct : wordsValue quotient * wordsValue d = wordsValue a * 2 ^ shift.val := by
        rw [← productValue, same, scaledValue]
      obtain ⟨one, oneCall, continuation⟩ := bind_successful _ _ _ continuation
      have oneValue := from_u128_successful 1#u128 one oneCall
      change wordsValue one = 1 at oneValue
      change finishCeil quotient one shift = ok (.Ok out) at continuation
      obtain ⟨valid, clear, divides, value⟩ := finish_ceil_successful quotient one shift out oneValue continuation
      refine ⟨wordsValue quotient, valid, clear, divides, value, Or.inr ⟨quotientValue, ?_⟩⟩
      rw [← quotientValue]
      exact exactProduct

private theorem ceil_bounds (number divisor selected : Nat) (positive : 0 < divisor)
    (choice : selected = number / divisor + 1 ∨ (selected = number / divisor ∧ (number / divisor) * divisor = number)) :
    (number : ℚ) / (divisor : ℚ) ≤ (selected : ℚ) ∧
      (selected : ℚ) ≤ (number : ℚ) / (divisor : ℚ) + 1 := by
  have lower : number ≤ selected * divisor := by
    rcases choice with increment | ⟨exact, same⟩
    · rw [increment]
      simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ number positive).le
    · rw [exact, same]
  have upper : selected * divisor ≤ number + divisor := by
    rcases choice with increment | ⟨exact, same⟩
    · rw [increment, Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    · rw [exact, same]
      omega
  have divisorPositive : (0 : ℚ) < divisor := by exact_mod_cast positive
  constructor
  · apply (div_le_iff₀ divisorPositive).mpr
    exact_mod_cast lower
  · calc
      (selected : ℚ) ≤ ((number : ℚ) + divisor) / divisor := by
        apply (le_div_iff₀ divisorPositive).mpr
        exact_mod_cast upper
      _ = (number : ℚ) / divisor + 1 := by field_simp

/-- The actual successful producer returns a grid point between the scaled input and one unit above it. -/
theorem ceiling_quotient_successful (a d : Words) (shift : U32) (out : Rational)
    (positive : 0 < wordsValue d)
    (called : CertificateRational.ceiling_quotient a d shift = ok (.Ok out)) :
    Valid out ∧ out.negative = false ∧ denominator out ∣ 2 ^ shift.val ∧
      ((2 ^ shift.val : Nat) : ℚ) * ((wordsValue a : ℚ) / wordsValue d) ≤
        ((2 ^ shift.val : Nat) : ℚ) * rationalValue out ∧
      ((2 ^ shift.val : Nat) : ℚ) * rationalValue out ≤
        ((2 ^ shift.val : Nat) : ℚ) * ((wordsValue a : ℚ) / wordsValue d) + 1 := by
  obtain ⟨selected, valid, clear, divides, value, choice⟩ := ceiling_data a d shift out positive called
  have bounds := ceil_bounds (wordsValue a * 2 ^ shift.val) (wordsValue d) selected positive choice
  have scaled : ((wordsValue a * 2 ^ shift.val : Nat) : ℚ) / wordsValue d =
      ((2 ^ shift.val : Nat) : ℚ) * ((wordsValue a : ℚ) / wordsValue d) := by
    rw [Nat.cast_mul]
    ring
  rw [scaled, ← value] at bounds
  exact ⟨valid, clear, divides, bounds⟩

/-- Success itself excludes the original negative-input refusal. -/
theorem dyadic_ceiling_successful (input out : Rational) (shift : U32) (valid : Valid input)
    (called : CertificateRational.dyadic_ceiling input shift = ok (.Ok out)) :
    Valid out ∧ out.negative = false ∧ denominator out ∣ 2 ^ shift.val ∧
      ((2 ^ shift.val : Nat) : ℚ) * rationalValue input ≤
        ((2 ^ shift.val : Nat) : ℚ) * rationalValue out ∧
      ((2 ^ shift.val : Nat) : ℚ) * rationalValue out ≤
        ((2 ^ shift.val : Nat) : ℚ) * rationalValue input + 1 := by
  unfold CertificateRational.dyadic_ceiling at called
  cases sign : input.negative with
  | true => simp only [sign, reduceIte] at called; cases called
  | false =>
      simp only [sign, Bool.false_eq_true, reduceIte, rational_num, rational_den, bind_tc_ok] at called
      obtain ⟨reply, replyCall, continuation⟩ := bind_successful _ _ _ called
      obtain ⟨actual, replyOk, continuation⟩ :=
        try_successful cartesian.stokes3.certificate.CertificateRefusal.Insts.CoreConvertFromCapacity
          reply (fun value => ok (.Ok value)) out
          (by cases reply <;>
            simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
      have same : actual = out := core.result.Result.Ok.inj (Result.ok.inj continuation)
      subst actual
      rw [replyOk] at replyCall
      have bound := ceiling_quotient_successful input.numerator.limbs input.denominator.limbs shift out valid replyCall
      simpa only [rationalValue, sign, Bool.false_eq_true, reduceIte, one_mul, numerator, denominator] using bound

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.ceiling_quotient_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.ceiling_quotient_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.dyadic_ceiling_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.dyadic_ceiling_successful
