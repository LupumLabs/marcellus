import Navier.Stokes3ViscosityProducerCapture.RationalReduce
import Navier.Stokes3ViscosityProducerCapture.TrySuccess

/-! Source-level meanings of the emitted exact-rational operations. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

/-- The unsigned result accommodates the signed minimum without signed negation. -/
theorem unsigned_abs_spec (x : I128) :
    NavierStokes3ViscosityProducerCapture.core.num.I128.unsigned_abs x
      ⦃ out => out.val = x.val.natAbs ⦄ := by
  have bound : x.val.natAbs < 2 ^ 128 := by
    have lower := x.hmin
    have upper := x.hmax
    have intBound : (x.val.natAbs : Int) < 2 ^ 128 := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> scalar_tac
    exact_mod_cast intBound
  unfold NavierStokes3ViscosityProducerCapture.core.num.I128.unsigned_abs
  simp only [spec_ok]
  change x.val.natAbs % 2 ^ 128 = x.val.natAbs
  exact Nat.mod_eq_of_lt bound

namespace RationalOperations

theorem signed_natAbs (n : Int) (d : Nat) :
    RationalMath.signedFraction (decide (n < 0)) n.natAbs d = (n : ℚ) / (d : ℚ) := by
  unfold RationalMath.signedFraction
  by_cases negative : n < 0
  · have absolute : (n.natAbs : ℚ) = -(n : ℚ) := by
      have integer := (Int.natCast_natAbs n).trans (abs_of_neg negative)
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun z : Int => (z : ℚ)) integer
    simp only [negative, decide_true, reduceIte, neg_one_mul, absolute, neg_neg]
  · have absolute : (n.natAbs : ℚ) = (n : ℚ) := by
      have integer := (Int.natCast_natAbs n).trans (abs_of_nonneg (by omega))
      simpa only [Int.cast_natCast] using congrArg (fun z : Int => (z : ℚ)) integer
    simp only [negative, decide_false, Bool.false_eq_true, reduceIte, one_mul, absolute]

theorem signed_mul (negativeA negativeB : Bool) (a b d e : Nat) :
    RationalMath.signedFraction (negativeA != negativeB) (a * b) (d * e) =
      RationalMath.signedFraction negativeA a d * RationalMath.signedFraction negativeB b e := by
  cases negativeA <;> cases negativeB <;>
    simp [RationalMath.signedFraction, Nat.cast_mul] <;> ring

theorem signed_inv (negative : Bool) (n d : Nat) :
    RationalMath.signedFraction negative d n = (RationalMath.signedFraction negative n d)⁻¹ := by
  cases negative <;> simp [RationalMath.signedFraction, inv_div, neg_div]

private theorem new_returns (n : I128) (d : U128) (positive : 0 < d.val) :
    ∃ out, CertificateRational.new n d = ok (.Ok out) ∧ Valid out ∧
      rationalValue out = (n.val : ℚ) / (d.val : ℚ) ∧
      (0 ≤ n.val → out.negative = false) := by
  obtain ⟨abs, absCall, absValue⟩ := spec_imp_exists (unsigned_abs_spec n)
  obtain ⟨a, aCall, aValue, _⟩ := spec_imp_exists (from_u128_spec abs)
  obtain ⟨b, bCall, bValue, _⟩ := spec_imp_exists (from_u128_spec d)
  have denominatorPositive : 0 < wordsValue b := by rw [bValue]; exact positive
  obtain ⟨out, outCall, valid, _, meaning, cleared⟩ :=
    spec_imp_exists (reduce_spec (n < 0#i128) a b denominatorPositive)
  refine ⟨out, ?_, valid, ?_, ?_⟩
  · have nonzero : d ≠ 0#u128 := by scalar_tac
    unfold CertificateRational.new
    simp only [if_neg nonzero, absCall, bind_tc_ok, aCall, bCall, outCall]
  · rw [aValue, absValue, bValue] at meaning
    exact meaning.trans (signed_natAbs n.val d.val)
  · intro nonnegative
    apply cleared
    exact decide_eq_false_iff_not.mpr (by scalar_tac)

private theorem exact_returns (nu : Exact) (positive : 0 < nu.d.val) :
    ∃ out, CertificateRational.exact nu = ok out ∧ Valid out ∧
      rationalValue out = (nu.n.val : ℚ) / (nu.d.val : ℚ) ∧
      (0 ≤ nu.n.val → out.negative = false) := by
  obtain ⟨absN, absNCall, absNValue⟩ := spec_imp_exists (unsigned_abs_spec nu.n)
  obtain ⟨a, aCall, aValue, _⟩ := spec_imp_exists (from_u128_spec absN)
  obtain ⟨absD, absDCall, absDValue⟩ := spec_imp_exists (unsigned_abs_spec nu.d)
  obtain ⟨b, bCall, bValue, _⟩ := spec_imp_exists (from_u128_spec absD)
  have positiveAbs : 0 < nu.d.val.natAbs := by omega
  have denominatorPositive : 0 < wordsValue b := by rw [bValue, absDValue]; exact positiveAbs
  obtain ⟨out, outCall, valid, _, meaning, cleared⟩ :=
    spec_imp_exists (reduce_spec (nu.n < 0#i128) a b denominatorPositive)
  refine ⟨out, ?_, valid, ?_, ?_⟩
  · unfold CertificateRational.exact
    simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.numerator,
      NavierStokes3ViscosityProducerCapture.cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.denominator,
      bind_tc_ok, absNCall, aCall, absDCall, bCall, outCall]
  · rw [aValue, absNValue, bValue, absDValue] at meaning
    have denSame : (nu.d.val.natAbs : ℚ) = (nu.d.val : ℚ) := by
      have integer := (Int.natCast_natAbs nu.d.val).trans (abs_of_pos positive)
      simpa only [Int.cast_natCast] using congrArg (fun z : Int => (z : ℚ)) integer
    exact meaning.trans ((signed_natAbs nu.n.val nu.d.val.natAbs).trans (by rw [denSame]))
  · intro nonnegative
    apply cleared
    exact decide_eq_false_iff_not.mpr (by scalar_tac)

private def reduceProduct (negative : Bool) (num den : Words) :
    Result (core.result.Result Rational Capacity) := do
  let out ← CertificateRational.reduce negative num den
  ok (.Ok out)

private def productTail (x y : Rational) (num : Words) :
    Result (core.result.Result Rational Capacity) := do
  let reply ← multiply x.denominator.limbs y.denominator.limbs
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | .Continue den => reduceProduct (x.negative != y.negative) num den
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Rational (core.convert.FromSame Capacity) residual

end RationalOperations

theorem new_spec (n : I128) (d : U128) (positive : 0 < d.val) :
    CertificateRational.new n d ⦃ reply => ∃ out, reply = .Ok out ∧ Valid out ∧
      rationalValue out = (n.val : ℚ) / (d.val : ℚ) ∧
      (0 ≤ n.val → out.negative = false) ⦄ := by
  obtain ⟨out, call, valid, meaning, sign⟩ := RationalOperations.new_returns n d positive
  rw [call, spec_ok]
  exact ⟨out, rfl, valid, meaning, sign⟩

theorem new_successful (n : I128) (d : U128) (out : Rational) (positive : 0 < d.val)
    (called : CertificateRational.new n d = ok (.Ok out)) :
    Valid out ∧ rationalValue out = (n.val : ℚ) / (d.val : ℚ) := by
  have meaning := new_spec n d positive
  rw [called, spec_ok] at meaning
  obtain ⟨out', same, valid, value, _⟩ := meaning
  cases same
  exact ⟨valid, value⟩

theorem exact_spec (nu : Exact) (positive : 0 < nu.d.val) :
    CertificateRational.exact nu ⦃ out =>
      Valid out ∧ rationalValue out = (nu.n.val : ℚ) / (nu.d.val : ℚ) ⦄ := by
  obtain ⟨out, call, valid, value, _⟩ := RationalOperations.exact_returns nu positive
  rw [call, spec_ok]
  exact ⟨valid, value⟩

theorem exact_nonnegative_spec (nu : Exact) (positive : 0 < nu.d.val) (nonnegative : 0 ≤ nu.n.val) :
    CertificateRational.exact nu ⦃ out => Valid out ∧
      rationalValue out = (nu.n.val : ℚ) / (nu.d.val : ℚ) ∧ out.negative = false ⦄ := by
  obtain ⟨out, call, valid, value, sign⟩ := RationalOperations.exact_returns nu positive
  rw [call, spec_ok]
  exact ⟨valid, value, sign nonnegative⟩

/-- Both original Capacity exits remain outside the successful-call contract. -/
theorem rational_multiply_successful (x y out : Rational) (validX : Valid x) (validY : Valid y)
    (called : CertificateRational.multiply x y = ok (.Ok out)) :
    Valid out ∧ rationalValue out = rationalValue x * rationalValue y := by
  unfold CertificateRational.multiply at called
  simp only [rational_num, rational_den, bind_tc_ok] at called
  obtain ⟨numReply, numCall, afterNum⟩ := bind_successful _ _ _ called
  change (do
    let flow ← core.result.Result.Insts.CoreOpsTry.branch numReply
    match flow with
    | .Continue num => RationalOperations.productTail x y num
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Rational (core.convert.FromSame Capacity) residual) = ok (.Ok out) at afterNum
  obtain ⟨num, numSuccess, afterNum⟩ :=
    try_successful (core.convert.FromSame Capacity) numReply (RationalOperations.productTail x y) out
      (by cases numReply <;>
        simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using afterNum)
  rw [numSuccess] at numCall
  unfold RationalOperations.productTail at afterNum
  obtain ⟨denReply, denCall, afterDen⟩ := bind_successful _ _ _ afterNum
  obtain ⟨den, denSuccess, afterDen⟩ :=
    try_successful (core.convert.FromSame Capacity) denReply
      (RationalOperations.reduceProduct (x.negative != y.negative) num) out
      (by cases denReply <;>
        simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using afterDen)
  rw [denSuccess] at denCall
  unfold RationalOperations.reduceProduct at afterDen
  obtain ⟨reduced, reducedCall, finalCall⟩ := bind_successful _ _ _ afterDen
  have same : reduced = out := core.result.Result.Ok.inj (Result.ok.inj finalCall)
  subst out
  have numValue := multiply_successful x.numerator.limbs y.numerator.limbs num numCall
  have denValue := multiply_successful x.denominator.limbs y.denominator.limbs den denCall
  have positive : 0 < wordsValue den := by
    rw [denValue]
    exact Nat.mul_pos validX validY
  have meaning := reduce_spec (x.negative != y.negative) num den positive
  rw [reducedCall, spec_ok] at meaning
  refine ⟨meaning.1, ?_⟩
  have value := meaning.2.2.1
  rw [numValue, denValue] at value
  exact value.trans (RationalOperations.signed_mul x.negative y.negative
    (numerator x) (numerator y) (denominator x) (denominator y))

theorem reciprocal_spec (r : Rational) (_valid : Valid r) (nonzero : rationalValue r ≠ 0) :
    CertificateRational.reciprocal r ⦃ reply => ∃ out, reply = some out ∧
      Valid out ∧ rationalValue out = (rationalValue r)⁻¹ ⦄ := by
  have numeratorNonzero : numerator r ≠ 0 := by
    intro zero
    exact nonzero (by simp only [rationalValue, zero, Nat.cast_zero, mul_zero, zero_div])
  obtain ⟨zero, zeroCall, zeroValue⟩ := spec_imp_exists (rational_is_zero_spec r)
  have zeroFalse : zero = false := by
    rw [zeroValue]
    exact decide_eq_false_iff_not.mpr numeratorNonzero
  rw [zeroFalse] at zeroCall
  obtain ⟨out, outCall, validOut, _, value, _⟩ :=
    spec_imp_exists (reduce_spec r.negative r.denominator.limbs r.numerator.limbs
      (Nat.pos_of_ne_zero numeratorNonzero))
  have called : CertificateRational.reciprocal r = ok (some out) := by
    unfold CertificateRational.reciprocal
    rw [zeroCall, bind_tc_ok]
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true,
      NavierStokes3ViscosityProducerCapture.core.bool.Bool.then, reduceIte,
      CertificateRational.reciprocal.closure.Insts.CoreOpsFunctionFnOnceTupleCertificateRational.call_once,
      rational_den, rational_num, bind_tc_ok, outCall]
  rw [called, spec_ok]
  refine ⟨out, rfl, validOut, ?_⟩
  exact value.trans (RationalOperations.signed_inv r.negative (numerator r) (denominator r))

namespace RationalOperationControls

theorem zero_denominator_refused (n : I128) :
    CertificateRational.new n 0#u128 = ok (.Err
      NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.CertificateRefusal.ZeroDenominator) := by
  simp only [CertificateRational.new, reduceIte]

def minimum : I128 := ⟨BitVec.ofNat 128 (2 ^ 127)⟩

theorem minimum_value : minimum.val = -(2 ^ 127) := by decide

theorem minimum_constructed : CertificateRational.new minimum 1#u128
    ⦃ reply => ∃ out, reply = .Ok out ∧ Valid out ∧ rationalValue out = -(2 ^ 127 : ℚ) ⦄ := by
  apply spec_mono (new_spec minimum 1#u128 (by decide))
  rintro reply ⟨out, same, valid, value, _⟩
  refine ⟨out, same, valid, ?_⟩
  rw [minimum_value] at value
  norm_num at value ⊢
  exact value

def physicalNu : Exact := { n := 1#i128, d := 20#i128 }

theorem physical_viscosity_exact : CertificateRational.exact physicalNu
    ⦃ out => Valid out ∧ rationalValue out = 1 / 20 ∧ out.negative = false ⦄ := by
  apply spec_mono (exact_nonnegative_spec physicalNu (by decide) (by decide))
  intro out meaning
  exact ⟨meaning.1, meaning.2.1, meaning.2.2⟩

/-- This also covers a raw negative-zero representation, without normalizing it first. -/
theorem zero_reciprocal_none (r : Rational) (zero : numerator r = 0) :
    CertificateRational.reciprocal r = ok none := by
  obtain ⟨out, call, meaning⟩ := spec_imp_exists (rational_is_zero_spec r)
  have outTrue : out = true := by simpa only [zero, decide_true] using meaning
  rw [outTrue] at call
  unfold CertificateRational.reciprocal
  rw [call, bind_tc_ok]
  rfl

def negativeThree : I128 := ⟨BitVec.ofInt 128 (-3)⟩

theorem negative_fraction_reciprocal : ∃ r inverse,
    CertificateRational.new negativeThree 5#u128 = ok (.Ok r) ∧
      CertificateRational.reciprocal r = ok (some inverse) ∧ Valid r ∧ Valid inverse ∧
      rationalValue r = -3 / 5 ∧ rationalValue inverse = -5 / 3 := by
  obtain ⟨r, newCall, valid, value, _⟩ := RationalOperations.new_returns negativeThree 5#u128 (by decide)
  have rValue : rationalValue r = (-3 : ℚ) / 5 := value
  have nonzero : rationalValue r ≠ 0 := by rw [rValue]; norm_num
  obtain ⟨reply, reciprocalCall, inverse, same, validInverse, inverseValue⟩ :=
    spec_imp_exists (reciprocal_spec r valid nonzero)
  rw [same] at reciprocalCall
  refine ⟨r, inverse, newCall, reciprocalCall, valid, validInverse, rValue, ?_⟩
  rw [inverseValue, rValue]
  norm_num

theorem numerator_capacity (x y : Rational) (error : Capacity)
    (called : multiply x.numerator.limbs y.numerator.limbs = ok (.Err error)) :
    CertificateRational.multiply x y = ok (.Err error) := by
  unfold CertificateRational.multiply
  simp only [rational_num, bind_tc_ok, called, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem denominator_capacity (x y : Rational) (product : Words) (error : Capacity)
    (numCall : multiply x.numerator.limbs y.numerator.limbs = ok (.Ok product))
    (denCall : multiply x.denominator.limbs y.denominator.limbs = ok (.Err error)) :
    CertificateRational.multiply x y = ok (.Err error) := by
  unfold CertificateRational.multiply
  simp only [rational_num, rational_den, bind_tc_ok, numCall, denCall,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end RationalOperationControls

/-- info: 'Navier.Stokes3ViscosityProducerCapture.unsigned_abs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unsigned_abs_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperations.signed_natAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperations.signed_natAbs

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperations.signed_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperations.signed_mul

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperations.signed_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperations.signed_inv

/-- info: 'Navier.Stokes3ViscosityProducerCapture.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.new_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms new_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.exact_nonnegative_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_nonnegative_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_multiply_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_multiply_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.reciprocal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.zero_denominator_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.zero_denominator_refused

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.minimum_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.minimum_value

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.minimum_constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.minimum_constructed

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.physical_viscosity_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.physical_viscosity_exact

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.zero_reciprocal_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.zero_reciprocal_none

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.negative_fraction_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.negative_fraction_reciprocal

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.numerator_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.numerator_capacity

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RationalOperationControls.denominator_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalOperationControls.denominator_capacity

end Navier.Stokes3ViscosityProducerCapture
