import Navier.Verification.PacketDelayTotality
import Navier.MotionAdmissionSource.Funs

/-! Admission for the extracted motion constructor using accepted arithmetic providers.
The theorem concerns the emitted Lean model. -/
namespace Navier.Verification.MotionAdmission

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open reference.history
open Navier.SourceProofs
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.FiniteDecoding

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 16384

/-- Raw-word admission: finite positive circumference and a finite signed velocity. -/
def WordsAdmitted (lengthBits velocityBits : Std.U64) : Prop :=
  Word.Admitted lengthBits ∧ 0 < Word.magnitude lengthBits ∧
    Word.exponent velocityBits < 2047

private instance wordAdmittedDecidable (word : Std.U64) : Decidable (Word.Admitted word) := by
  unfold Word.Admitted
  infer_instance

/-- The source's refusal order, specified independently of any constructor output. -/
def refusal (lengthBits velocityBits : Std.U64) : Option HistoryError :=
  if Word.exponent lengthBits = 2047 then some (.Nonfinite .Circumference)
  else if ¬Word.Admitted lengthBits then some (.Negative .Circumference)
  else if Word.magnitude lengthBits = 0 then some .ZeroCircumference
  else if Word.exponent velocityBits = 2047 then some (.Nonfinite .CarrierVelocity)
  else none

theorem refusal_none_iff (lengthBits velocityBits : Std.U64) :
    refusal lengthBits velocityBits = none ↔ WordsAdmitted lengthBits velocityBits := by
  have length_bound := Word.exponent_bound lengthBits
  have velocity_bound := Word.exponent_bound velocityBits
  unfold refusal WordsAdmitted
  split_ifs
  all_goals simp_all [Word.Admitted]
  all_goals omega

theorem refusal_nonfinite_length (lengthBits velocityBits : Std.U64)
    (nonfinite : Word.exponent lengthBits = 2047) :
    refusal lengthBits velocityBits = some (.Nonfinite .Circumference) := by
  simp only [refusal, nonfinite, ↓reduceIte]

theorem refusal_negative_length (lengthBits velocityBits : Std.U64)
    (finite : Word.exponent lengthBits < 2047) (negative : ¬Word.Admitted lengthBits) :
    refusal lengthBits velocityBits = some (.Negative .Circumference) := by
  simp only [refusal, Nat.ne_of_lt finite, ↓reduceIte, negative, not_false_eq_true]

theorem refusal_zero_length (lengthBits velocityBits : Std.U64)
    (admitted : Word.Admitted lengthBits) (zero : Word.magnitude lengthBits = 0) :
    refusal lengthBits velocityBits = some .ZeroCircumference := by
  simp only [refusal, Nat.ne_of_lt admitted.1, ↓reduceIte, admitted, not_true_eq_false, zero]

theorem refusal_nonfinite_velocity (lengthBits velocityBits : Std.U64)
    (admitted : Word.Admitted lengthBits) (positive : 0 < Word.magnitude lengthBits)
    (nonfinite : Word.exponent velocityBits = 2047) :
    refusal lengthBits velocityBits = some (.Nonfinite .CarrierVelocity) := by
  simp only [refusal, Nat.ne_of_lt admitted.1, ↓reduceIte, admitted, not_true_eq_false,
    Nat.ne_of_gt positive, nonfinite]

/-- Exact successful-result specification, without a constructor-return premise. -/
structure Encoding (lengthBits velocityBits : Std.U64) (motion : CircleMotion) : Prop where
  length_value : denote motion.length = Word.magnitude lengthBits
  length_positive : 0 < denote motion.length
  modulus_value : denote motion.modulus = denote motion.length * 2 ^ 1074
  half_period_value : denote motion.half_period = denote motion.length * 2 ^ 1073
  velocity_decoded : FiniteDecoded velocityBits motion.velocity
  length_decoded : ∃ value,
    reference.history.nonnegative lengthBits .Circumference = ok (.Ok value) ∧
    NavierArithmeticSource.reference.history.decoded 33#usize value .Circumference =
      ok (.Ok motion.length)
  modulus_placed :
    NavierArithmeticSource.reference.history.place 66#usize motion.length 1074#usize .Position =
      ok (.Ok motion.modulus)
  half_period_placed :
    NavierArithmeticSource.reference.history.place 66#usize motion.length 1073#usize .Position =
      ok (.Ok motion.half_period)
  velocity_call : NavierArithmeticSource.binary64.Finite.from_bits velocityBits =
    ok (some motion.velocity)

def ResultSpec (lengthBits velocityBits : Std.U64)
    (returned : core.result.Result CircleMotion HistoryError) : Prop :=
  match returned with
  | .Ok motion => WordsAdmitted lengthBits velocityBits ∧ Encoding lengthBits velocityBits motion
  | .Err error => refusal lengthBits velocityBits = some error

theorem encoding_motion_inputs (lengthBits velocityBits : Std.U64) (motion : CircleMotion)
    (encoding : Encoding lengthBits velocityBits motion) :
    PacketDelayTotality.MotionInputs motion := by
  refine ⟨?_, encoding.velocity_decoded.1.2.2⟩
  rw [encoding.modulus_value]
  exact Nat.mul_pos encoding.length_positive (Nat.two_pow_pos _)

theorem encoding_half_period_positive (lengthBits velocityBits : Std.U64) (motion : CircleMotion)
    (encoding : Encoding lengthBits velocityBits motion) : 0 < denote motion.half_period := by
  rw [encoding.half_period_value]
  exact Nat.mul_pos encoding.length_positive (Nat.two_pow_pos _)

theorem encoding_modulus_twice_half_period (lengthBits velocityBits : Std.U64)
    (motion : CircleMotion) (encoding : Encoding lengthBits velocityBits motion) :
    denote motion.modulus = 2 * denote motion.half_period := by
  rw [encoding.modulus_value, encoding.half_period_value]
  rw [show 1074 = 1073 + 1 by decide, pow_succ]
  omega

theorem decoded33_capacity (value : binary64.Nonnegative) (valid : MagnitudeValid value) :
    scaledMagnitude value < radix ^ 33 := by
  exact (magnitude_bound value valid).trans (by
    change 2 ^ 2098 < (2 ^ 64) ^ 33
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide))

theorem decoded33_success (value : binary64.Nonnegative) (valid : MagnitudeValid value) :
    ∃ length, NavierArithmeticSource.reference.history.decoded 33#usize value .Circumference =
      ok (.Ok length) ∧ denote length = scaledMagnitude value :=
  ReleaseTiming.decoded_success 33#usize value .Circumference (by decide)
    (decoded33_capacity value valid)

/-- Every 33-limb register fits after either constructor shift, even without a decoder invariant. -/
theorem shifted66_capacity (length : reference.Register 33#usize) (shift : Nat)
    (bounded : shift ≤ 1074) : denote length * 2 ^ shift < radix ^ 66 := by
  have small : denote length < 2 ^ 2112 := by
    have small := denote_bound length
    change denote length < (2 ^ 64) ^ 33 at small
    rw [← pow_mul] at small
    exact small
  have shifted : denote length * 2 ^ shift < 2 ^ (2112 + shift) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
  apply shifted.trans_le
  change 2 ^ (2112 + shift) ≤ 2 ^ (64 * 66)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem modulus_placement_success (length : reference.Register 33#usize) :
    ∃ modulus, NavierArithmeticSource.reference.history.place 66#usize length 1074#usize .Position =
      ok (.Ok modulus) ∧ denote modulus = denote length * 2 ^ 1074 :=
  ReleaseTiming.place_success length 1074#usize .Position (by decide) (by decide)
    (shifted66_capacity length 1074 (by decide))

theorem half_period_placement_success (length : reference.Register 33#usize) :
    ∃ half, NavierArithmeticSource.reference.history.place 66#usize length 1073#usize .Position =
      ok (.Ok half) ∧ denote half = denote length * 2 ^ 1073 :=
  ReleaseTiming.place_success length 1073#usize .Position (by decide) (by decide)
    (shifted66_capacity length 1073 (by decide))

/-- Positive placement provides the actual expect call with Some. -/
theorem placements_nonzero (length : reference.Register 33#usize) (positive : 0 < denote length) :
    ∃ modulus half,
      NavierArithmeticSource.reference.history.place 66#usize length 1074#usize .Position =
        ok (.Ok modulus) ∧
      NavierArithmeticSource.reference.history.place 66#usize length 1073#usize .Position =
        ok (.Ok half) ∧
      NavierArithmeticSource.reference.NonZeroRegister.new modulus = ok (some modulus) ∧
      denote modulus = denote length * 2 ^ 1074 ∧
      denote half = denote length * 2 ^ 1073 ∧
      0 < denote modulus ∧ 0 < denote half ∧ denote modulus = 2 * denote half := by
  obtain ⟨modulus, modulus_call, modulus_value⟩ := modulus_placement_success length
  obtain ⟨half, half_call, half_value⟩ := half_period_placement_success length
  have modulus_positive : 0 < denote modulus := by
    rw [modulus_value]
    exact Nat.mul_pos positive (Nat.two_pow_pos _)
  have half_positive : 0 < denote half := by
    rw [half_value]
    exact Nat.mul_pos positive (Nat.two_pow_pos _)
  obtain ⟨returned, nonzero_call, nonzero_value⟩ := spec_imp_exists (nonzero_new_spec modulus)
  have same : returned = some modulus := by
    simpa only [Nat.ne_of_gt modulus_positive, ↓reduceIte] using nonzero_value
  rw [same] at nonzero_call
  refine ⟨modulus, half, modulus_call, half_call, nonzero_call, modulus_value, half_value,
    modulus_positive, half_positive, ?_⟩
  rw [modulus_value, half_value, show 1074 = 1073 + 1 by decide, pow_succ]
  omega

theorem circumference_decoder_spec (word : Std.U64) :
    reference.history.nonnegative word .Circumference ⦃ returned =>
      match returned with
      | .Ok value => Word.Decoded word value
      | .Err error =>
          (error = .Nonfinite .Circumference ∧ Word.exponent word = 2047) ∨
          (error = .Negative .Circumference ∧ Word.exponent word < 2047 ∧
            ¬Word.Admitted word) ⦄ := by
  obtain ⟨returned, called, decoded⟩ := spec_imp_exists (Word.from_bits_spec word)
  have shared : binary64.Nonnegative.from_bits word =
      NavierSource.binary64.Nonnegative.from_bits word := rfl
  unfold reference.history.nonnegative
  rw [shared, called, bind_tc_ok]
  cases returned with
  | Ok value => exact decoded
  | Err error =>
    cases error with
    | Nonfinite => exact Or.inl ⟨rfl, decoded⟩
    | Negative =>
      refine Or.inr ⟨rfl, decoded.1, ?_⟩
      intro admitted
      rcases admitted.2 with sign | ⟨exponent, fraction⟩
      · exact decoded.2.1 sign
      · rcases decoded.2.2 with ne | ne
        · exact ne exponent
        · exact ne fraction

theorem circumference_decoder_admitted (word : Std.U64) (admitted : Word.Admitted word) :
    ∃ value, reference.history.nonnegative word .Circumference = ok (.Ok value) ∧
      Word.Decoded word value := by
  have finite := admitted.1
  obtain ⟨returned, called, decoded⟩ := spec_imp_exists (circumference_decoder_spec word)
  cases returned with
  | Ok value => exact ⟨value, called, decoded⟩
  | Err error =>
    rcases decoded with ⟨_, nonfinite⟩ | ⟨_, _, negative⟩
    · omega
    · exact False.elim (negative admitted)

theorem circumference_decoding_success (word : Std.U64) (admitted : Word.Admitted word) :
    ∃ value length,
      reference.history.nonnegative word .Circumference = ok (.Ok value) ∧
      NavierArithmeticSource.reference.history.decoded 33#usize value .Circumference =
        ok (.Ok length) ∧
      Word.Decoded word value ∧ denote length = Word.magnitude word := by
  obtain ⟨value, value_call, decoded⟩ := circumference_decoder_admitted word admitted
  obtain ⟨length, length_call, length_value⟩ := decoded33_success value decoded.2.2
  exact ⟨value, length, value_call, length_call, decoded, length_value.trans decoded.2.1⟩

theorem velocity_decoder_admitted (word : Std.U64) (finite : Word.exponent word < 2047) :
    ∃ velocity, NavierArithmeticSource.binary64.Finite.from_bits word = ok (some velocity) ∧
      FiniteDecoded word velocity ∧ MagnitudeValid velocity.magnitude := by
  obtain ⟨returned, called, decoded⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases returned with
  | some velocity => exact ⟨velocity, called, decoded, decoded.1.2.2⟩
  | none => omega

/-- This name denotes the actual retained emitted constructor, with no replacement body. -/
abbrev actual_new := NavierMotionAdmissionSource.reference.history.CircleMotion.new

private theorem decoded_shared (width : Std.Usize) (value : binary64.Nonnegative)
    (quantity : HistoryQuantity) :
    NavierMotionAdmissionSource.reference.history.decoded width value quantity =
      NavierArithmeticSource.reference.history.decoded width value quantity := rfl

private theorem place_shared {width : Std.Usize} (target : Std.Usize)
    (value : reference.Register width) (shift : Std.Usize) (quantity : HistoryQuantity) :
    NavierMotionAdmissionSource.reference.history.place target value shift quantity =
      NavierArithmeticSource.reference.history.place target value shift quantity := rfl

private theorem finite_shared (word : Std.U64) :
    NavierMotionAdmissionSource.binary64.Finite.from_bits word =
      NavierArithmeticSource.binary64.Finite.from_bits word := rfl

/-- Actual source-derived expect returns its Some value; its None branch is panic. -/
theorem actual_expect_some {T : Type} (value : T) (message : Str) :
    NavierMotionAdmissionSource.core.option.Option.expect (some value) message = ok value := rfl

theorem actual_expect_none {T : Type} (message : Str) :
    NavierMotionAdmissionSource.core.option.Option.expect (none : Option T) message =
      fail .panic := rfl

/-- Unconditional normality and exact source-ordered result of the actual emitted body. -/
theorem actual_new_spec (lengthBits velocityBits : Std.U64) :
    actual_new lengthBits velocityBits ⦃ ResultSpec lengthBits velocityBits ⦄ := by
  obtain ⟨returned, called, decoded⟩ := spec_imp_exists (circumference_decoder_spec lengthBits)
  unfold actual_new NavierMotionAdmissionSource.reference.history.CircleMotion.new
  simp only [NavierMotionAdmissionSource.reference.history.CircleMotion,
    NavierMotionAdmissionSource.reference.history.HistoryError,
    NavierMotionAdmissionSource.reference.history.nonnegative,
    NavierMotionAdmissionSource.reference.Register.is_zero,
    NavierMotionAdmissionSource.reference.NonZeroRegister.new]
  rw [called, bind_tc_ok]
  cases returned with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, spec_ok, ResultSpec]
    rcases decoded with ⟨rfl, nonfinite⟩ | ⟨rfl, finite, negative⟩
    · exact refusal_nonfinite_length lengthBits velocityBits nonfinite
    · exact refusal_negative_length lengthBits velocityBits finite negative
  | Ok value =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨length, length_call, length_value⟩ := decoded33_success value decoded.2.2
    have exact_length : denote length = Word.magnitude lengthBits :=
      length_value.trans decoded.2.1
    rw [← decoded_shared] at length_call
    rw [length_call, bind_tc_ok]
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨zero, zero_call, zero_value⟩ := spec_imp_exists (is_zero_spec length)
    rw [zero_call, bind_tc_ok]
    cases zero with
    | true =>
      simp only [↓reduceIte, spec_ok, ResultSpec]
      exact refusal_zero_length lengthBits velocityBits decoded.1
        (exact_length.symm.trans (zero_value.mp rfl))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have positive : 0 < denote length := by
        have nonzero : denote length ≠ 0 := by
          intro equal
          have impossible := zero_value.mpr equal
          cases impossible
        exact Nat.pos_of_ne_zero nonzero
      by_cases nonfinite : Word.exponent velocityBits = 2047
      · have velocity_call := finite_nonfinite velocityBits nonfinite
        rw [← finite_shared] at velocity_call
        simp! only [velocity_call, bind_tc_ok,
          NavierMotionAdmissionSource.core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, spec_ok, ResultSpec]
        exact refusal_nonfinite_velocity lengthBits velocityBits decoded.1
          (exact_length ▸ positive) nonfinite
      · have finite : Word.exponent velocityBits < 2047 := by
          have bound := Word.exponent_bound velocityBits
          omega
        obtain ⟨velocity, velocity_call, velocity_decoded, _⟩ :=
          velocity_decoder_admitted velocityBits finite
        rw [← finite_shared] at velocity_call
        obtain ⟨modulus, half, modulus_call, half_call, nonzero_call,
          modulus_value, half_value, _, _, _⟩ := placements_nonzero length positive
        rw [← place_shared] at modulus_call half_call
        simp! only [velocity_call, bind_tc_ok,
          NavierMotionAdmissionSource.core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,
          modulus_call, half_call, nonzero_call, actual_expect_some, spec_ok, ResultSpec]
        refine ⟨⟨decoded.1, exact_length ▸ positive, finite⟩,
          ⟨exact_length, positive, modulus_value, half_value, velocity_decoded,
            ⟨value, called, ?_⟩, ?_, ?_, ?_⟩⟩
        · simpa only [decoded_shared] using length_call
        · simpa only [place_shared] using modulus_call
        · simpa only [place_shared] using half_call
        · simpa only [finite_shared] using velocity_call

/-- The actual constructor always returns a typed Rust result on every raw input pair. -/
theorem actual_new_total (lengthBits velocityBits : Std.U64) :
    ∃ returned, actual_new lengthBits velocityBits = ok returned ∧
      ResultSpec lengthBits velocityBits returned :=
  spec_imp_exists (actual_new_spec lengthBits velocityBits)

theorem actual_new_ne_fail (lengthBits velocityBits : Std.U64) (error : Error) :
    actual_new lengthBits velocityBits ≠ fail error := by
  obtain ⟨returned, called, _⟩ := actual_new_total lengthBits velocityBits
  rw [called]
  intro impossible
  cases impossible

theorem actual_new_no_capacity (lengthBits velocityBits : Std.U64) (quantity : HistoryQuantity) :
    actual_new lengthBits velocityBits ≠ ok (.Err (.Capacity quantity)) := by
  intro actual
  have impossible : refusal lengthBits velocityBits = some (.Capacity quantity) := by
    simpa only [actual, spec_ok, ResultSpec] using actual_new_spec lengthBits velocityBits
  unfold refusal at impossible
  split_ifs at impossible <;> cases impossible

/-- No leaf-normality premise: positivity forces the actual nonzero/expect fragment to return. -/
theorem actual_expect_after_placement (length : reference.Register 33#usize)
    (positive : 0 < denote length) (message : Str) :
    ∃ modulus,
      NavierMotionAdmissionSource.reference.history.place 66#usize length 1074#usize .Position =
        ok (.Ok modulus) ∧
      0 < denote modulus ∧
      (do
        let value ← NavierMotionAdmissionSource.reference.NonZeroRegister.new modulus
        NavierMotionAdmissionSource.core.option.Option.expect value message) = ok modulus := by
  obtain ⟨modulus, _, modulus_call, _, nonzero_call, _, _, modulus_positive, _⟩ :=
    placements_nonzero length positive
  refine ⟨modulus, ?_, modulus_positive, ?_⟩
  · rw [place_shared]
    exact modulus_call
  · change (do
      let value ← NavierArithmeticSource.reference.NonZeroRegister.new modulus
      NavierMotionAdmissionSource.core.option.Option.expect value message) = ok modulus
    rw [nonzero_call, bind_tc_ok, actual_expect_some]

theorem actual_new_error_iff (lengthBits velocityBits : Std.U64) (error : HistoryError) :
    actual_new lengthBits velocityBits = ok (.Err error) ↔
      refusal lengthBits velocityBits = some error := by
  obtain ⟨returned, called, specification⟩ := actual_new_total lengthBits velocityBits
  rw [called]
  cases returned with
  | Err actual =>
    change (ok (.Err actual) : Result (core.result.Result CircleMotion HistoryError)) =
      ok (.Err error) ↔ refusal lengthBits velocityBits = some error
    change refusal lengthBits velocityBits = some actual at specification
    rw [specification]
    simp only [Result.ok.injEq, core.result.Result.Err.injEq, Option.some.injEq]
  | Ok motion =>
    change WordsAdmitted lengthBits velocityBits ∧ Encoding lengthBits velocityBits motion at specification
    rw [(refusal_none_iff lengthBits velocityBits).mpr specification.1]
    simp

theorem actual_new_success_iff (lengthBits velocityBits : Std.U64) :
    (∃ motion, actual_new lengthBits velocityBits = ok (.Ok motion)) ↔
      WordsAdmitted lengthBits velocityBits := by
  obtain ⟨returned, called, specification⟩ := actual_new_total lengthBits velocityBits
  rw [called]
  cases returned with
  | Ok motion =>
    change WordsAdmitted lengthBits velocityBits ∧ Encoding lengthBits velocityBits motion at specification
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, exists_eq', true_iff]
    exact specification.1
  | Err error =>
    change refusal lengthBits velocityBits = some error at specification
    have refused : ¬WordsAdmitted lengthBits velocityBits := by
      intro admitted
      rw [(refusal_none_iff lengthBits velocityBits).mpr admitted] at specification
      cases specification
    simp [refused]

theorem actual_new_encoding (lengthBits velocityBits : Std.U64) (motion : CircleMotion)
    (actual : actual_new lengthBits velocityBits = ok (.Ok motion)) :
    WordsAdmitted lengthBits velocityBits ∧ Encoding lengthBits velocityBits motion := by
  have specification := actual_new_spec lengthBits velocityBits
  simpa only [actual, spec_ok, ResultSpec] using specification

theorem actual_new_exact_fields (lengthBits velocityBits : Std.U64) (motion : CircleMotion)
    (actual : actual_new lengthBits velocityBits = ok (.Ok motion)) :
    denote motion.length = Word.magnitude lengthBits ∧
      denote motion.modulus = Word.magnitude lengthBits * 2 ^ 1074 ∧
      denote motion.half_period = Word.magnitude lengthBits * 2 ^ 1073 ∧
      FiniteDecoded velocityBits motion.velocity ∧
      0 < denote motion.modulus ∧ 0 < denote motion.half_period ∧
      denote motion.modulus = 2 * denote motion.half_period := by
  have encoding := (actual_new_encoding lengthBits velocityBits motion actual).2
  have inputs := encoding_motion_inputs lengthBits velocityBits motion encoding
  exact ⟨encoding.length_value, encoding.length_value ▸ encoding.modulus_value,
    encoding.length_value ▸ encoding.half_period_value, encoding.velocity_decoded,
    inputs.modulus_positive, encoding_half_period_positive lengthBits velocityBits motion encoding,
    encoding_modulus_twice_half_period lengthBits velocityBits motion encoding⟩

theorem actual_new_admitted (lengthBits velocityBits : Std.U64)
    (admitted : WordsAdmitted lengthBits velocityBits) :
    ∃ motion, actual_new lengthBits velocityBits = ok (.Ok motion) ∧
      Encoding lengthBits velocityBits motion := by
  obtain ⟨motion, actual⟩ := (actual_new_success_iff lengthBits velocityBits).mpr admitted
  exact ⟨motion, actual, (actual_new_encoding lengthBits velocityBits motion actual).2⟩

theorem actual_new_motion_inputs (lengthBits velocityBits : Std.U64) :
    actual_new lengthBits velocityBits ⦃ returned =>
      match returned with
      | .Ok motion => PacketDelayTotality.MotionInputs motion
      | .Err _ => True ⦄ := by
  obtain ⟨returned, called, specification⟩ := actual_new_total lengthBits velocityBits
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok motion => exact encoding_motion_inputs lengthBits velocityBits motion specification.2

/-- A separately valid duration remains required after constructor admission. -/
theorem actual_new_defect_total (lengthBits velocityBits source candidate : Std.U64)
    (duration : reference.duration.Duration) (duration_valid : Duration.Valid duration) :
    actual_new lengthBits velocityBits ⦃ returned =>
      match returned with
      | .Ok motion =>
          CircleMotion.defect motion source candidate duration ⦃ result =>
            match result with
            | .Ok defect => denote defect < denote motion.modulus
            | .Err _ => True ⦄
      | .Err _ => True ⦄ := by
  obtain ⟨returned, called, specification⟩ := actual_new_total lengthBits velocityBits
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok motion =>
    exact PacketDelayTotality.defect_total motion source candidate duration
      (encoding_motion_inputs lengthBits velocityBits motion specification.2) duration_valid

theorem actual_new_after_delay_total (lengthBits velocityBits source candidate : Std.U64)
    (old : PositionRadius) (duration : reference.duration.Duration)
    (duration_valid : Duration.Valid duration) :
    actual_new lengthBits velocityBits ⦃ returned =>
      match returned with
      | .Ok motion =>
          PositionRadius.after_delay old motion source candidate duration ⦃ result =>
            match result with
            | .Ok updated => denote updated ≤ denote motion.half_period
            | .Err _ => True ⦄
      | .Err _ => True ⦄ := by
  obtain ⟨returned, called, specification⟩ := actual_new_total lengthBits velocityBits
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok motion =>
    exact PacketDelayTotality.after_delay_total old motion source candidate duration
      (encoding_motion_inputs lengthBits velocityBits motion specification.2) duration_valid

end Navier.Verification.MotionAdmission
