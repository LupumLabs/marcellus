import Navier.EpisodeProducerSource.Funs
import Navier.Arithmetic.HistoryDelay
import Navier.Arithmetic.Signed
import Navier.Arithmetic.Division

/-! Normal packet-history returns of the emitted bodies. Stored motion inputs
remain admitted explicitly; no native floating or constructor adequacy is inferred. -/
namespace Navier.Verification.PacketDelayTotality

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open reference.history
open Navier.SourceProofs
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 16384

/-- The erased nonzero wrapper and decoded velocity need these stored invariants. -/
structure MotionInputs (motion : CircleMotion) : Prop where
  modulus_positive : 0 < denote motion.modulus
  velocity_valid : MagnitudeValid motion.velocity.magnitude

private theorem decoder_shared (word : Std.U64) :
    binary64.Nonnegative.from_bits word = NavierSource.binary64.Nonnegative.from_bits word := rfl

private theorem decoded_shared (width : Std.Usize) (value : binary64.Nonnegative)
    (quantity : HistoryQuantity) :
    reference.history.decoded width value quantity =
      NavierArithmeticSource.reference.history.decoded width value quantity := rfl

theorem nonnegative_total (word : Std.U64) (quantity : HistoryQuantity) :
    reference.history.nonnegative word quantity ⦃ returned =>
      match returned with
      | .Ok value => MagnitudeValid value
      | .Err _ => True ⦄ := by
  obtain ⟨decoded, called, valid⟩ := spec_imp_exists (Word.from_bits_spec word)
  unfold reference.history.nonnegative
  rw [decoder_shared, called, bind_tc_ok]
  cases decoded with
  | Ok value => exact valid.2.2
  | Err error => cases error <;> trivial

theorem position_total (motion : CircleMotion) (word : Std.U64) (quantity : HistoryQuantity) :
    CircleMotion.position motion word quantity ⦃ returned =>
      match returned with
      | .Ok value => MagnitudeValid value.magnitude
      | .Err _ => True ⦄ := by
  obtain ⟨decoded, called, valid⟩ := spec_imp_exists (nonnegative_total word quantity)
  unfold CircleMotion.position
  rw [called, bind_tc_ok]
  cases decoded with
  | Err error => simp! only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, spec_ok]
  | Ok value =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have fits : scaledMagnitude value < radix ^ 33 := by
      exact (magnitude_bound value valid).trans (by
        change 2 ^ 2098 < (2 ^ 64) ^ 33
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by decide))
    obtain ⟨decoded, decoded_call, _⟩ := ReleaseTiming.decoded_success 33#usize value quantity
      (by decide) fits
    rw [← decoded_shared] at decoded_call
    obtain ⟨order, compared, _⟩ := spec_imp_exists (compare_spec decoded motion.length)
    have compared' : reference.Register.compare decoded motion.length = ok order := compared
    simp! only [decoded_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, compared']
    cases order <;> simp! only [Bool.false_eq_true, ↓reduceIte, binary64.Finite.from_nonnegative,
      bind_tc_ok, spec_ok]
    exact valid

/-- Product capacity is a typed result, so normality needs no sum-capacity promise. -/
theorem signed_product_total (sum : reference.signed.SignedSum) (rate : binary64.Nonnegative)
    (value : binary64.Finite) (subtract : Bool)
    (rate_valid : MagnitudeValid rate) (value_valid : MagnitudeValid value.magnitude) :
    ∃ returned, reference.signed.SignedSum.product sum rate value subtract = ok returned := by
  obtain ⟨magnitude, multiplied, _⟩ := spec_imp_exists (product_spec rate value.magnitude rate_valid value_valid)
  obtain ⟨⟨positiveCarry, positive⟩, positive_call, _⟩ := spec_imp_exists
    (overflowing_add_spec sum.positive magnitude)
  obtain ⟨⟨negativeCarry, negative⟩, negative_call, _⟩ := spec_imp_exists
    (overflowing_add_spec sum.negative magnitude)
  have multiplied' : reference.product.product rate value.magnitude = ok magnitude := multiplied
  have positive_call' : reference.Register.overflowing_add sum.positive magnitude =
      ok (positiveCarry, positive) := positive_call
  have negative_call' : reference.Register.overflowing_add sum.negative magnitude =
      ok (negativeCarry, negative) := negative_call
  simp! only [reference.signed.SignedSum.product, binary64.Finite.impl.magnitude, multiplied',
    binary64.Finite.is_negative, reference.signed.add, bind_tc_ok]
  split <;> simp! only [positive_call', negative_call', bind_tc_ok]
  all_goals cases positiveCarry <;> cases negativeCarry <;> exact ⟨_, rfl⟩

theorem defect_total (motion : CircleMotion) (source candidate : Std.U64)
    (duration : reference.duration.Duration) (motion_valid : MotionInputs motion)
    (duration_valid : Duration.Valid duration) :
    CircleMotion.defect motion source candidate duration ⦃ returned =>
      match returned with
      | .Ok defect => denote defect < denote motion.modulus
      | .Err _ => True ⦄ := by
  obtain ⟨sourceValue, source_call, source_valid⟩ := spec_imp_exists
    (position_total motion source .SourcePosition)
  unfold CircleMotion.defect
  rw [source_call, bind_tc_ok]
  cases sourceValue with
  | Err error => simp! only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, spec_ok]
  | Ok sourceValue =>
    obtain ⟨candidateValue, candidate_call, candidate_valid⟩ := spec_imp_exists
      (position_total motion candidate .CandidatePosition)
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, candidate_call]
    cases candidateValue with
    | Err error => simp! only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, spec_ok]
    | Ok candidateValue =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have one_called : binary64.Nonnegative.ONE = ok one := by
        simp! only [binary64.Nonnegative.ONE, one]; rfl
      rw [one_called, bind_tc_ok]
      obtain ⟨⟨first, sum⟩, first_call⟩ := signed_product_total
        ⟨reference.Register.ZERO 66#usize, reference.Register.ZERO 66#usize⟩ one candidateValue false
        one_valid candidate_valid
      simp! only [first_call, bind_tc_ok]
      cases first with
      | Err error => trivial
      | Ok ignored =>
        obtain ⟨⟨second, sum1⟩, second_call⟩ := signed_product_total sum one sourceValue true one_valid source_valid
        simp! only [second_call, bind_tc_ok]
        cases second with
        | Err error => trivial
        | Ok ignored =>
          simp! only [reference.duration.Duration.magnitude, bind_tc_ok]
          obtain ⟨⟨third, sum2⟩, third_call⟩ := signed_product_total sum1 duration.decoded motion.velocity true
            duration_valid.2.2 motion_valid.velocity_valid
          simp! only [third_call, bind_tc_ok]
          cases third with
          | Err error => trivial
          | Ok ignored =>
            obtain ⟨magnitude, magnitude_call, _⟩ := spec_imp_exists (Signed.signed_magnitude_spec sum2)
            have magnitude_call' : reference.signed.SignedSum.magnitude sum2 = ok magnitude := magnitude_call
            obtain ⟨division, divided, _, reduced⟩ := spec_imp_exists
              (div_rem_spec magnitude motion.modulus motion_valid.modulus_positive)
            have divided' : reference.Register.div_rem magnitude motion.modulus = ok division := divided
            obtain ⟨complement, subtracted, exact_subtraction⟩ := spec_imp_exists
              (subtract_exact motion.modulus division.remainder (Nat.le_of_lt reduced))
            have subtracted' : reference.Register.subtract motion.modulus division.remainder = ok complement := subtracted
            obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec division.remainder complement)
            have compared' : reference.Register.compare division.remainder complement = ok order := compared
            have cloned : reference.Register.Insts.CoreCloneClone.clone motion.modulus = ok motion.modulus := clone_spec _
            simp! only [magnitude_call', divided', reference.Division.into_parts, reference.NonZeroRegister.register,
              cloned, subtracted', compared', bind_tc_ok]
            cases order <;> simp! only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            · exact reduced
            · exact reduced
            · change denote complement < denote motion.modulus
              change Ordered (denote division.remainder) (denote complement) .gt at ordered
              simp! only [Ordered] at ordered
              omega

theorem after_delay_total (old : PositionRadius) (motion : CircleMotion) (source candidate : Std.U64)
    (duration : reference.duration.Duration) (motion_valid : MotionInputs motion)
    (duration_valid : Duration.Valid duration) :
    PositionRadius.after_delay old motion source candidate duration ⦃ returned =>
      match returned with
      | .Ok updated => denote updated ≤ denote motion.half_period
      | .Err _ => True ⦄ := by
  obtain ⟨defect, called, _⟩ := spec_imp_exists (defect_total motion source candidate duration motion_valid duration_valid)
  unfold PositionRadius.after_delay
  rw [called, bind_tc_ok]
  cases defect with
  | Err error => simp! only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, spec_ok]
  | Ok defect =>
    obtain ⟨sum, summed, _⟩ := spec_imp_exists (checked_sum_spec old defect .Position)
    have summed' : reference.history.checked_sum old defect .Position = ok sum := summed
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, summed', bind_tc_ok]
    cases sum with
    | Err error => simp! only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, spec_ok]
    | Ok sum =>
      obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec sum motion.half_period)
      have compared' : reference.Register.compare sum motion.half_period = ok order := compared
      have cloned : reference.Register.Insts.CoreCloneClone.clone motion.half_period = ok motion.half_period := clone_spec _
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, compared', bind_tc_ok]
      cases order <;> simp! only [Bool.false_eq_true, ↓reduceIte, cloned, bind_tc_ok, spec_ok]
      all_goals change Ordered (denote sum) (denote motion.half_period) _ at ordered
      all_goals simp! only [Ordered] at ordered
      all_goals omega

end Navier.Verification.PacketDelayTotality
