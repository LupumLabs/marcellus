import Navier.Arithmetic.FixedProbeExposure

/-! Exact and fault-order regressions for the actual operator exposure methods. -/

namespace Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Arithmetic.FixedProbeExposure
open Navier.SourceProofs.Handoff.Rounding
open hybrid.reference_episode.fixed_probe.check

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem word_least (word : Std.U64) (finite : FiniteWord word) :
    LeastUpper (productUnits word) word := by
  refine ⟨finite, le_rfl, ?_⟩
  intro other other_finite before
  exact Nat.mul_lt_mul_of_pos_right
    (magnitude_strict_mono other word other_finite finite before) (Nat.two_pow_pos 1074)

private theorem checked_mul_from_least (left right : reference.observation.upper.UpperBound)
    (word : Std.U64) (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (least : LeastUpper (Word.magnitude left.bits * Word.magnitude right.bits) word) :
    mul left right = ok (.Ok ⟨word⟩) := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (multiply_spec left right finite_left finite_right)
  have native : reference.observation.upper.UpperBound.multiply left right = ok (.Ok ⟨word⟩) := by
    cases reply with
    | Err error =>
      have bounded := least.2.1.trans (product_units_bounded word least.1)
      have outside := contract.2
      omega
    | Ok total =>
      have same_word := least_unique contract least
      have same : total = ⟨word⟩ := by
        cases total
        exact congrArg reference.observation.upper.UpperBound.mk same_word
      simpa only [same] using called
  simp! only [mul, native, bind_tc_ok, core.result.Result.map_err, ↓reduceIte]

private theorem checked_mul_exact (left right : reference.observation.upper.UpperBound)
    (word : Std.U64) (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (finite_word : FiniteWord word)
    (exact_units : Word.magnitude left.bits * Word.magnitude right.bits = productUnits word) :
    mul left right = ok (.Ok ⟨word⟩) := by
  apply checked_mul_from_least left right word finite_left finite_right
  rw [exact_units]
  exact word_least word finite_word

private theorem checked_add_exact (left right : reference.observation.upper.UpperBound)
    (word : Std.U64) (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (finite_word : FiniteWord word)
    (exact_units : productUnits left.bits + productUnits right.bits = productUnits word) :
    add left right = ok (.Ok ⟨word⟩) := by
  have least : LeastUpper (productUnits left.bits + productUnits right.bits) word := by
    rw [exact_units]
    exact word_least word finite_word
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (add_spec left right finite_left finite_right)
  have native : reference.observation.upper.UpperBound.add left right = ok (.Ok ⟨word⟩) := by
    cases reply with
    | Err error =>
      have bounded := least.2.1.trans (product_units_bounded word least.1)
      have outside := contract.2
      omega
    | Ok total =>
      have same_word := least_unique contract least
      have same : total = ⟨word⟩ := by
        cases total
        exact congrArg reference.observation.upper.UpperBound.mk same_word
      simpa only [same] using called
  simp! only [add, native, bind_tc_ok, core.result.Result.map_err, ↓reduceIte]

private theorem checked_natural_two : natural 2#u64 = ok (.Ok ⟨0x4000000000000000#u64⟩) := by
  have exact_units : 2#u64.val * 2 ^ 2148 = productUnits 0x4000000000000000#u64 := by
    norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  have native := from_u64_from_least 2#u64 0x4000000000000000#u64
    (by rw [exact_units]; exact word_least _ (by unfold FiniteWord; decide))
  simp! only [natural, native, bind_tc_ok, core.result.Result.map_err, ↓reduceIte]

private theorem checked_mul_zero_right (stock : reference.observation.upper.UpperBound)
    (finite : FiniteWord stock.bits) :
    mul stock reference.observation.upper.UpperBound.ZERO = ok (.Ok ⟨0#u64⟩) := by
  unfold reference.observation.upper.UpperBound.ZERO
  apply checked_mul_exact stock ⟨0#u64⟩ 0#u64 finite zero_least.1 zero_least.1
  have magnitude_zero : Word.magnitude 0#u64 = 0 := by
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  have units_zero : productUnits 0#u64 = 0 := by
    norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  simp only [magnitude_zero, units_zero, Nat.mul_zero]

private theorem checked_mul_zero_left (age : reference.observation.upper.UpperBound)
    (finite : FiniteWord age.bits) :
    mul reference.observation.upper.UpperBound.ZERO age = ok (.Ok ⟨0#u64⟩) := by
  unfold reference.observation.upper.UpperBound.ZERO
  apply checked_mul_exact ⟨0#u64⟩ age 0#u64 zero_least.1 finite zero_least.1
  have magnitude_zero : Word.magnitude 0#u64 = 0 := by
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  have units_zero : productUnits 0#u64 = 0 := by
    norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  simp only [magnitude_zero, units_zero, Nat.zero_mul]

private theorem checked_add_zero_right (prior : reference.observation.upper.UpperBound)
    (finite : FiniteWord prior.bits) :
    add prior reference.observation.upper.UpperBound.ZERO = ok (.Ok prior) := by
  unfold reference.observation.upper.UpperBound.ZERO
  apply checked_add_exact prior ⟨0#u64⟩ prior.bits finite zero_least.1 finite
  have units_zero : productUnits 0#u64 = 0 := by
    norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction]
  simp only [units_zero, Nat.add_zero]

theorem uniform_initial_zero (stock age : reference.observation.upper.UpperBound) :
    OperatorExposure.from_initial stock age true =
      ok (.Ok ⟨reference.observation.upper.UpperBound.ZERO⟩) :=
  from_initial_uniform stock age

theorem initial_zero_age (stock : reference.observation.upper.UpperBound)
    (finite : FiniteWord stock.bits) :
    OperatorExposure.from_initial stock reference.observation.upper.UpperBound.ZERO false =
      ok (.Ok ⟨reference.observation.upper.UpperBound.ZERO⟩) := by
  unfold OperatorExposure.from_initial
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [checked_mul_zero_right stock finite]
  simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    reference.observation.upper.UpperBound.ZERO]

theorem initial_zero_stock (age : reference.observation.upper.UpperBound)
    (finite : FiniteWord age.bits) :
    OperatorExposure.from_initial reference.observation.upper.UpperBound.ZERO age false =
      ok (.Ok ⟨reference.observation.upper.UpperBound.ZERO⟩) := by
  unfold OperatorExposure.from_initial
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [checked_mul_zero_left age finite]
  simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    reference.observation.upper.UpperBound.ZERO]

theorem release_zero_age (self : OperatorExposure) (stock : reference.observation.upper.UpperBound)
    (finite_self : FiniteWord self.weighted_age.bits) (finite_stock : FiniteWord stock.bits) :
    OperatorExposure.include_release self stock reference.observation.upper.UpperBound.ZERO = ok (.Ok self) := by
  have added : add self.weighted_age ⟨0#u64⟩ = ok (.Ok self.weighted_age) := by
    simpa only [reference.observation.upper.UpperBound.ZERO] using
      checked_add_zero_right self.weighted_age finite_self
  unfold OperatorExposure.include_release
  rw [checked_mul_zero_right stock finite_stock]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rw [added]
  simp only [bind_tc_ok]

theorem release_zero_stock (self : OperatorExposure) (age : reference.observation.upper.UpperBound)
    (finite_self : FiniteWord self.weighted_age.bits) (finite_age : FiniteWord age.bits) :
    OperatorExposure.include_release self reference.observation.upper.UpperBound.ZERO age = ok (.Ok self) := by
  have added : add self.weighted_age ⟨0#u64⟩ = ok (.Ok self.weighted_age) := by
    simpa only [reference.observation.upper.UpperBound.ZERO] using
      checked_add_zero_right self.weighted_age finite_self
  unfold OperatorExposure.include_release
  rw [checked_mul_zero_left age finite_age]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rw [added]
  simp only [bind_tc_ok]

/-- Source accumulation computes (3*4)+(1*2)=14, then charges 2*(1/2)*14=14. -/
theorem two_cohort_exact :
    OperatorExposure.from_initial ⟨0x4008000000000000#u64⟩ ⟨0x4010000000000000#u64⟩ false =
        ok (.Ok ⟨⟨0x4028000000000000#u64⟩⟩) ∧
      OperatorExposure.include_release ⟨⟨0x4028000000000000#u64⟩⟩
        ⟨0x3ff0000000000000#u64⟩ ⟨0x4000000000000000#u64⟩ =
        ok (.Ok ⟨⟨0x402c000000000000#u64⟩⟩) ∧
      OperatorExposure.charge ⟨⟨0x402c000000000000#u64⟩⟩ ⟨0x3fe0000000000000#u64⟩ =
        ok (.Ok ⟨0x402c000000000000#u64⟩) ∧
      UpperBoundEnclosure.value 0x402c000000000000#u64 = 14 := by
  have one_finite : FiniteWord 0x3ff0000000000000#u64 := by unfold FiniteWord; decide
  have two_finite : FiniteWord 0x4000000000000000#u64 := by unfold FiniteWord; decide
  have three_finite : FiniteWord 0x4008000000000000#u64 := by unfold FiniteWord; decide
  have four_finite : FiniteWord 0x4010000000000000#u64 := by unfold FiniteWord; decide
  have half_finite : FiniteWord 0x3fe0000000000000#u64 := by unfold FiniteWord; decide
  have twelve_finite : FiniteWord 0x4028000000000000#u64 := by unfold FiniteWord; decide
  have fourteen_finite : FiniteWord 0x402c000000000000#u64 := by unfold FiniteWord; decide
  have release_product := checked_mul_exact ⟨0x3ff0000000000000#u64⟩ ⟨0x4000000000000000#u64⟩
    0x4000000000000000#u64 one_finite two_finite two_finite
    (by norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction])
  have initial_product := checked_mul_exact ⟨0x4008000000000000#u64⟩ ⟨0x4010000000000000#u64⟩
    0x4028000000000000#u64 three_finite four_finite twelve_finite
    (by norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction])
  have release_sum := checked_add_exact ⟨0x4028000000000000#u64⟩ ⟨0x4000000000000000#u64⟩
    0x402c000000000000#u64 twelve_finite two_finite fourteen_finite
    (by norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction])
  have doubled_rate := checked_mul_exact ⟨0x4000000000000000#u64⟩ ⟨0x3fe0000000000000#u64⟩
    0x3ff0000000000000#u64 two_finite half_finite one_finite
    (by norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction])
  have charged := checked_mul_exact ⟨0x3ff0000000000000#u64⟩ ⟨0x402c000000000000#u64⟩
    0x402c000000000000#u64 one_finite fourteen_finite fourteen_finite
    (by norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp! only [OperatorExposure.from_initial, initial_product,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  · simp! only [OperatorExposure.include_release, release_product, release_sum,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · simp! only [OperatorExposure.charge, checked_natural_two, doubled_rate, charged,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · norm_num [UpperBoundEnclosure.value, Word.magnitude, Word.exponent, Word.fraction]

private theorem doubled_maximum_overflow :
    mul ⟨0x4000000000000000#u64⟩ ⟨reference.observation.upper.MAX_FINITE_BITS⟩ =
      ok (.Err (.Arithmetic .Product)) := by
  have native : reference.observation.upper.UpperBound.multiply
      ⟨0x4000000000000000#u64⟩ ⟨reference.observation.upper.MAX_FINITE_BITS⟩ = ok (.Err .Overflow) := by
    apply (multiply_overflow_iff _ _ (by unfold FiniteWord; decide)
      (by unfold FiniteWord reference.observation.upper.MAX_FINITE_BITS; decide)).mpr
    norm_num [reference.observation.upper.MAX_FINITE_BITS, productUnits,
      Word.magnitude, Word.exponent, Word.fraction]
  simp! [mul, native, core.result.Result.map_err,
    mul.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault.call_once, arithmetic]

/-- Zero exposure does not bypass the source's overflowing inner doubling. -/
theorem zero_exposure_doubling_overflow :
    OperatorExposure.charge ⟨reference.observation.upper.UpperBound.ZERO⟩
      ⟨reference.observation.upper.MAX_FINITE_BITS⟩ = ok (.Err (.Arithmetic .Product)) := by
  simp! [OperatorExposure.charge, checked_natural_two, doubled_maximum_overflow,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- The release product fault occurs before inspecting or adding the prior exposure. -/
theorem release_product_fault (self : OperatorExposure) :
    OperatorExposure.include_release self ⟨0x4000000000000000#u64⟩
      ⟨reference.observation.upper.MAX_FINITE_BITS⟩ = ok (.Err (.Arithmetic .Product)) := by
  simp! [OperatorExposure.include_release, doubled_maximum_overflow,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem zero_exposure_half_rate :
    OperatorExposure.charge ⟨reference.observation.upper.UpperBound.ZERO⟩ ⟨0x3fe0000000000000#u64⟩ =
      ok (.Ok reference.observation.upper.UpperBound.ZERO) := by
  have doubled_rate := checked_mul_exact ⟨0x4000000000000000#u64⟩ ⟨0x3fe0000000000000#u64⟩
    0x3ff0000000000000#u64 (by unfold FiniteWord; decide) (by unfold FiniteWord; decide)
    (by unfold FiniteWord; decide)
    (by norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction])
  simp! only [OperatorExposure.charge, checked_natural_two, doubled_rate,
    checked_mul_zero_right ⟨0x3ff0000000000000#u64⟩ (by unfold FiniteWord; decide),
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  simp only [reference.observation.upper.UpperBound.ZERO]

end Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.uniform_initial_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.uniform_initial_zero

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.initial_zero_age' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.initial_zero_age

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.initial_zero_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.initial_zero_stock

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.release_zero_age' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.release_zero_age

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.release_zero_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.release_zero_stock

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.two_cohort_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.two_cohort_exact

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.zero_exposure_doubling_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.zero_exposure_doubling_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.release_product_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.release_product_fault

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.zero_exposure_half_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposureRegressions.zero_exposure_half_rate
