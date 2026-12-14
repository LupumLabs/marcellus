import Navier.Arithmetic.FixedProbeCohort
import Navier.Arithmetic.FixedProbeElapsed
import Navier.Arithmetic.FixedProbeRateError

/-! Contracts for the operator exposure executed by the fixed-probe checker.

The ghost quantities below decode original words and elapsed numerators exactly.
They do not implement a second accumulator.  Every arithmetic premise names an
actual translated call.  Connecting these cohorts to the owning episode, and
connecting the returned charge to its complete reading budget, remain separate
owner-correspondence obligations. -/

namespace Navier.SourceProofs.Arithmetic.FixedProbeExposure

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundEnclosure
open Navier.SourceProofs.Arithmetic.FixedProbeInterval
open Navier.SourceProofs.Arithmetic.FixedProbeCohort
open Navier.SourceProofs.Handoff.Rounding
open hybrid.reference_episode.fixed_probe.check

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local notation "q" => UpperBoundEnclosure.value

structure Account (exposure : OperatorExposure) (exact : ℚ) : Prop where
  finite : FiniteWord exposure.weighted_age.bits
  nonnegative : 0 ≤ exact
  enclosure : exact ≤ q exposure.weighted_age.bits

structure ChargeAccount (charge : reference.observation.upper.UpperBound)
    (exact : ℚ) : Prop where
  finite : FiniteWord charge.bits
  nonnegative : 0 ≤ exact
  enclosure : exact ≤ q charge.bits

def ExposureReply (exact : ℚ) :
    core.result.Result OperatorExposure hybrid.reference_episode.fixed_probe.Fault → Prop
  | .Ok exposure => Account exposure exact
  | .Err _ => True

def ChargeReply (exact : ℚ) :
    core.result.Result reference.observation.upper.UpperBound
      hybrid.reference_episode.fixed_probe.Fault → Prop
  | .Ok charge => ChargeAccount charge exact
  | .Err _ => True

private theorem checked_mul_spec (left right : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits) :
    mul left right ⦃ returned =>
      match returned with
      | .Ok total => FiniteWord total.bits ∧ q left.bits * q right.bits ≤ q total.bits
      | .Err _ => True ⦄ := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.multiply_spec left right finite_left finite_right)
  cases reply with
  | Ok total =>
    simp! only [mul, called, bind_tc_ok, core.result.Result.map_err, spec_ok]
    exact ⟨contract.1, by simpa only [productValue_multiply] using least_upper contract⟩
  | Err error =>
    simp! [mul, called, core.result.Result.map_err,
      mul.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault.call_once,
      arithmetic, spec_ok]

private theorem checked_add_spec (left right : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits) :
    add left right ⦃ returned =>
      match returned with
      | .Ok total => FiniteWord total.bits ∧ q left.bits + q right.bits ≤ q total.bits
      | .Err _ => True ⦄ := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.add_spec left right finite_left finite_right)
  cases reply with
  | Ok total =>
    simp! only [add, called, bind_tc_ok, core.result.Result.map_err, spec_ok]
    exact ⟨contract.1, by simpa only [productValue_add, productValue_word] using least_upper contract⟩
  | Err error =>
    simp! [add, called, core.result.Result.map_err,
      add.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault.call_once,
      arithmetic, spec_ok]

private theorem natural_two_spec : natural 2#u64 ⦃ reply =>
    ∃ two, reply = .Ok two ∧ FiniteWord two.bits ∧ q two.bits = 2 ⦄ := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundSmallNatural.from_u64_exact_spec 2#u64 (by decide))
  rcases contract with ⟨two, rfl, finite, represented⟩
  simp! only [natural, called, bind_tc_ok, core.result.Result.map_err, spec_ok]
  exact ⟨two, rfl, finite, represented⟩

/-- The actual uniform branch does not evaluate a multiplication. -/
theorem from_initial_uniform (stock age : reference.observation.upper.UpperBound) :
    OperatorExposure.from_initial stock age true =
      ok (.Ok ⟨reference.observation.upper.UpperBound.ZERO⟩) := rfl

/-- Total source execution permits ordinary arithmetic faults. -/
theorem from_initial_spec (stock age : reference.observation.upper.UpperBound)
    (uniform_flag : Bool) (finite_stock : FiniteWord stock.bits)
    (finite_age : FiniteWord age.bits) :
    OperatorExposure.from_initial stock age uniform_flag
      ⦃ ExposureReply (if uniform_flag then 0 else q stock.bits * q age.bits) ⦄ := by
  by_cases same : uniform_flag = true
  · rw [same]
    simp only [from_initial_uniform, ExposureReply, spec_ok, ↓reduceIte]
    exact ⟨by simpa only [reference.observation.upper.UpperBound.ZERO] using
      UpperBoundWrappers.zero_least.1, le_rfl,
      by simp only [reference.observation.upper.UpperBound.ZERO, value_zero]; exact le_rfl⟩
  · have different : uniform_flag = false := by
      cases uniform_flag <;> simp_all
    rw [different]
    obtain ⟨reply, called, contract⟩ := spec_imp_exists
      (checked_mul_spec stock age finite_stock finite_age)
    cases reply with
    | Ok product =>
      simp! only [OperatorExposure.from_initial, called,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ExposureReply, spec_ok]
      exact ⟨contract.1, mul_nonneg (value_nonnegative _) (value_nonnegative _), contract.2⟩
    | Err error =>
      simp! [OperatorExposure.from_initial, called,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, ExposureReply, spec_ok]

theorem from_initial_enclosure (stock age : reference.observation.upper.UpperBound)
    (uniform_flag : Bool) (returned : OperatorExposure)
    (finite_stock : FiniteWord stock.bits) (finite_age : FiniteWord age.bits)
    (actual : OperatorExposure.from_initial stock age uniform_flag = ok (.Ok returned)) :
    Account returned (if uniform_flag then 0 else q stock.bits * q age.bits) := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (from_initial_spec stock age uniform_flag finite_stock finite_age)
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, ExposureReply] using contract

theorem include_release_spec (self : OperatorExposure)
    (stock age : reference.observation.upper.UpperBound)
    (finite_self : FiniteWord self.weighted_age.bits)
    (finite_stock : FiniteWord stock.bits) (finite_age : FiniteWord age.bits) :
    OperatorExposure.include_release self stock age
      ⦃ ExposureReply (q self.weighted_age.bits + q stock.bits * q age.bits) ⦄ := by
  obtain ⟨reply, product_called, product_contract⟩ := spec_imp_exists
    (checked_mul_spec stock age finite_stock finite_age)
  cases reply with
  | Err error =>
    simp! [OperatorExposure.include_release, product_called,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, ExposureReply, spec_ok]
  | Ok product =>
    obtain ⟨reply, sum_called, sum_contract⟩ := spec_imp_exists
      (checked_add_spec self.weighted_age product finite_self product_contract.1)
    cases reply with
    | Err error =>
      simp! [OperatorExposure.include_release, product_called, sum_called,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, ExposureReply, spec_ok]
    | Ok total =>
      simp! only [OperatorExposure.include_release, product_called, sum_called,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ExposureReply, spec_ok]
      exact ⟨sum_contract.1,
        add_nonneg (value_nonnegative _) (mul_nonneg (value_nonnegative _) (value_nonnegative _)),
        (add_le_add le_rfl product_contract.2).trans sum_contract.2⟩

theorem include_release_enclosure (self returned : OperatorExposure)
    (stock age : reference.observation.upper.UpperBound)
    (finite_self : FiniteWord self.weighted_age.bits)
    (finite_stock : FiniteWord stock.bits) (finite_age : FiniteWord age.bits)
    (actual : OperatorExposure.include_release self stock age = ok (.Ok returned)) :
    Account returned (q self.weighted_age.bits + q stock.bits * q age.bits) := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (include_release_spec self stock age finite_self finite_stock finite_age)
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, ExposureReply] using contract

/-- Doubling precedes the final multiplication, even when exposure is zero. -/
theorem charge_spec (self : OperatorExposure) (rate_error : reference.observation.upper.UpperBound)
    (finite_self : FiniteWord self.weighted_age.bits)
    (finite_rate : FiniteWord rate_error.bits) :
    OperatorExposure.charge self rate_error
      ⦃ ChargeReply (2 * q rate_error.bits * q self.weighted_age.bits) ⦄ := by
  obtain ⟨reply, two_called, two_contract⟩ := spec_imp_exists natural_two_spec
  rcases two_contract with ⟨two, rfl, finite_two, value_two⟩
  obtain ⟨reply, doubled_called, doubled_contract⟩ := spec_imp_exists
    (checked_mul_spec two rate_error finite_two finite_rate)
  cases reply with
  | Err error =>
    simp! [OperatorExposure.charge, two_called, doubled_called,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, ChargeReply, spec_ok]
  | Ok doubled =>
    obtain ⟨reply, charged_called, charged_contract⟩ := spec_imp_exists
      (checked_mul_spec doubled self.weighted_age doubled_contract.1 finite_self)
    cases reply with
    | Err error =>
      simp! [OperatorExposure.charge, two_called, doubled_called, charged_called,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, ChargeReply, spec_ok]
    | Ok charged =>
      simp! only [OperatorExposure.charge, two_called, doubled_called, charged_called,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ChargeReply, spec_ok]
      have doubled_lower : 2 * q rate_error.bits ≤ q doubled.bits := by
        simpa only [value_two] using doubled_contract.2
      exact ⟨charged_contract.1,
        mul_nonneg (mul_nonneg (by norm_num) (value_nonnegative _)) (value_nonnegative _),
        (mul_le_mul_of_nonneg_right doubled_lower (value_nonnegative _)).trans charged_contract.2⟩

theorem charge_enclosure (self : OperatorExposure)
    (rate_error returned : reference.observation.upper.UpperBound)
    (finite_self : FiniteWord self.weighted_age.bits) (finite_rate : FiniteWord rate_error.bits)
    (actual : OperatorExposure.charge self rate_error = ok (.Ok returned)) :
    ChargeAccount returned (2 * q rate_error.bits * q self.weighted_age.bits) := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (charge_spec self rate_error finite_self finite_rate)
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, ChargeReply] using contract

theorem from_initial_account (stock age : reference.observation.upper.UpperBound)
    (uniform_flag : Bool) (returned : OperatorExposure) (mass_value age_value : ℚ)
    (finite_stock : FiniteWord stock.bits) (finite_age : FiniteWord age.bits)
    (mass_nonnegative : 0 ≤ mass_value) (age_nonnegative : 0 ≤ age_value)
    (mass_upper : mass_value ≤ q stock.bits) (age_upper : age_value ≤ q age.bits)
    (actual : OperatorExposure.from_initial stock age uniform_flag = ok (.Ok returned)) :
    Account returned (if uniform_flag then 0 else mass_value * age_value) := by
  have enclosed := from_initial_enclosure stock age uniform_flag returned finite_stock finite_age actual
  cases uniform_flag with
  | true => simpa only [↓reduceIte] using enclosed
  | false =>
    refine ⟨enclosed.finite, mul_nonneg mass_nonnegative age_nonnegative, ?_⟩
    exact (mul_le_mul mass_upper age_upper age_nonnegative (value_nonnegative _)).trans enclosed.enclosure

theorem include_release_account (self returned : OperatorExposure)
    (stock age : reference.observation.upper.UpperBound) (prior mass_value age_value : ℚ)
    (account : Account self prior) (finite_stock : FiniteWord stock.bits)
    (finite_age : FiniteWord age.bits) (mass_nonnegative : 0 ≤ mass_value)
    (age_nonnegative : 0 ≤ age_value) (mass_upper : mass_value ≤ q stock.bits)
    (age_upper : age_value ≤ q age.bits)
    (actual : OperatorExposure.include_release self stock age = ok (.Ok returned)) :
    Account returned (prior + mass_value * age_value) := by
  have enclosed := include_release_enclosure self returned stock age account.finite finite_stock finite_age actual
  refine ⟨enclosed.finite, add_nonneg account.nonnegative (mul_nonneg mass_nonnegative age_nonnegative), ?_⟩
  exact (add_le_add account.enclosure
    (mul_le_mul mass_upper age_upper age_nonnegative (value_nonnegative _))).trans enclosed.enclosure

theorem charge_account (self : OperatorExposure)
    (rate_error returned : reference.observation.upper.UpperBound) (exact delta : ℚ)
    (account : Account self exact) (finite_rate : FiniteWord rate_error.bits)
    (delta_nonnegative : 0 ≤ delta) (delta_upper : delta ≤ q rate_error.bits)
    (actual : OperatorExposure.charge self rate_error = ok (.Ok returned)) :
    ChargeAccount returned (2 * delta * exact) := by
  have enclosed := charge_enclosure self rate_error returned account.finite finite_rate actual
  refine ⟨enclosed.finite, mul_nonneg (mul_nonneg (by norm_num) delta_nonnegative) account.nonnegative, ?_⟩
  have product_upper := mul_le_mul delta_upper account.enclosure account.nonnegative (value_nonnegative _)
  calc
    2 * delta * exact = 2 * (delta * exact) := by ring
    _ ≤ 2 * (q rate_error.bits * q self.weighted_age.bits) :=
      mul_le_mul_of_nonneg_left product_upper (by norm_num)
    _ = 2 * q rate_error.bits * q self.weighted_age.bits := by ring
    _ ≤ q returned.bits := enclosed.enclosure

def elapsedValue (elapsed : reference.history.ElapsedTime) : ℚ :=
  (denote elapsed : ℚ) / 2 ^ 1074

def cohortExposure (words : Slice Std.U64) (elapsed : reference.history.ElapsedTime)
    (uniform_flag : Bool) : ℚ :=
  if uniform_flag then 0 else exactMass words * elapsedValue elapsed

def rateGap (length diffusion : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize) (stored : Array Std.U64 2#usize) : ℚ :=
  |q stored.val[0]! - FixedProbeRateError.nominalRight length diffusion velocity_bits cells| +
    |q stored.val[1]! - FixedProbeRateError.nominalLeft length diffusion velocity_bits cells|

theorem exactMass_nonnegative (words : Slice Std.U64) : 0 ≤ exactMass words := by
  unfold exactMass prefixMass
  apply Finset.sum_nonneg
  intro cell _
  exact value_nonnegative _

private theorem elapsedValue_nonnegative (elapsed : reference.history.ElapsedTime) :
    0 ≤ elapsedValue elapsed := by
  unfold elapsedValue
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

private theorem rateGap_nonnegative (length diffusion : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize) (stored : Array Std.U64 2#usize) :
    0 ≤ rateGap length diffusion velocity_bits cells stored := by unfold rateGap; positivity

private theorem uniformity_of_success (words : Slice Std.U64) (uniform_flag : Bool)
    (actual : uniform words = ok uniform_flag) : uniform_flag = true ↔ AllEqualToHead words := by
  constructor
  · intro same
    exact (uniform_true_iff words).mp (by simpa only [same] using actual)
  · intro same
    exact Result.ok.inj (actual.symm.trans ((uniform_true_iff words).mpr same))

theorem initial_cohort_account (words : Slice Std.U64) (elapsed : reference.history.ElapsedTime)
    (stock age : reference.observation.upper.UpperBound) (uniform_flag : Bool)
    (returned : OperatorExposure) (mass_called : mass words = ok (.Ok stock))
    (elapsed_called : elapsed_upper elapsed = ok (.Ok age))
    (uniform_called : uniform words = ok uniform_flag)
    (exposure_called : OperatorExposure.from_initial stock age uniform_flag = ok (.Ok returned)) :
    Account returned (cohortExposure words elapsed uniform_flag) ∧
      (uniform_flag = true ↔ AllEqualToHead words) := by
  have stock_account := mass_successful_account words stock mass_called
  obtain ⟨finite_age, age_upper⟩ := FixedProbeElapsed.elapsed_upper_enclosure elapsed age elapsed_called
  refine ⟨?_, uniformity_of_success words uniform_flag uniform_called⟩
  exact from_initial_account stock age uniform_flag returned (exactMass words) (elapsedValue elapsed)
    stock_account.finite finite_age (exactMass_nonnegative words) (elapsedValue_nonnegative elapsed)
    stock_account.enclosure age_upper exposure_called

structure CohortCharge (words : Slice Std.U64) (uniform_flag : Bool)
    (returned : reference.observation.upper.UpperBound) (exact : ℚ) : Prop where
  original_admitted : ∀ cell, cell < words.val.length → Word.Admitted words.val[cell]!
  uniformity : uniform_flag = true ↔ AllEqualToHead words
  charge : ChargeAccount returned exact

/-- Successful actual helper calls compose without asserting checker liveness. -/
theorem no_release_charge (words : Slice Std.U64) (elapsed : reference.history.ElapsedTime)
    (stock age length diffusion rate_error returned : reference.observation.upper.UpperBound)
    (uniform_flag : Bool) (exposure : OperatorExposure) (velocity_bits : Std.U64)
    (cells : Std.Usize) (stored : Array Std.U64 2#usize)
    (finite_length : FiniteWord length.bits) (finite_diffusion : FiniteWord diffusion.bits)
    (small : cells.val ≤ 64) (mass_called : mass words = ok (.Ok stock))
    (elapsed_called : elapsed_upper elapsed = ok (.Ok age))
    (uniform_called : uniform words = ok uniform_flag)
    (exposure_called : OperatorExposure.from_initial stock age uniform_flag = ok (.Ok exposure))
    (rate_called : hybrid.reference_episode.fixed_probe.check.rate_error
      length diffusion velocity_bits cells stored = ok (.Ok rate_error))
    (charge_called : OperatorExposure.charge exposure rate_error = ok (.Ok returned)) :
    CohortCharge words uniform_flag returned
      (2 * rateGap length diffusion velocity_bits cells stored * cohortExposure words elapsed uniform_flag) := by
  obtain ⟨account, uniformity⟩ := initial_cohort_account words elapsed stock age uniform_flag exposure
    mass_called elapsed_called uniform_called exposure_called
  obtain ⟨_, finite_rate, delta_upper⟩ := FixedProbeRateError.rate_error_enclosure
    length diffusion rate_error velocity_bits cells stored finite_length finite_diffusion small rate_called
  exact ⟨(mass_successful_account words stock mass_called).admitted, uniformity,
    charge_account exposure rate_error returned _ _ account finite_rate
      (rateGap_nonnegative length diffusion velocity_bits cells stored) delta_upper charge_called⟩

private theorem bound_original (word : Std.U64)
    (returned : reference.observation.upper.UpperBound)
    (actual : bound word .ReleaseStock = ok (.Ok returned)) :
    Word.Admitted word ∧ FiniteWord returned.bits ∧ q returned.bits = q word := by
  have native : reference.observation.upper.UpperBound.from_bits word = ok (.Ok returned) :=
    map_error_success _ _ _ actual
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (UpperBoundWrappers.from_bits_spec word)
  have same := Result.ok.inj (called.symm.trans native)
  rw [same] at contract
  rcases contract with ⟨admitted, _, finite, represented⟩
  refine ⟨admitted, finite, ?_⟩
  unfold UpperBoundEnclosure.value
  rw [represented]

/-- The released cohort uses its original stock word and the exact successful
`age_since` difference; the initial elapsed numerator is the same `now`. -/
theorem released_charge (words : Slice Std.U64) (now cut : reference.history.ElapsedTime)
    (release_age : reference.Register 34#usize) (release_word velocity_bits : Std.U64)
    (stock age release_stock release_bound length diffusion rate_error returned :
      reference.observation.upper.UpperBound)
    (uniform_flag : Bool) (initial exposure : OperatorExposure)
    (cells : Std.Usize) (stored : Array Std.U64 2#usize)
    (finite_length : FiniteWord length.bits) (finite_diffusion : FiniteWord diffusion.bits)
    (small : cells.val ≤ 64) (mass_called : mass words = ok (.Ok stock))
    (elapsed_called : elapsed_upper now = ok (.Ok age))
    (uniform_called : uniform words = ok uniform_flag)
    (initial_called : OperatorExposure.from_initial stock age uniform_flag = ok (.Ok initial))
    (age_called : reference.history.delay.ElapsedTime.age_since now cut = ok (some release_age))
    (release_elapsed_called : elapsed_upper release_age = ok (.Ok release_bound))
    (stock_called : bound release_word .ReleaseStock = ok (.Ok release_stock))
    (release_called : OperatorExposure.include_release initial release_stock release_bound = ok (.Ok exposure))
    (rate_called : hybrid.reference_episode.fixed_probe.check.rate_error
      length diffusion velocity_bits cells stored = ok (.Ok rate_error))
    (charge_called : OperatorExposure.charge exposure rate_error = ok (.Ok returned)) :
    Word.Admitted release_word ∧ denote cut ≤ denote now ∧
      CohortCharge words uniform_flag returned
        (2 * rateGap length diffusion velocity_bits cells stored *
          (cohortExposure words now uniform_flag + q release_word * (elapsedValue now - elapsedValue cut))) := by
  obtain ⟨initial_account, uniformity⟩ := initial_cohort_account words now stock age uniform_flag initial
    mass_called elapsed_called uniform_called initial_called
  obtain ⟨admitted, finite_stock, stock_value⟩ := bound_original release_word release_stock stock_called
  obtain ⟨ordered, finite_age, age_upper⟩ := FixedProbeElapsed.actual_age_enclosure
    now cut release_age release_bound age_called release_elapsed_called
  have age_nonnegative : 0 ≤ elapsedValue now - elapsedValue cut := by
    apply sub_nonneg.mpr
    unfold elapsedValue
    exact div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by positivity)
  have account := include_release_account initial exposure release_stock release_bound
    (cohortExposure words now uniform_flag) (q release_word) (elapsedValue now - elapsedValue cut)
    initial_account finite_stock finite_age (value_nonnegative _) age_nonnegative
    (by rw [stock_value]) age_upper release_called
  obtain ⟨_, finite_rate, delta_upper⟩ := FixedProbeRateError.rate_error_enclosure
    length diffusion rate_error velocity_bits cells stored finite_length finite_diffusion small rate_called
  refine ⟨admitted, ordered, (mass_successful_account words stock mass_called).admitted, uniformity, ?_⟩
  exact charge_account exposure rate_error returned _ _ account finite_rate
    (rateGap_nonnegative length diffusion velocity_bits cells stored) delta_upper charge_called

end Navier.SourceProofs.Arithmetic.FixedProbeExposure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_uniform

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.include_release_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.include_release_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.charge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.charge_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.initial_cohort_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.initial_cohort_account

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.no_release_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.no_release_charge

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.released_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.released_charge

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.include_release_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.include_release_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.charge_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.charge_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.from_initial_account

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.include_release_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.include_release_account

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.charge_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.charge_account

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeExposure.exactMass_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeExposure.exactMass_nonnegative
