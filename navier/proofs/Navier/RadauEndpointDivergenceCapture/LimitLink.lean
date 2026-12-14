import Navier.RadauEndpointDivergenceCapture.Exact
import Navier.RadauEndpointDivergenceCapture.LimitFuns

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Word
open NavierRadauEndpointLimitCapture
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.endpoint_divergence

set_option autoImplicit false

namespace Navier.RadauEndpointDivergenceCapture

private theorem decoder_corresponds (word : U64) :
    NavierRadauEndpointLimitCapture.binary64.Nonnegative.from_bits word =
      NavierSource.binary64.Nonnegative.from_bits word := rfl

private theorem admitted_returns (word : U64) (valid : Admitted word) :
    ∃ decoded, NavierRadauEndpointLimitCapture.binary64.Nonnegative.from_bits word = ok (.Ok decoded) ∧
      MagnitudeValid decoded ∧ scaledMagnitude decoded = magnitude word := by
  obtain ⟨reply, called, decoded, success, _, _, _, _⟩ :=
    spec_imp_exists (from_bits_admitted word valid)
  rw [success] at called
  have decoded_value := from_bits_value word decoded called
  refine ⟨decoded, ?_, ⟨decoded_value.2.2.1, decoded_value.2.2.2⟩, decoded_value.2.1⟩
  rwa [decoder_corresponds]

theorem original_timestep_word (row : RadauEndpointDerivativeDivergence3) :
    RadauEndpointDerivativeDivergence3.timestep_word row =
      ok row.prepared.receipt.timestep.bits := rfl

theorem within_absolute_limit_returns
    (row : RadauEndpointDerivativeDivergence3) (limit : NavierSource.F64)
    (step_admitted : Admitted row.prepared.receipt.timestep.bits)
    (limit_admitted : Admitted limit.bits) :
    RadauEndpointDerivativeDivergence3.within_absolute_limit row limit =
      ok (.Ok (decide (denote row.numerator ≤
        2 ^ 1075 * magnitude row.prepared.receipt.timestep.bits * magnitude limit.bits))) := by
  obtain ⟨cap, cap_returns, cap_valid, cap_value⟩ := admitted_returns limit.bits limit_admitted
  obtain ⟨step, step_returns, step_valid, step_value⟩ :=
    admitted_returns row.prepared.receipt.timestep.bits step_admitted
  have capped := doubled_product_returns row.numerator step cap step_valid cap_valid
  rw [step_value, cap_value] at capped
  simp! only [RadauEndpointDerivativeDivergence3.within_absolute_limit,
    NavierRadauEndpointLimitCapture.core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
    cap_returns, original_timestep_word, step_returns, bind_tc_ok,
    NavierRadauEndpointLimitCapture.core.result.Result.map_err,
    NavierArithmeticSource.core.result.Result.map_err, if_true,
    core.result.Result.Insts.CoreOpsTry.branch,
    NavierRadauEndpointLimitCapture.reference.triple.magnitude_le_doubled_product, capped]

private theorem invalid_returns (word : U64) (invalid : ¬Admitted word) :
    ∃ error, NavierRadauEndpointLimitCapture.binary64.Nonnegative.from_bits word =
      ok (.Err error) := by
  obtain ⟨reply, called, exact_value⟩ := spec_imp_exists (from_bits_spec word)
  cases reply with
  | Ok w => exact False.elim (invalid exact_value.1)
  | Err e => exact ⟨e, (decoder_corresponds word).trans called⟩

theorem invalid_limit_refuses (row : RadauEndpointDerivativeDivergence3)
    (limit : NavierSource.F64) (invalid : ¬Admitted limit.bits) :
    RadauEndpointDerivativeDivergence3.within_absolute_limit row limit =
      ok (.Err cartesian.stokes3.Stokes3Error.Limits) := by
  obtain ⟨_, refused⟩ := invalid_returns limit.bits invalid
  simp! only [RadauEndpointDerivativeDivergence3.within_absolute_limit,
    NavierRadauEndpointLimitCapture.core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
    refused, bind_tc_ok, NavierRadauEndpointLimitCapture.core.result.Result.map_err,
    NavierArithmeticSource.core.result.Result.map_err,
    RadauEndpointDerivativeDivergence3.within_absolute_limit.closure.Insts.CoreOpsFunctionFnOnceTupleInvalidWordStokes3Error,
    RadauEndpointDerivativeDivergence3.within_absolute_limit.closure.Insts.CoreOpsFunctionFnOnceTupleInvalidWordStokes3Error.call_once,
    Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem invalid_timestep_refuses (row : RadauEndpointDerivativeDivergence3)
    (limit : NavierSource.F64) (admitted : Admitted limit.bits)
    (invalid : ¬Admitted row.prepared.receipt.timestep.bits) :
    RadauEndpointDerivativeDivergence3.within_absolute_limit row limit =
      ok (.Err cartesian.stokes3.Stokes3Error.Time) := by
  obtain ⟨_, cap_returns, _, _⟩ := admitted_returns limit.bits admitted
  obtain ⟨_, step_refuses⟩ := invalid_returns _ invalid
  simp! only [RadauEndpointDerivativeDivergence3.within_absolute_limit,
    NavierRadauEndpointLimitCapture.core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
    cap_returns, original_timestep_word, step_refuses, bind_tc_ok,
    NavierRadauEndpointLimitCapture.core.result.Result.map_err,
    NavierArithmeticSource.core.result.Result.map_err, if_true,
    core.result.Result.Insts.CoreOpsTry.branch]

end Navier.RadauEndpointDivergenceCapture

/-- info: 'Navier.RadauEndpointDivergenceCapture.original_timestep_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.original_timestep_word

/-- info: 'Navier.RadauEndpointDivergenceCapture.within_absolute_limit_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.within_absolute_limit_returns

/-- info: 'Navier.RadauEndpointDivergenceCapture.invalid_limit_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.invalid_limit_refuses

/-- info: 'Navier.RadauEndpointDivergenceCapture.invalid_timestep_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointDivergenceCapture.invalid_timestep_refuses
