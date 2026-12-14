import Lean
import Navier.FreeSurface.ObservationRegressions
import Navier.Semantics.FreeSurfaceObservationAccuracyRegressions

/-! Complete type/value/opaque dependency audit of the emitted observation route.
The public physical theorem has its own checked source-contact closure. This
structural check supplements the constructor and execution regressions. -/

namespace Navier.FreeSurface.ObservationAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private partial def reachable (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    if seen.contains constantName then reachable env rest seen
    else match env.find? constantName with
      | none => .error s!"missing dependency {constantName}"
      | some info => reachable env ((typeValue info).toList ++ rest) (seen.insert constantName)

syntax "#audit_free_surface_observation" : command

elab_rules : command
  | `(#audit_free_surface_observation) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.FreeSurfaceObservationSource.Types",
      "Navier.FreeSurfaceObservationSource.Funs",
      "Navier.FreeSurface.ObservationArithmetic",
      "Navier.FreeSurface.Observation",
      "Navier.FreeSurface.ObservationShutter",
      "Navier.FreeSurface.ObservationAccumulation",
      "Navier.FreeSurface.ObservationHistory",
      "Navier.FreeSurface.ObservationAccuracy",
      "Navier.FreeSurface.ObservationExecution",
      "Navier.FreeSurface.ObservationRegressions",
      "Navier.Semantics.FreeSurfaceSourceObservationEnvelope",
      "Navier.Semantics.FreeSurfaceObservationShutter",
      "Navier.Semantics.FreeSurfaceObservationAccuracy",
      "Navier.Semantics.FreeSurfaceObservationAccuracyRegressions"]
    let sourceRoots : List Name := [
      `NavierFreeSurfaceObservationSource.free_surface.InitialCore.new,
      `NavierFreeSurfaceObservationSource.free_surface.Q44Phase.from_words,
      `NavierFreeSurfaceObservationSource.free_surface.Q44Phase.impl.words,
      `NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.charge,
      `NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.new,
      `NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.cancel,
      `NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.commit,
      `NavierFreeSurfaceObservationSource.free_surface.commit.Producer.advance,
      `NavierFreeSurfaceObservationSource.free_surface.commit.Producer.prepare,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.candidate,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.new,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.chart_after,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.height_range,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.q_numerators,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.install,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.new,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.prospective,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.replace,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.advance,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.completed,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.producer,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.shutter,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.start,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.into_producer,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.accuracy_radius_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.covered_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.history,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.request,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.missing_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.phase_numerators,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.physical_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_forcing_squared_q80,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.state_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.lower_q16,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.upper_q16,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.covered_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.impl.cells,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.missing_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.original_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.add,
      `NavierFreeSurfaceObservationSource.free_surface.observation.add_word,
      `NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div,
      `NavierFreeSurfaceObservationSource.free_surface.observation.multiply,
      `NavierFreeSurfaceObservationSource.free_surface.observation.narrow,
      `NavierFreeSurfaceObservationSource.free_surface.packet.admit,
      `NavierFreeSurfaceObservationSource.free_surface.packet.amplitude,
      `NavierFreeSurfaceObservationSource.free_surface.packet.difference,
      `NavierFreeSurfaceObservationSource.free_surface.packet.header,
      `NavierFreeSurfaceObservationSource.free_surface.packet.reserved,
      `NavierFreeSurfaceObservationSource.free_surface.packet.word,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.beta_q48,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.charge,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.coefficients_q48,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.swapped,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.kappa_ratio,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.new,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.ratios,
      `NavierFreeSurfaceObservationSource.reference.NonZeroRegister.new,
      `NavierFreeSurfaceObservationSource.reference.Register.compare,
      `NavierFreeSurfaceObservationSource.reference.Register.div_rem,
      `NavierFreeSurfaceObservationSource.reference.Register.div_round_ties_even,
      `NavierFreeSurfaceObservationSource.reference.Register.divide_word,
      `NavierFreeSurfaceObservationSource.reference.Register.from_limbs,
      `NavierFreeSurfaceObservationSource.reference.Register.is_zero,
      `NavierFreeSurfaceObservationSource.reference.Register.mul_word,
      `NavierFreeSurfaceObservationSource.reference.Register.overflowing_add,
      `NavierFreeSurfaceObservationSource.reference.Register.shift_in,
      `NavierFreeSurfaceObservationSource.reference.Register.subtract,
      `NavierFreeSurfaceObservationSource.reference.free_surface.add,
      `NavierFreeSurfaceObservationSource.reference.free_surface.advance,
      `NavierFreeSurfaceObservationSource.reference.free_surface.decode,
      `NavierFreeSurfaceObservationSource.reference.free_surface.encode,
      `NavierFreeSurfaceObservationSource.reference.free_surface.increment,
      `NavierFreeSurfaceObservationSource.reference.free_surface.multiply,
      `NavierFreeSurfaceObservationSource.reference.free_surface.negate,
      `NavierFreeSurfaceObservationSource.reference.free_surface.norm_squared,
      `NavierFreeSurfaceObservationSource.reference.free_surface.q_numerator,
      `NavierFreeSurfaceObservationSource.reference.free_surface.square,
      `NavierFreeSurfaceObservationSource.reference.free_surface.wide,
      `NavierFreeSurfaceObservationSource.reference.free_surface.within_q]
    let roots : List Name := [
      `NavierFreeSurfaceObservationSource.free_surface.InitialCore.new,
      `NavierFreeSurfaceObservationSource.free_surface.Q44Phase.from_words,
      `NavierFreeSurfaceObservationSource.free_surface.Q44Phase.impl.words,
      `NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.charge,
      `NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.new,
      `NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.cancel,
      `NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.commit,
      `NavierFreeSurfaceObservationSource.free_surface.commit.Producer.advance,
      `NavierFreeSurfaceObservationSource.free_surface.commit.Producer.prepare,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.candidate,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.new,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.chart_after,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.height_range,
      `NavierFreeSurfaceObservationSource.free_surface.evolution.q_numerators,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.install,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.new,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.prospective,
      `NavierFreeSurfaceObservationSource.free_surface.ledger.replace,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.advance,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.completed,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.producer,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.shutter,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.start,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.into_producer,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.accuracy_radius_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.covered_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.history,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.request,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.missing_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.phase_numerators,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.physical_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_forcing_squared_q80,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.state_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.lower_q16,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.upper_q16,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.covered_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.impl.cells,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.missing_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.original_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.add,
      `NavierFreeSurfaceObservationSource.free_surface.observation.add_word,
      `NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div,
      `NavierFreeSurfaceObservationSource.free_surface.observation.multiply,
      `NavierFreeSurfaceObservationSource.free_surface.observation.narrow,
      `NavierFreeSurfaceObservationSource.free_surface.packet.admit,
      `NavierFreeSurfaceObservationSource.free_surface.packet.amplitude,
      `NavierFreeSurfaceObservationSource.free_surface.packet.difference,
      `NavierFreeSurfaceObservationSource.free_surface.packet.header,
      `NavierFreeSurfaceObservationSource.free_surface.packet.reserved,
      `NavierFreeSurfaceObservationSource.free_surface.packet.word,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.beta_q48,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.charge,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.coefficients_q48,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Chart.swapped,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.kappa_ratio,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.new,
      `NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.ratios,
      `NavierFreeSurfaceObservationSource.reference.NonZeroRegister.new,
      `NavierFreeSurfaceObservationSource.reference.Register.compare,
      `NavierFreeSurfaceObservationSource.reference.Register.div_rem,
      `NavierFreeSurfaceObservationSource.reference.Register.div_round_ties_even,
      `NavierFreeSurfaceObservationSource.reference.Register.divide_word,
      `NavierFreeSurfaceObservationSource.reference.Register.from_limbs,
      `NavierFreeSurfaceObservationSource.reference.Register.is_zero,
      `NavierFreeSurfaceObservationSource.reference.Register.mul_word,
      `NavierFreeSurfaceObservationSource.reference.Register.overflowing_add,
      `NavierFreeSurfaceObservationSource.reference.Register.shift_in,
      `NavierFreeSurfaceObservationSource.reference.Register.subtract,
      `NavierFreeSurfaceObservationSource.reference.free_surface.add,
      `NavierFreeSurfaceObservationSource.reference.free_surface.advance,
      `NavierFreeSurfaceObservationSource.reference.free_surface.decode,
      `NavierFreeSurfaceObservationSource.reference.free_surface.encode,
      `NavierFreeSurfaceObservationSource.reference.free_surface.increment,
      `NavierFreeSurfaceObservationSource.reference.free_surface.multiply,
      `NavierFreeSurfaceObservationSource.reference.free_surface.negate,
      `NavierFreeSurfaceObservationSource.reference.free_surface.norm_squared,
      `NavierFreeSurfaceObservationSource.reference.free_surface.q_numerator,
      `NavierFreeSurfaceObservationSource.reference.free_surface.square,
      `NavierFreeSurfaceObservationSource.reference.free_surface.wide,
      `NavierFreeSurfaceObservationSource.reference.free_surface.within_q,
      `Navier.FreeSurface.ObservationArithmetic.AddMeaning,
      `Navier.FreeSurface.ObservationArithmetic.add_exact,
      `Navier.FreeSurface.ObservationArithmetic.add_success,
      `Navier.FreeSurface.ObservationArithmetic.add_total,
      `Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning,
      `Navier.FreeSurface.ObservationArithmetic.multiply_exact,
      `Navier.FreeSurface.ObservationArithmetic.multiply_success,
      `Navier.FreeSurface.ObservationArithmetic.multiply_total,
      `Navier.FreeSurface.ObservationArithmetic.ceilQuotient,
      `Navier.FreeSurface.ObservationArithmetic.ceilQuotient_bounds,
      `Navier.FreeSurface.ObservationArithmetic.ceilQuotient_le,
      `Navier.FreeSurface.ObservationArithmetic.ceil_div_zero,
      `Navier.FreeSurface.ObservationArithmetic.ceil_div_total,
      `Navier.FreeSurface.ObservationArithmetic.ceil_div_success,
      `Navier.FreeSurface.ObservationArithmetic.ceil_div_value,
      `Navier.FreeSurface.ObservationArithmetic.AddWordMeaning,
      `Navier.FreeSurface.ObservationArithmetic.cast32_128,
      `Navier.FreeSurface.ObservationArithmetic.cast64_128,
      `Navier.FreeSurface.ObservationArithmetic.narrow_success,
      `Navier.FreeSurface.ObservationArithmetic.add_word_spec,
      `Navier.FreeSurface.ObservationArithmetic.add_word_success,
      `Navier.FreeSurface.Observation.new_exact,
      `Navier.FreeSurface.Observation.into_producer_exact,
      `Navier.FreeSurface.Observation.full_refusal,
      `Navier.FreeSurface.Observation.producer_refusal,
      `Navier.FreeSurface.Observation.accounting_refusal,
      `Navier.FreeSurface.Observation.advance_success,
      `Navier.FreeSurface.Observation.Executed,
      `Navier.FreeSurface.Observation.executed_source,
      `Navier.FreeSurface.Observation.accuracy_pass,
      `Navier.FreeSurface.Observation.accuracy_inconclusive,
      `Navier.FreeSurface.Observation.accuracy_outside,
      `Navier.FreeSurface.ObservationShutter.originalWord,
      `Navier.FreeSurface.ObservationShutter.coveredWord,
      `Navier.FreeSurface.ObservationShutter.cell,
      `Navier.FreeSurface.ObservationShutter.massSum,
      `Navier.FreeSurface.ObservationShutter.massSum_zero,
      `Navier.FreeSurface.ObservationShutter.massSum_succ,
      `Navier.FreeSurface.ObservationShutter.massSum_le,
      `Navier.FreeSurface.ObservationShutter.Meaning,
      `Navier.FreeSurface.ObservationShutter.new_success,
      `Navier.FreeSurface.ObservationShutter.coordinate,
      `Navier.FreeSurface.ObservationShutter.coordinate_read,
      `Navier.FreeSurface.ObservationShutter.rectangle_success,
      `Navier.FreeSurface.ObservationAccumulation.phaseIncrement,
      `Navier.FreeSurface.ObservationAccumulation.heightMagnitude,
      `Navier.FreeSurface.ObservationAccumulation.RecordMeaning,
      `Navier.FreeSurface.ObservationAccumulation.record_success,
      `Navier.FreeSurface.ObservationHistory.cellAt,
      `Navier.FreeSurface.ObservationHistory.chargeSum,
      `Navier.FreeSurface.ObservationHistory.phaseSum,
      `Navier.FreeSurface.ObservationHistory.phaseSum_eq_fin,
      `Navier.FreeSurface.ObservationHistory.shutter_mass_sum,
      `Navier.FreeSurface.ObservationHistory.Meaning,
      `Navier.FreeSurface.ObservationHistory.executed_meaning,
      `Navier.FreeSurface.ObservationHistory.first_jump,
      `Navier.FreeSurface.ObservationHistory.fresh_meaning,
      `Navier.FreeSurface.ObservationHistory.fresh_first_jump,
      `Navier.FreeSurface.ObservationAccuracy.Null,
      `Navier.FreeSurface.ObservationAccuracy.NumericCore,
      `Navier.FreeSurface.ObservationAccuracy.nonnull_success,
      `Navier.FreeSurface.ObservationAccuracy.null_success,
      `Navier.FreeSurface.ObservationAccuracy.pass_success,
      `Navier.FreeSurface.ObservationAccuracy.inconclusive_success,
      `Navier.FreeSurface.ObservationAccuracy.state_projection,
      `Navier.FreeSurface.ObservationAccuracy.component_projections,
      `Navier.FreeSurface.ObservationAccuracy.ReadingProjections,
      `Navier.FreeSurface.ObservationAccuracy.reading_projections,
      `Navier.FreeSurface.ObservationExecution.advance_replay,
      `Navier.FreeSurface.ObservationExecution.advance_refusal,
      `Navier.FreeSurface.ObservationExecution.Transcript,
      `Navier.FreeSurface.ObservationExecution.transcript_shape,
      `Navier.FreeSurface.ObservationExecution.transcript_execution,
      `Navier.FreeSurface.ObservationExecution.transcript_view,
      `Navier.FreeSurface.ObservationRegressions.unitParameters,
      `Navier.FreeSurface.ObservationRegressions.zeroInitial,
      `Navier.FreeSurface.ObservationRegressions.zeroOwner,
      `Navier.FreeSurface.ObservationRegressions.unit_parameters_admitted,
      `Navier.FreeSurface.ObservationRegressions.unit_parameters_actual,
      `Navier.FreeSurface.ObservationRegressions.zero_owner_invariant,
      `Navier.FreeSurface.ObservationRegressions.zero_owner_actual,
      `Navier.FreeSurface.ObservationRegressions.singleMass,
      `Navier.FreeSurface.ObservationRegressions.singleShutter,
      `Navier.FreeSurface.ObservationRegressions.single_shutter_actual,
      `Navier.FreeSurface.ObservationRegressions.zeroCoverageMass,
      `Navier.FreeSurface.ObservationRegressions.zeroCoverageShutter,
      `Navier.FreeSurface.ObservationRegressions.zero_coverage_shutter_actual,
      `Navier.FreeSurface.ObservationRegressions.zeroPacket,
      `Navier.FreeSurface.ObservationRegressions.zero_packet_legal,
      `Navier.FreeSurface.ObservationRegressions.cubicCharge,
      `Navier.FreeSurface.ObservationRegressions.zero_receipt_shape,
      `Navier.FreeSurface.ObservationRegressions.zeroAccumulation,
      `Navier.FreeSurface.ObservationRegressions.zero_record_actual,
      `Navier.FreeSurface.ObservationRegressions.initialHistory,
      `Navier.FreeSurface.ObservationRegressions.initial_history_actual,
      `Navier.FreeSurface.ObservationRegressions.zero_wrapper_actual,
      `Navier.FreeSurface.ObservationRegressions.lower,
      `Navier.FreeSurface.ObservationRegressions.upper,
      `Navier.FreeSurface.ObservationRegressions.rectangle,
      `Navier.FreeSurface.ObservationRegressions.rectangle_actual,
      `Navier.FreeSurface.ObservationRegressions.request,
      `Navier.FreeSurface.ObservationRegressions.accuracyData,
      `Navier.FreeSurface.ObservationRegressions.partial_accuracy_actual,
      `Navier.FreeSurface.ObservationRegressions.malformed_wrapper_spends_one,
      `Navier.FreeSurface.ObservationRegressions.mixed_attempts_pass,
      `Navier.FreeSurface.ObservationRegressions.equality_is_inconclusive,
      `Navier.FreeSurface.ObservationRegressions.component_identity_and_nonzero,
      `Navier.FreeSurface.ObservationRegressions.nullRequest,
      `Navier.FreeSurface.ObservationRegressions.nullData,
      `Navier.FreeSurface.ObservationRegressions.null_accuracy_actual,
      `Navier.FreeSurface.ObservationRegressions.zero_coverage_retains_original,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.heightScale_ge_one,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.physicalHeight_error_le_state,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.rectangle_mean_abs_le,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.height_row_bound,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_x_row_bound,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_y_null,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.accuracy_compose,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.density_accuracy,
      `Navier.Semantics.FreeSurfaceObservationShutter.density,
      `Navier.Semantics.FreeSurfaceObservationShutter.density_integrable,
      `Navier.Semantics.FreeSurfaceObservationShutter.density_integral,
      `Navier.Semantics.FreeSurfaceObservationShutter.density_coverage,
      `Navier.Semantics.FreeSurfaceObservationShutter.density_cell,
      `Navier.Semantics.FreeSurfaceObservationShutter.density_nonzero_cell,
      `Navier.Semantics.FreeSurfaceObservationShutter.density_outside,
      `Navier.Semantics.FreeSurfaceObservationShutter.affine_integral,
      `Navier.Semantics.FreeSurfaceObservationShutter.source_cell_integral,
      `Navier.Semantics.FreeSurfaceObservationShutter.weighted_cell_integral,
      `Navier.Semantics.FreeSurfaceObservationShutter.weights,
      `Navier.Semantics.FreeSurfaceObservationShutter.admitted_mass,
      `Navier.Semantics.FreeSurfaceObservationShutter.admitted_coverage,
      `Navier.Semantics.FreeSurfaceObservationShutter.heightHistory_cell_Ico,
      `Navier.Semantics.FreeSurfaceObservationShutter.sourceExposure_coefficients,
      `Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod,
      `Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_moment,
      `Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_null,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.ceil_real_bound,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_bound,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_components_bound,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.phase_norm_le_l1,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.decoded_height_bound,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.charge_prefix_le,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope_mono,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.LoadInterpretation,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.mismatch_prefix_le,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.cell_in_global,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.finite_density_enclosure,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.phaseReadout,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.source_readout_denotes,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.external_envelope_exists,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.executed_accuracy,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.semantic_row_bound,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.AccuracyEnclosure,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_reading_accuracy,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.pass_strict_accuracy,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.null_model_observation,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.null_density_exposure,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_null_accuracy,
      `Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_partial_accuracy,
      `Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_null_has_no_state_premise,
      `Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.zero_coverage_has_positive_original_mass]
    let requiredContacts : List Name := [
      `Navier.FreeSurface.ObservationExecution.transcript_view,
      `Navier.FreeSurface.ObservationExecution.transcript_execution,
      `Navier.FreeSurface.Success.step_total,
      `Navier.FreeSurface.Observation.advance_success,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.advance,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data,
      `NavierFreeSurfaceSource.free_surface.commit.Producer.advance,
      `Navier.FreeSurface.ObservationAccuracy.pass_success,
      `Navier.FreeSurface.ObservationAccuracy.inconclusive_success,
      `Navier.FreeSurface.ObservationAccuracy.nonnull_success,
      `Navier.FreeSurface.ObservationAccuracy.reading_projections,
      `Navier.FreeSurface.ObservationShutter.new_success,
      `Navier.FreeSurface.ObservationShutter.rectangle_success,
      `Navier.FreeSurface.ObservationHistory.fresh_meaning,
      `Navier.FreeSurface.ObservationAccumulation.record_success,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.executed_accuracy,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.external_envelope_exists,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.finite_density_enclosure,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.external_state_envelope_exists,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_radius_bound,
      `Navier.FreeSurface.ObservationStateRadius.selected_initial_success,
      `Navier.FreeSurface.ObservationStateRadius.state_radius_success,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_components_bound,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.source_readout_denotes,
      `Navier.Semantics.FreeSurfaceObservationShutter.sourceExposure_coefficients,
      `Navier.Semantics.FreeSurfaceSourceLoadComparison.external_source_certificate_exists,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.phase_numerators,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.state_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.covered_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.missing_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.physical_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.accuracy_radius_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_forcing_squared_q80,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80]
    let physicalRoot := `Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_reading_accuracy
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let owned := env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none
    unless !owned.isEmpty do throwError "empty observation audit"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    let allOwned ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
    for constantName in owned do
      let some info := env.find? constantName | throwError "missing owned declaration {constantName}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial owned declaration {constantName}"
      match info with
      | .axiomInfo _ => throwError "owned axiom {constantName}"
      | _ => pure ()
    for constantName in allOwned.toList do
      match env.find? constantName with
      | some (.axiomInfo _) => unless allowed.contains constantName do throwError "nonstandard owned axiom {constantName}"
      | _ => pure ()
    let physical ← match reachable env [physicalRoot] with
      | .ok names => pure names
      | .error error => throwError error
    unless !requiredContacts.isEmpty do throwError "empty physical source-contact requirement"
    for contact in requiredContacts do
      unless physical.contains contact do throwError "public physical theorem misses contact {contact}"
    let mut rows : Array Json := #[]
    let mut union : NameSet := {}
    for root in roots do
      let some info := env.find? root | throwError "missing dependency root {root}"
      let isDefinition := match info with | .defnInfo _ => true | _ => false
      if sourceRoots.contains root && !isDefinition then throwError "not an emitted definition {root}"
      let all ← match reachable env [root] with
        | .ok names => pure names
        | .error error => throwError error
      for constantName in all.toList do union := union.insert constantName
      let axioms := all.toList.filter fun constantName => match env.find? constantName with
        | some (.axiomInfo _) => true
        | _ => false
      for constantName in axioms do
        unless allowed.contains constantName do throwError "nonstandard axiom {constantName} in {root}"
      rows := rows.push (Json.mkObj [
        ("root", toJson root.toString),
        ("is_definition", toJson isDefinition),
        ("direct_constants", toJson ((typeValue info).toList.map Name.toString)),
        ("reachable_constant_count", toJson all.size),
        ("axioms", toJson (axioms.map Name.toString))])
    let report := Json.mkObj [
      ("status", toJson "strict-free-surface-observation-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("source_roots", toJson (sourceRoots.map Name.toString)),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (union.toList.map Name.toString)),
      ("physical_accuracy_reachability", Json.mkObj [
        ("root", toJson physicalRoot.toString),
        ("required_contacts", toJson (requiredContacts.map Name.toString))])]
    if let some destination ← liftIO (IO.getEnv "NAVIER_FREE_SURFACE_OBSERVATION_DEPENDENCY_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

#audit_free_surface_observation

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.InitialCore.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.InitialCore.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.Q44Phase.from_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.Q44Phase.from_words

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.Q44Phase.impl.words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.Q44Phase.impl.words

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.charge

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.new' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.cancel

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.commit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.commit

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.Producer.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.Producer.advance

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.Producer.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.Producer.prepare

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.candidate

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.chart_after' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.chart_after

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.height_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.height_range

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.q_numerators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.q_numerators

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.install

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.prospective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.prospective

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.replace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.replace

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.advance

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.completed

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.producer

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.shutter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.shutter

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.start

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.into_producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.into_producer

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.accuracy_radius_q32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.accuracy_radius_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.covered_error_q32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.covered_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.history

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.request

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.missing_error_q32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.missing_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.phase_numerators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.phase_numerators

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.physical_error_q32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.physical_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_forcing_squared_q80' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_forcing_squared_q80

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.state_error_q32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.state_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.lower_q16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.lower_q16

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.upper_q16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.upper_q16

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.covered_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.covered_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.impl.cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.impl.cells

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.missing_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.missing_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.original_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.original_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.add

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.add_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.add_word

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.multiply' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.multiply

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.narrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.narrow

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.admit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.admit

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.amplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.amplitude

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.difference

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.header' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.header

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.reserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.reserved

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.word

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.beta_q48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.beta_q48

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.charge

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.coefficients_q48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.coefficients_q48

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.swapped' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.swapped

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.kappa_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.kappa_ratio

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.ratios' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.ratios

/-- info: 'NavierFreeSurfaceObservationSource.reference.NonZeroRegister.new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.NonZeroRegister.new

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.compare

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.div_rem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.div_rem

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.div_round_ties_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.div_round_ties_even

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.divide_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.divide_word

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.from_limbs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.from_limbs

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.is_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.is_zero

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.mul_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.mul_word

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.overflowing_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.overflowing_add

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.shift_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.shift_in

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.subtract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.subtract

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.add

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.advance

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.decode

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.encode

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.increment

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.multiply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.multiply

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.negate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.negate

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.norm_squared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.norm_squared

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.q_numerator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.q_numerator

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.square

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.wide

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.within_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.within_q

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddMeaning' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddMeaning

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_exact

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_total

/-- info: 'Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_exact

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_total

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceilQuotient' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceilQuotient

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceilQuotient_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceilQuotient_bounds

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceilQuotient_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceilQuotient_le

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_zero

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_total

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_value

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddWordMeaning' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddWordMeaning

/-- info: 'Navier.FreeSurface.ObservationArithmetic.cast32_128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.cast32_128

/-- info: 'Navier.FreeSurface.ObservationArithmetic.cast64_128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.cast64_128

/-- info: 'Navier.FreeSurface.ObservationArithmetic.narrow_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.narrow_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_word_spec

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_word_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_word_success

/-- info: 'Navier.FreeSurface.Observation.new_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.new_exact

/-- info: 'Navier.FreeSurface.Observation.into_producer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.into_producer_exact

/-- info: 'Navier.FreeSurface.Observation.full_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.full_refusal

/-- info: 'Navier.FreeSurface.Observation.producer_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.producer_refusal

/-- info: 'Navier.FreeSurface.Observation.accounting_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accounting_refusal

/-- info: 'Navier.FreeSurface.Observation.advance_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.advance_success

/-- info: 'Navier.FreeSurface.Observation.Executed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed

/-- info: 'Navier.FreeSurface.Observation.executed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.executed_source

/-- info: 'Navier.FreeSurface.Observation.accuracy_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accuracy_pass

/-- info: 'Navier.FreeSurface.Observation.accuracy_inconclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accuracy_inconclusive

/-- info: 'Navier.FreeSurface.Observation.accuracy_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accuracy_outside

/-- info: 'Navier.FreeSurface.ObservationShutter.originalWord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.originalWord

/-- info: 'Navier.FreeSurface.ObservationShutter.coveredWord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coveredWord

/-- info: 'Navier.FreeSurface.ObservationShutter.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.cell

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum_zero

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum_succ

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum_le

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning

/-- info: 'Navier.FreeSurface.ObservationShutter.new_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.new_success

/-- info: 'Navier.FreeSurface.ObservationShutter.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coordinate

/-- info: 'Navier.FreeSurface.ObservationShutter.coordinate_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coordinate_read

/-- info: 'Navier.FreeSurface.ObservationShutter.rectangle_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.rectangle_success

/-- info: 'Navier.FreeSurface.ObservationAccumulation.phaseIncrement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.phaseIncrement

/-- info: 'Navier.FreeSurface.ObservationAccumulation.heightMagnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.heightMagnitude

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning

/-- info: 'Navier.FreeSurface.ObservationAccumulation.record_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.record_success

/-- info: 'Navier.FreeSurface.ObservationHistory.cellAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.cellAt

/-- info: 'Navier.FreeSurface.ObservationHistory.chargeSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.chargeSum

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum_eq_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum_eq_fin

/-- info: 'Navier.FreeSurface.ObservationHistory.shutter_mass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.shutter_mass_sum

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning

/-- info: 'Navier.FreeSurface.ObservationHistory.executed_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.executed_meaning

/-- info: 'Navier.FreeSurface.ObservationHistory.first_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.first_jump

/-- info: 'Navier.FreeSurface.ObservationHistory.fresh_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.fresh_meaning

/-- info: 'Navier.FreeSurface.ObservationHistory.fresh_first_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.fresh_first_jump

/-- info: 'Navier.FreeSurface.ObservationAccuracy.Null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.Null

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore

/-- info: 'Navier.FreeSurface.ObservationAccuracy.nonnull_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.nonnull_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.null_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.null_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.pass_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.pass_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.inconclusive_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.inconclusive_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.state_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.state_projection

/-- info: 'Navier.FreeSurface.ObservationAccuracy.component_projections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.component_projections

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections

/-- info: 'Navier.FreeSurface.ObservationAccuracy.reading_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.reading_projections

/-- info: 'Navier.FreeSurface.ObservationExecution.advance_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.advance_replay

/-- info: 'Navier.FreeSurface.ObservationExecution.advance_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.advance_refusal

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript

/-- info: 'Navier.FreeSurface.ObservationExecution.transcript_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.transcript_shape

/-- info: 'Navier.FreeSurface.ObservationExecution.transcript_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.transcript_execution

/-- info: 'Navier.FreeSurface.ObservationExecution.transcript_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.transcript_view

/-- info: 'Navier.FreeSurface.ObservationRegressions.unitParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.unitParameters

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroInitial

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroOwner

/-- info: 'Navier.FreeSurface.ObservationRegressions.unit_parameters_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.unit_parameters_admitted

/-- info: 'Navier.FreeSurface.ObservationRegressions.unit_parameters_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.unit_parameters_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_owner_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_owner_invariant

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_owner_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_owner_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.singleMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.singleMass

/-- info: 'Navier.FreeSurface.ObservationRegressions.singleShutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.singleShutter

/-- info: 'Navier.FreeSurface.ObservationRegressions.single_shutter_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.single_shutter_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroCoverageMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroCoverageMass

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroCoverageShutter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroCoverageShutter

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_coverage_shutter_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_coverage_shutter_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroPacket

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_packet_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_packet_legal

/-- info: 'Navier.FreeSurface.ObservationRegressions.cubicCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.cubicCharge

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_receipt_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_receipt_shape

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroAccumulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroAccumulation

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_record_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_record_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.initialHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.initialHistory

/-- info: 'Navier.FreeSurface.ObservationRegressions.initial_history_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.initial_history_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_wrapper_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_wrapper_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.lower

/-- info: 'Navier.FreeSurface.ObservationRegressions.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.upper

/-- info: 'Navier.FreeSurface.ObservationRegressions.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.rectangle

/-- info: 'Navier.FreeSurface.ObservationRegressions.rectangle_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.rectangle_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.request

/-- info: 'Navier.FreeSurface.ObservationRegressions.accuracyData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.accuracyData

/-- info: 'Navier.FreeSurface.ObservationRegressions.partial_accuracy_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.partial_accuracy_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.malformed_wrapper_spends_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.malformed_wrapper_spends_one

/-- info: 'Navier.FreeSurface.ObservationRegressions.mixed_attempts_pass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.mixed_attempts_pass

/-- info: 'Navier.FreeSurface.ObservationRegressions.equality_is_inconclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.equality_is_inconclusive

/-- info: 'Navier.FreeSurface.ObservationRegressions.component_identity_and_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.component_identity_and_nonzero

/-- info: 'Navier.FreeSurface.ObservationRegressions.nullRequest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.nullRequest

/-- info: 'Navier.FreeSurface.ObservationRegressions.nullData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.nullData

/-- info: 'Navier.FreeSurface.ObservationRegressions.null_accuracy_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.null_accuracy_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_coverage_retains_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_coverage_retains_original

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.heightScale_ge_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.heightScale_ge_one

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.physicalHeight_error_le_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.physicalHeight_error_le_state

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.rectangle_mean_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.rectangle_mean_abs_le

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.height_row_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.height_row_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_x_row_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_x_row_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_y_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_y_null

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.accuracy_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.accuracy_compose

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.density_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.density_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_integrable

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_coverage

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_cell

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_nonzero_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_nonzero_cell

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_outside

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.affine_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.affine_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.source_cell_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.source_cell_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.weighted_cell_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.weighted_cell_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.weights

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.admitted_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.admitted_mass

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.admitted_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.admitted_coverage

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.heightHistory_cell_Ico' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.heightHistory_cell_Ico

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.sourceExposure_coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.sourceExposure_coefficients

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_moment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_moment

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_null

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.ceil_real_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.ceil_real_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_components_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_components_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.phase_norm_le_l1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.phase_norm_le_l1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.decoded_height_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.decoded_height_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.charge_prefix_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.charge_prefix_le

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope_mono

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.LoadInterpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.LoadInterpretation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.mismatch_prefix_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.mismatch_prefix_le

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.cell_in_global' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.cell_in_global

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.finite_density_enclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.finite_density_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.phaseReadout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.phaseReadout

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.source_readout_denotes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.source_readout_denotes

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.external_envelope_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.external_envelope_exists

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.executed_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.executed_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semantic_row_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semantic_row_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.AccuracyEnclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.AccuracyEnclosure

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_reading_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_reading_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.pass_strict_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.pass_strict_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.null_model_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.null_model_observation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.null_density_exposure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.null_density_exposure

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_null_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_null_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_partial_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_partial_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_null_has_no_state_premise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_null_has_no_state_premise

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.zero_coverage_has_positive_original_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.zero_coverage_has_positive_original_mass

end Navier.FreeSurface.ObservationAudit
