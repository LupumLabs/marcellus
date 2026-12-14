import Lean
import Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions
import Navier.Semantics.FreeSurfaceObservationAccuracyRegressions

/-! Complete owned semantic/source type, value and opaque dependency audit.
The elaboration-time auditor is outside the logical semantic roots. -/

namespace Navier.FreeSurface.PrimarySlopeEnvelopeAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private partial def reachable (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    if seen.contains constantName then reachable env rest seen
    else match env.find? constantName with
      | none => .error s!"missing dependency {constantName}"
      | some info => reachable env ((typeValue info).toList ++ rest) (seen.insert constantName)

syntax "#audit_free_surface_primary_slope" : command

elab_rules : command
  | `(#audit_free_surface_primary_slope) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.FreeSurfaceObservationSource.Types",
      "Navier.FreeSurfaceObservationSource.Funs",
      "Navier.FreeSurface.ObservationArithmetic",
      "Navier.FreeSurface.Observation",
      "Navier.FreeSurface.ObservationShutter",
      "Navier.FreeSurface.ObservationAccumulation",
      "Navier.FreeSurface.ObservationHistory",
      "Navier.FreeSurface.ObservationStateRadius",
      "Navier.FreeSurface.ObservationAccuracy",
      "Navier.FreeSurface.ObservationExecution",
      "Navier.FreeSurface.ObservationRegressions",
      "Navier.FreeSurface.PrimarySlopeEnvelope",
      "Navier.Semantics.FreeSurfaceSourceObservationEnvelope",
      "Navier.Semantics.FreeSurfaceObservationShutter",
      "Navier.Semantics.FreeSurfaceObservationAccuracy",
      "Navier.Semantics.FreeSurfaceObservationAccuracyRegressions",
      "Navier.Semantics.FreeSurfacePrimarySlopeEnvelope",
      "Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions"]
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
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.slope_envelope,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.covered_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.history,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.premises,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.missing_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.original_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_reference_q32,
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
      `NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeErrorQ32.raw,
      `NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeReferenceQ32.raw,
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
    let scalarContacts : List Name := [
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
      `NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.external_state_envelope_exists,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_radius_bound,
      `Navier.FreeSurface.ObservationStateRadius.selected_initial_success,
      `Navier.FreeSurface.ObservationStateRadius.state_radius_success,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius]
    let strongContacts : List Name := [
      `Navier.FreeSurface.ObservationExecution.transcript_view,
      `Navier.FreeSurface.ObservationExecution.transcript_execution,
      `Navier.FreeSurface.ObservationExecution.advance_refusal,
      `Navier.FreeSurface.Success.step_total,
      `Navier.FreeSurface.Observation.advance_success,
      `Navier.FreeSurface.ObservationStateRadius.selected_initial_success,
      `Navier.FreeSurface.ObservationStateRadius.state_radius_success,
      `Navier.FreeSurface.PrimarySlopeEnvelope.source_success,
      `Navier.FreeSurface.PrimarySlopeEnvelope.projections,
      `Navier.FreeSurface.PrimarySlopeEnvelope.missing_mass_success,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.external_state_envelope_exists,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_radius_bound,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.state_mismatch_prefix_le,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.StateInitialInterpretation,
      `Navier.Semantics.FreeSurfaceObservationAccuracy.StateLoadInterpretation,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.transcript_primary_slope_envelope,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.executed_slope_envelope,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_error,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_bound,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_derivative,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_errors_of_enclosure,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_error_bounds,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retained_errors,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zero_filled_errors,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_samples_mass,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.physical_finite_errors,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.uniform_vector_physical_composition,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteEnclosure,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteErrorBounds,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.referenceSamples,
      `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.sourceSamples,
      `Navier.Semantics.FreeSurfacePhysicalFourier.gradient,
      `Navier.Semantics.FreeSurfacePhysicalFourier.gradient_apply,
      `Navier.Semantics.FreeSurfaceHorizontalRealization.height_hasDerivAt,
      `Navier.Semantics.FreeSurfaceSourceHeightExposure.prefixSource_physicalHeight,
      `Navier.Semantics.FreeSurfaceSourceObservationEnvelope.physicalHeight_error_le_state,
      `NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.new,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.advance,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.slope_envelope,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.history,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.premises,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_error_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_reference_q32,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.original_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.covered_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.missing_mass,
      `NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeErrorQ32.raw,
      `NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeReferenceQ32.raw,
      `NavierFreeSurfaceSource.free_surface.commit.Producer.advance]
    let scalarRoot := `Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_reading_accuracy
    let strongRoot := `Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.transcript_primary_slope_errors
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let owned := (env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty primary slope audit"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    for root in sourceRoots do
      unless owned.contains root do throwError "source root outside owned inventory {root}"
    let authoredPublic := owned.filter fun constantName =>
      !constantName.isInternal && match env.getModuleIdxFor? constantName with
        | some index => !(["Navier.FreeSurfaceObservationSource.Types", "Navier.FreeSurfaceObservationSource.Funs"].contains
            env.header.moduleNames[index.toNat]!.toString)
        | none => false
    let guards := (sourceRoots ++ authoredPublic).mergeSort (fun a b => a.toString ≤ b.toString)
    let allOwned ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
    for (root, contacts) in [(scalarRoot, scalarContacts), (strongRoot, strongContacts)] do
      unless !contacts.isEmpty do throwError "empty physical source-contact requirement {root}"
      let all ← match reachable env [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in contacts do
        unless all.contains contact do throwError "public theorem {root} misses contact {contact}"
    let mut inventory : Array Json := #[]
    for constantName in owned do
      let some info := env.find? constantName | throwError "missing owned declaration {constantName}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial owned declaration {constantName}"
      let value := info.value? (allowOpaque := true)
      match info with
      | .axiomInfo _ => throwError "owned axiom {constantName}"
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless value.isSome do throwError "owned body unavailable {constantName}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned kernel kind {constantName}"
      let some index := env.getModuleIdxFor? constantName | throwError "missing owner {constantName}"
      inventory := inventory.push (Json.mkObj [
        ("name", toJson constantName.toString), ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("kind", toJson (kind info)), ("is_unsafe", toJson info.isUnsafe),
        ("is_partial", toJson info.isPartial), ("value_available", toJson value.isSome)])
    let mut opaques : Array Json := #[]
    for constantName in allOwned.toList do
      let some info := env.find? constantName | throwError "missing dependency {constantName}"
      match info with
      | .axiomInfo _ => unless allowed.contains constantName do throwError "nonstandard axiom {constantName}"
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable {constantName}"
        opaques := opaques.push (Json.mkObj [
          ("name", toJson constantName.toString), ("value_available", toJson true),
          ("direct_constants", toJson ((typeValue info).toList.map Name.toString))])
      | _ => pure ()
    let mut rows : Array Json := #[]
    for root in owned do
      let some info := env.find? root | throwError "missing dependency root {root}"
      let isDefinition := match info with | .defnInfo _ => true | _ => false
      if sourceRoots.contains root && !isDefinition then throwError "not an emitted definition {root}"
      let all ← match reachable env [root] with
        | .ok names => pure names
        | .error error => throwError error
      let axioms ← collectAxioms root
      for constantName in axioms do unless allowed.contains constantName do throwError "nonstandard axiom {constantName} in {root}"
      rows := rows.push (Json.mkObj [
        ("root", toJson root.toString), ("is_definition", toJson isDefinition),
        ("direct_constants", toJson ((typeValue info).toList.map Name.toString)),
        ("reachable_constant_count", toJson all.size), ("axioms", toJson (axioms.toList.map Name.toString))])
    let report := Json.mkObj [
      ("status", toJson "strict-free-surface-primary-slope-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("source_roots", toJson (sourceRoots.map Name.toString)),
      ("guard_roots", toJson (guards.map Name.toString)), ("owned_modules", toJson modules),
      ("owned_declarations", Json.arr inventory), ("opaque_dependencies", Json.arr opaques),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (allOwned.toList.map Name.toString)),
      ("actual_import_modules", toJson (env.header.moduleNames.toList.map Name.toString |>.mergeSort (· ≤ ·))),
      ("physical_accuracy_reachability", Json.mkObj [
        ("root", toJson scalarRoot.toString), ("required_contacts", toJson (scalarContacts.map Name.toString))]),
      ("primary_slope_reachability", Json.mkObj [
        ("root", toJson strongRoot.toString), ("required_contacts", toJson (strongContacts.map Name.toString))])]
    if let some destination ← liftIO (IO.getEnv "NAVIER_FREE_SURFACE_PRIMARY_SLOPE_DEPENDENCY_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

#audit_free_surface_primary_slope

-- The exact inventory includes emitted and compiler-generated auxiliary names.
set_option linter.auxLemma false

/-- info: 'Aeneas.Std.core.result.Result.is_ok.match_1.congr_eq_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Aeneas.Std.core.result.Result.is_ok.match_1.congr_eq_1

/-- info: 'Aeneas.Std.core.result.Result.is_ok.match_1.congr_eq_2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Aeneas.Std.core.result.Result.is_ok.match_1.congr_eq_2

/-- info: 'Navier.FreeSurface.Observation.Accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Accuracy

/-- info: 'Navier.FreeSurface.Observation.Executed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed

/-- info: 'Navier.FreeSurface.Observation.Executed.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.below

/-- info: 'Navier.FreeSurface.Observation.Executed.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.below.casesOn

/-- info: 'Navier.FreeSurface.Observation.Executed.below.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.below.cons

/-- info: 'Navier.FreeSurface.Observation.Executed.below.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.below.nil

/-- info: 'Navier.FreeSurface.Observation.Executed.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.below.rec

/-- info: 'Navier.FreeSurface.Observation.Executed.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.brecOn

/-- info: 'Navier.FreeSurface.Observation.Executed.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.casesOn

/-- info: 'Navier.FreeSurface.Observation.Executed.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.cons

/-- info: 'Navier.FreeSurface.Observation.Executed.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.nil

/-- info: 'Navier.FreeSurface.Observation.Executed.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.rec

/-- info: 'Navier.FreeSurface.Observation.Executed.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Executed.recOn

/-- info: 'Navier.FreeSurface.Observation.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.History

/-- info: 'Navier.FreeSurface.Observation.Reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Reading

/-- info: 'Navier.FreeSurface.Observation.Request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.Request

/-- info: 'Navier.FreeSurface.Observation.accounting_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accounting_refusal

/-- info: 'Navier.FreeSurface.Observation.accounting_refusal.match_1_4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accounting_refusal.match_1_4

/-- info: 'Navier.FreeSurface.Observation.accuracy_inconclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accuracy_inconclusive

/-- info: 'Navier.FreeSurface.Observation.accuracy_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accuracy_outside

/-- info: 'Navier.FreeSurface.Observation.accuracy_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.accuracy_pass

/-- info: 'Navier.FreeSurface.Observation.advance_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.advance_success

/-- info: 'Navier.FreeSurface.Observation.advance_success.match_1_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.advance_success.match_1_7

/-- info: 'Navier.FreeSurface.Observation.executed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.executed_source

/-- info: 'Navier.FreeSurface.Observation.full_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.full_refusal

/-- info: 'Navier.FreeSurface.Observation.into_producer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.into_producer_exact

/-- info: 'Navier.FreeSurface.Observation.new_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.new_exact

/-- info: 'Navier.FreeSurface.Observation.producer_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.Observation.producer_refusal

/-- info: 'Navier.FreeSurface.ObservationAccumulation.Accumulation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.Accumulation

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.canonical0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.canonical0

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.canonical1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.canonical1

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.casesOn

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.first_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.first_jump

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.forcing

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.height_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.height_end

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.height_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.height_monotone

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.height_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.height_start

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.jump

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.kinematic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.kinematic

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.mk

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.phase0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.phase0

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.phase1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.phase1

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.rec

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.recOn

/-- info: 'Navier.FreeSurface.ObservationAccumulation.RecordMeaning.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.RecordMeaning.residual

/-- info: 'Navier.FreeSurface.ObservationAccumulation.heightMagnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.heightMagnitude

/-- info: 'Navier.FreeSurface.ObservationAccumulation.heightMagnitude.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.heightMagnitude.eq_1

/-- info: 'Navier.FreeSurface.ObservationAccumulation.phaseIncrement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.phaseIncrement

/-- info: 'Navier.FreeSurface.ObservationAccumulation.phaseIncrement.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.phaseIncrement.eq_1

/-- info: 'Navier.FreeSurface.ObservationAccumulation.record_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccumulation.record_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.Data' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.Data

/-- info: 'Navier.FreeSurface.ObservationAccuracy.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.History

/-- info: 'Navier.FreeSurface.ObservationAccuracy.Null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.Null

/-- info: 'Navier.FreeSurface.ObservationAccuracy.Null.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.Null.eq_1

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.casesOn

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.covered

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.missing

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.mk

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.physical

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.rec

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.recOn

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.root

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.state_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.state_exact

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.state_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.state_present

/-- info: 'Navier.FreeSurface.ObservationAccuracy.NumericCore.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.NumericCore.total

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.casesOn

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.covered

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.forcing

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.history

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.missing

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.mk

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.phases

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.physical

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.rec

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.recOn

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.request

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.residual

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.state

/-- info: 'Navier.FreeSurface.ObservationAccuracy.ReadingProjections.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.ReadingProjections.total

/-- info: 'Navier.FreeSurface.ObservationAccuracy.Request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.Request

/-- info: 'Navier.FreeSurface.ObservationAccuracy.component_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.component_projections

/-- info: 'Navier.FreeSurface.ObservationAccuracy.inconclusive_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.inconclusive_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.nonnull_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.nonnull_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.null_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.null_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.pass_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.pass_success

/-- info: 'Navier.FreeSurface.ObservationAccuracy.reading_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.reading_projections

/-- info: 'Navier.FreeSurface.ObservationAccuracy.state_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationAccuracy.state_projection

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddMeaning' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddMeaning

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddMeaning.match_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddMeaning.match_1

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddWordMeaning' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddWordMeaning

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddWordMeaning.eq_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddWordMeaning.eq_1

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddWordMeaning.eq_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddWordMeaning.eq_2

/-- info: 'Navier.FreeSurface.ObservationArithmetic.AddWordMeaning.match_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.AddWordMeaning.match_1

/-- info: 'Navier.FreeSurface.ObservationArithmetic.Error' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.Error

/-- info: 'Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning

/-- info: 'Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning.eq_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning.eq_1

/-- info: 'Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning.eq_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.MultiplyMeaning.eq_2

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_exact

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_total

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_word_spec

/-- info: 'Navier.FreeSurface.ObservationArithmetic.add_word_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.add_word_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.cast32_128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.cast32_128

/-- info: 'Navier.FreeSurface.ObservationArithmetic.cast64_128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.cast64_128

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceilQuotient' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceilQuotient

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceilQuotient.eq_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceilQuotient.eq_1

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceilQuotient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceilQuotient_bounds

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceilQuotient_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceilQuotient_le

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_total

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_value

/-- info: 'Navier.FreeSurface.ObservationArithmetic.ceil_div_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.ceil_div_zero

/-- info: 'Navier.FreeSurface.ObservationArithmetic.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.decode_spec

/-- info: 'Navier.FreeSurface.ObservationArithmetic.decode_spec.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.decode_spec.mvcgen_spec

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_exact

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_spec

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_spec.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_spec.mvcgen_spec

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.multiply_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.multiply_total

/-- info: 'Navier.FreeSurface.ObservationArithmetic.narrow_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.narrow_success

/-- info: 'Navier.FreeSurface.ObservationArithmetic.signed_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.signed_add_spec

/-- info: 'Navier.FreeSurface.ObservationArithmetic.signed_add_spec.mvcgen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationArithmetic.signed_add_spec.mvcgen_spec

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.below

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.below.casesOn

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.below.committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.below.committed

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.below.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.below.nil

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.below.rec

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.below.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.below.refused

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.brecOn

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.casesOn

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.committed

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.nil

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.rec

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.recOn

/-- info: 'Navier.FreeSurface.ObservationExecution.Transcript.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.Transcript.refused

/-- info: 'Navier.FreeSurface.ObservationExecution.advance_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.advance_refusal

/-- info: 'Navier.FreeSurface.ObservationExecution.advance_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.advance_replay

/-- info: 'Navier.FreeSurface.ObservationExecution.transcript_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.transcript_execution

/-- info: 'Navier.FreeSurface.ObservationExecution.transcript_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.transcript_shape

/-- info: 'Navier.FreeSurface.ObservationExecution.transcript_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationExecution.transcript_view

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.casesOn

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.completed

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.first_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.first_preserved

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.forcing

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.height_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.height_end

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.height_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.height_monotone

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.height_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.height_start

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.jump

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.kinematic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.kinematic

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.mk

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.phase0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.phase0

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.phase1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.phase1

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.rec

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.recOn

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.residual

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.shutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.shutter

/-- info: 'Navier.FreeSurface.ObservationHistory.Meaning.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.Meaning.start

/-- info: 'Navier.FreeSurface.ObservationHistory.cellAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.cellAt

/-- info: 'Navier.FreeSurface.ObservationHistory.cellAt.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.cellAt.eq_1

/-- info: 'Navier.FreeSurface.ObservationHistory.chargeSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.chargeSum

/-- info: 'Navier.FreeSurface.ObservationHistory.chargeSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.chargeSum.eq_1

/-- info: 'Navier.FreeSurface.ObservationHistory.executed_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.executed_meaning

/-- info: 'Navier.FreeSurface.ObservationHistory.first_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.first_jump

/-- info: 'Navier.FreeSurface.ObservationHistory.fresh_first_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.fresh_first_jump

/-- info: 'Navier.FreeSurface.ObservationHistory.fresh_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.fresh_meaning

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum.eq_1

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum.eq_2

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum.eq_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum.eq_def

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum.match_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum.match_1

/-- info: 'Navier.FreeSurface.ObservationHistory.phaseSum_eq_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.phaseSum_eq_fin

/-- info: 'Navier.FreeSurface.ObservationHistory.shutter_mass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationHistory.shutter_mass_sum

/-- info: 'Navier.FreeSurface.ObservationRegressions.accuracyData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.accuracyData

/-- info: 'Navier.FreeSurface.ObservationRegressions.component_identity_and_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.component_identity_and_nonzero

/-- info: 'Navier.FreeSurface.ObservationRegressions.cubicCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.cubicCharge

/-- info: 'Navier.FreeSurface.ObservationRegressions.equality_is_inconclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.equality_is_inconclusive

/-- info: 'Navier.FreeSurface.ObservationRegressions.initialHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.initialHistory

/-- info: 'Navier.FreeSurface.ObservationRegressions.initialHistory.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.initialHistory.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.initial_history_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.initial_history_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.lower

/-- info: 'Navier.FreeSurface.ObservationRegressions.malformed_wrapper_spends_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.malformed_wrapper_spends_one

/-- info: 'Navier.FreeSurface.ObservationRegressions.mixed_attempts_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.mixed_attempts_pass

/-- info: 'Navier.FreeSurface.ObservationRegressions.nullData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.nullData

/-- info: 'Navier.FreeSurface.ObservationRegressions.nullData.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.nullData.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.nullRequest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.nullRequest

/-- info: 'Navier.FreeSurface.ObservationRegressions.null_accuracy_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.null_accuracy_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.partial_accuracy_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.partial_accuracy_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.rectangle

/-- info: 'Navier.FreeSurface.ObservationRegressions.rectangle_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.rectangle_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.request

/-- info: 'Navier.FreeSurface.ObservationRegressions.request.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.request.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.singleMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.singleMass

/-- info: 'Navier.FreeSurface.ObservationRegressions.singleShutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.singleShutter

/-- info: 'Navier.FreeSurface.ObservationRegressions.singleShutter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.singleShutter.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.single_shutter_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.single_shutter_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.single_shutter_actual.match_1_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.single_shutter_actual.match_1_6

/-- info: 'Navier.FreeSurface.ObservationRegressions.unitParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.unitParameters

/-- info: 'Navier.FreeSurface.ObservationRegressions.unitParameters.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.unitParameters.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.unit_parameters_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.unit_parameters_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.unit_parameters_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.unit_parameters_admitted

/-- info: 'Navier.FreeSurface.ObservationRegressions.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.upper

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroAccumulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroAccumulation

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroCoverageMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroCoverageMass

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroCoverageShutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroCoverageShutter

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroCoverageShutter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroCoverageShutter.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroInitial

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroInitial.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroInitial.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroOwner

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroOwner.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroOwner.eq_1

/-- info: 'Navier.FreeSurface.ObservationRegressions.zeroPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zeroPacket

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_coverage_retains_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_coverage_retains_original

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_coverage_shutter_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_coverage_shutter_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_coverage_shutter_actual.match_1_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_coverage_shutter_actual.match_1_6

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_owner_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_owner_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_owner_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_owner_invariant

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_packet_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_packet_legal

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_receipt_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_receipt_shape

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_record_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_record_actual

/-- info: 'Navier.FreeSurface.ObservationRegressions.zero_wrapper_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationRegressions.zero_wrapper_actual

/-- info: 'Navier.FreeSurface.ObservationShutter.CellMass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.CellMass

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.casesOn

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.cell_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.cell_coverage

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.cells_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.cells_eq

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.coverage

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.covered

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.length_bound

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.length_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.length_eq

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.mk

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.original

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.positive_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.positive_length

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.positive_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.positive_mass

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.rec

/-- info: 'Navier.FreeSurface.ObservationShutter.Meaning.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Meaning.recOn

/-- info: 'Navier.FreeSurface.ObservationShutter.Shutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.Shutter

/-- info: 'Navier.FreeSurface.ObservationShutter.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.cell

/-- info: 'Navier.FreeSurface.ObservationShutter.cell.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.cell.eq_1

/-- info: 'Navier.FreeSurface.ObservationShutter.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coordinate

/-- info: 'Navier.FreeSurface.ObservationShutter.coordinate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coordinate.eq_1

/-- info: 'Navier.FreeSurface.ObservationShutter.coordinate_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coordinate_read

/-- info: 'Navier.FreeSurface.ObservationShutter.coveredWord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coveredWord

/-- info: 'Navier.FreeSurface.ObservationShutter.coveredWord.eq_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.coveredWord.eq_1

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum.eq_1

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum_le

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum_succ

/-- info: 'Navier.FreeSurface.ObservationShutter.massSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.massSum_zero

/-- info: 'Navier.FreeSurface.ObservationShutter.new_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.new_success

/-- info: 'Navier.FreeSurface.ObservationShutter.originalWord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.originalWord

/-- info: 'Navier.FreeSurface.ObservationShutter.originalWord.eq_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.originalWord.eq_1

/-- info: 'Navier.FreeSurface.ObservationShutter.rectangle_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationShutter.rectangle_success

/-- info: 'Navier.FreeSurface.ObservationStateRadius.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.History

/-- info: 'Navier.FreeSurface.ObservationStateRadius.NumericState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.NumericState

/-- info: 'Navier.FreeSurface.ObservationStateRadius.NumericState.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.NumericState.casesOn

/-- info: 'Navier.FreeSurface.ObservationStateRadius.NumericState.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.NumericState.mk

/-- info: 'Navier.FreeSurface.ObservationStateRadius.NumericState.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.NumericState.rec

/-- info: 'Navier.FreeSurface.ObservationStateRadius.NumericState.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.NumericState.recOn

/-- info: 'Navier.FreeSurface.ObservationStateRadius.NumericState.root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.NumericState.root_bound

/-- info: 'Navier.FreeSurface.ObservationStateRadius.NumericState.state_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.NumericState.state_exact

/-- info: 'Navier.FreeSurface.ObservationStateRadius.Selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.Selected

/-- info: 'Navier.FreeSurface.ObservationStateRadius.bind_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.bind_success

/-- info: 'Navier.FreeSurface.ObservationStateRadius.selected_initial_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.selected_initial_success

/-- info: 'Navier.FreeSurface.ObservationStateRadius.state_radius_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.ObservationStateRadius.state_radius_success

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Envelope

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.casesOn

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.covered

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.error

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.error_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.error_raw

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.history

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.missing

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.mk

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.original

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.premises

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.rec

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.recOn

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.reference

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.Projections.reference_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.Projections.reference_raw

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.StatePremises' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.StatePremises

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.missing_mass_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.missing_mass_success

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.projections

/-- info: 'Navier.FreeSurface.PrimarySlopeEnvelope.source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PrimarySlopeEnvelope.source_success

/-- info: 'Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceFiniteFootprint.Rectangle.mk.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.AccuracyEnclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.AccuracyEnclosure

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.after

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.before

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.mk

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.rec

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.InitialInterpretation.recOn

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.LoadInterpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.LoadInterpretation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.StateInitialInterpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.StateInitialInterpretation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.StateInitialInterpretation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.StateInitialInterpretation.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.StateInitialInterpretation.match_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.StateInitialInterpretation.match_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.StateLoadInterpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.StateLoadInterpretation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.admittedRectangle.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.ceil_real_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.ceil_real_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.cell_in_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.cell_in_global

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.charge_prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.charge_prefix_le

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.decoded_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.decoded_height_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.executed_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.executed_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.external_envelope_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.external_envelope_exists

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.external_state_envelope_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.external_state_envelope_exists

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.finite_density_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.finite_density_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.mismatch_prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.mismatch_prefix_le

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation.match_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.modelObservation.match_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.null_density_exposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.null_density_exposure

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.null_model_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.null_model_observation

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_components_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_components_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.numeric_state_radius_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.pass_strict_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.pass_strict_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.phaseReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.phaseReadout

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.phase_norm_le_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.phase_norm_le_l1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.eq_2

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.eq_3

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.match_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semanticObservable.match_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.semantic_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.semantic_row_bound

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.source_readout_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.source_readout_denotes

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.stateEnvelope_mono

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.state_mismatch_prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.state_mismatch_prefix_le

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_null_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_null_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_reading_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracy.transcript_reading_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_null_has_no_state_premise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_null_has_no_state_premise

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_partial_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.actual_partial_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.zero_coverage_has_positive_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationAccuracyRegressions.zero_coverage_has_positive_original_mass

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.admitted_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.admitted_coverage

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.admitted_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.admitted_mass

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.affine_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.affine_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_cell

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_coverage

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_integrable

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_nonzero_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_nonzero_cell

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.density_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.density_outside

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.heightHistory_cell_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.heightHistory_cell_Ico

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.sourceExposure_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.sourceExposure_coefficients

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.source_cell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.source_cell_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.weighted_cell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.weighted_cell_integral

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.weights

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.weights.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.weights.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_moment

/-- info: 'Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceObservationShutter.wholePeriod_null

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteEnclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteEnclosure

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteErrorBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteErrorBounds

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.casesOn

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.coverage

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.covered

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.covered_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.covered_cell

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.hit

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.inside

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.inj

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.noConfusion

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.nodes

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.original

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.original_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.original_cell

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.rec

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.recOn

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.FiniteSamples.time

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.ReferenceSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.ReferenceSolution

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.SampleField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.SampleField

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.SlopeEnclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.SlopeEnclosure

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.errorCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.errorCap

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.errorCap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.errorCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.executed_slope_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.executed_slope_envelope

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_error_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_error_bounds

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_errors_of_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_errors_of_enclosure

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_samples_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_samples_mass

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_weighted_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.finite_weighted_sum_le

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.physical_finite_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.physical_finite_errors

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_bound

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_derivative

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_error

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.primary_gradient_sub

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.referenceCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.referenceCap

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.referenceCap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.referenceCap.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.referenceSamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.referenceSamples

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE1.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE2

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retainedE2.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retained_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.retained_errors

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.sourceSamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.sourceSamples

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.transcript_primary_slope_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.transcript_primary_slope_envelope

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.transcript_primary_slope_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.transcript_primary_slope_errors

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.uniform_vector_physical_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.uniform_vector_physical_composition

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE1.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE2

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zeroFilledE2.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zero_filled_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelope.zero_filled_errors

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.actual_partial_strong_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.actual_partial_strong_errors

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.envelope

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.envelope_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.envelope_actual

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.oneSample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.oneSample

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.oppositeSlopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.oppositeSlopes

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.partial_mass_and_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.partial_mass_and_caps

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.physical_vector_discrepancy_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.physical_vector_discrepancy_once

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.signed_cancellation_is_not_strong_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.signed_cancellation_is_not_strong_null

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.sinePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.sinePhase

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.sinePhase.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.sinePhase.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.statePremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.statePremises

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.statePremises.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.statePremises.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.twoSamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.twoSamples

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.unitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.unitVector

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.unitVector.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.unitVector.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.unit_vector_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.unit_vector_norm

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.zeroSample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.zeroSample

/-- info: 'Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.zero_coverage_keeps_original_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimarySlopeEnvelopeRegressions.zero_coverage_keeps_original_target

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.accuracy_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.accuracy_compose

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.density_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.density_accuracy

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.heightScale_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.heightScale_ge_one

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.height_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.height_row_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.physicalHeight_error_le_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.physicalHeight_error_le_state

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.rectangle_mean_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.rectangle_mean_abs_le

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_x_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_x_row_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_y_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceObservationEnvelope.slope_y_null

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.observation.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceSpatialObservation.referenceSpatialExposure.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.InitialCore.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.InitialCore.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.Q44Phase.from_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.Q44Phase.from_words

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.Q44Phase.impl.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.Q44Phase.impl.words

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.charge

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.new' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.UpdateBudget.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.cancel

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.PreparedCell.commit

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.Producer.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.Producer.advance

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.commit.Producer.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.commit.Producer.prepare

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.candidate

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.Producer.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.chart_after' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.chart_after

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.height_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.height_range

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.evolution.q_numerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.evolution.q_numerators

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.install' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.install

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.prospective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.Ledger.prospective

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.ledger.replace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.ledger.replace

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Accumulation.record.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.accuracy_data.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.advance

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.advance.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.advance.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.completed

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.producer

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.shutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.shutter

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.impl.start

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.into_producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.into_producer

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial.eq_2

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.selected_initial.eq_3

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.slope_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.slope_envelope

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.slope_envelope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.slope_envelope.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.History.state_radius.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.covered_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.covered_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.history

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.impl.premises

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.missing_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.missing_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.original_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_error_q32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_reference_q32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.PrimarySlopeEnvelope.uniform_reference_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.accuracy_radius_q32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.accuracy_radius_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.covered_error_q32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.covered_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.history

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.impl.request

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.missing_error_q32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.missing_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.phase_numerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.phase_numerators

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.physical_error_q32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.physical_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_forcing_squared_q80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_forcing_squared_q80

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.source_residual_squared_q80

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Reading.state_error_q32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Reading.state_error_q32

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.lower_q16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.lower_q16

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.new.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.upper_q16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Rectangle.upper_q16

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.covered_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.covered_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.impl.cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.impl.cells

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.missing_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.missing_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.original_mass

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeErrorQ32.raw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeErrorQ32.raw

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeReferenceQ32.raw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.UniformVectorSlopeReferenceQ32.raw

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.add

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.add.eq_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.add.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.add_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.add_word

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.ceil_div.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.multiply' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.multiply

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.multiply.eq_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.multiply.eq_1

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.observation.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.observation.narrow

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.admit

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.amplitude

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.difference

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.header

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.reserved

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.packet.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.packet.word

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.beta_q48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.beta_q48

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.charge

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.coefficients_q48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.coefficients_q48

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Chart.swapped' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Chart.swapped

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.kappa_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.kappa_ratio

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.new

/-- info: 'NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.free_surface.profile.Parameters24.ratios

/-- info: 'NavierFreeSurfaceObservationSource.reference.NonZeroRegister.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.NonZeroRegister.new

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.compare

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.div_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.div_rem

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.div_round_ties_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.div_round_ties_even

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.divide_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.divide_word

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.from_limbs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.from_limbs

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.is_zero

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.mul_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.mul_word

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.overflowing_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.overflowing_add

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.shift_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.shift_in

/-- info: 'NavierFreeSurfaceObservationSource.reference.Register.subtract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.Register.subtract

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.add

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.advance

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.decode

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.encode

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.increment

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.multiply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.multiply

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.negate

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.norm_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.norm_squared

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.q_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.q_numerator

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.square

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.wide

/-- info: 'NavierFreeSurfaceObservationSource.reference.free_surface.within_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierFreeSurfaceObservationSource.reference.free_surface.within_q

end Navier.FreeSurface.PrimarySlopeEnvelopeAudit
