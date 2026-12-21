import Lean
import Navier.FreeSurface.ResidualCompletionRegressions

/-! Owned declarations and complete type/value/kernel closure audit. The auditor has no semantic authority. -/

namespace Navier.FreeSurface.ResidualCompletionAudit

open Lean Elab Command

set_option maxHeartbeats 10000000

private def references (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private def closure (edges : ConstantInfo → NameSet) (env : Environment) (fuel : Nat) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    match fuel with
    | 0 => .error "completion dependency audit exhausted its finite traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure edges env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing completion dependency: {n}"
        | some c => closure edges env fuel ((edges c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_completion" : command

elab_rules : command
  | `(#audit_residual_completion) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualCompletion", "Navier.FreeSurface.ResidualCompletionIntegral", "Navier.FreeSurface.ResidualCompletionRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty completion source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing completion source module: {moduleName}"
    let dependencies ← match closure references env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let kernel ← match closure ConstantInfo.getUsedConstantsAsSet env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    for n in dependencies.toList do
      unless kernel.contains n do throwError "kernel inventory omitted explicit type/value dependency: {n}"
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for n in kernel.toList do
      let some c := env.find? n | throwError "missing kernel dependency: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial kernel dependency: {n}"
      if let .axiomInfo _ := c then
        unless allowed.contains n do throwError "unapproved kernel axiom: {n}"
    let mut axioms : List String := []
    let mut opaqueBodies : List String := []
    let mut rows : Array Json := #[]
    for n in dependencies.toList do
      let some c := env.find? n | throwError "completion dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial completion dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved finish axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable completion dependency body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
      | _ => pure ()
    for n in owned do
      let some c := env.find? n | throwError "completion declaration disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial owned semantic declaration: {n}"
      if let .axiomInfo _ := c then throwError "owned semantic axiom: {n}"
      match c with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {n}"
      | _ => pure ()
      let actualAxioms ← collectAxioms n
      for axiomName in actualAxioms do
        unless allowed.contains axiomName do throwError "unapproved collected kernel axiom in {n}: {axiomName}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      rows := rows.push (Json.mkObj [
        ("name", toJson n.toString), ("statement", toJson statement.pretty),
        ("kernel_axioms", toJson (actualAxioms.toList.map Name.toString)),
        ("value_available", toJson (c.value? (allowOpaque := true)).isSome),
        ("kernel_constants", toJson (c.getUsedConstantsAsSet.toList.map Name.toString)),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match c.value? (allowOpaque := true) with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let contacts := ([
      "Navier.FreeSurface.ResidualCompletion.native",
      "Navier.FreeSurface.ResidualCompletion.slab",
      "Navier.FreeSurface.ResidualCompletion.success_path_iff",
      "Navier.FreeSurface.ResidualCompletion.refusal_path_iff",
      "Navier.FreeSurface.ResidualCompletion.successful_source_calls",
      "Navier.FreeSurface.ResidualCompletion.check_success",
      "Navier.FreeSurface.ResidualCompletion.check_total",
      "Navier.FreeSurface.ResidualCompletion.check_spec",
      "Navier.FreeSurface.ResidualCompletion.finish_kinematic_call",
      "Navier.FreeSurface.ResidualCompletion.phase_native_calls",
      "Navier.FreeSurface.ResidualCompletion.check_rational_results",
      "Navier.FreeSurface.ResidualCompletion.zero_mode_refusal",
      "Navier.FreeSurface.ResidualCompletion.admission_refusal",
      "Navier.FreeSurface.ResidualCompletion.first_phase_refusal",
      "Navier.FreeSurface.ResidualCompletion.second_phase_refusal",
      "Navier.FreeSurface.ResidualCompletion.final_refusal",
      "Navier.FreeSurface.ResidualCompletionIntegral.auxiliaryRat",
      "Navier.FreeSurface.ResidualCompletionIntegral.auxiliaryPolynomial",
      "Navier.FreeSurface.ResidualCompletionIntegral.phase_rational_density_endpoint",
      "Navier.FreeSurface.ResidualCompletionIntegral.pair_integral_normalized",
      "Navier.FreeSurface.ResidualCompletionIntegral.square_integral_normalized",
      "Navier.FreeSurface.ResidualCompletionIntegral.integrated_center_denotes",
      "Navier.FreeSurface.ResidualCompletionIntegral.correction_denotes",
      "Navier.FreeSurface.ResidualCompletionIntegral.source_kinematic_integral_success",
      "Navier.FreeSurface.ResidualCompletionIntegral.source_kinematic_square_success",
      "Navier.FreeSurface.ResidualCompletionIntegral.existing_completion_upper_expression",
      "Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate",
      "Navier.FreeSurface.ResidualCompletionIntegral.check_completion_source_spec",
      "Navier.FreeSurface.ResidualCompletionRegressions.zero_mode_source",
      "Navier.FreeSurface.ResidualCompletionRegressions.zero_mode_precedes_invalid_cached_parameters",
      "Navier.FreeSurface.ResidualCompletionRegressions.minimum_mode_source",
      "Navier.FreeSurface.ResidualCompletionRegressions.mixed_mode_square",
      "Navier.FreeSurface.ResidualCompletionRegressions.every_nonzero_signed_mode_is_eligible",
      "Navier.FreeSurface.ResidualCompletionRegressions.signed_frequency_coordinates",
      "Navier.FreeSurface.ResidualCompletionRegressions.public_outer_totality",
      "Navier.FreeSurface.ResidualCompletionRegressions.both_phases_and_original_inputs",
      "Navier.FreeSurface.ResidualCompletionRegressions.successful_negative_center",
      "Navier.FreeSurface.ResidualCompletionRegressions.successful_zero_canonicalization",
      "Navier.FreeSurface.ResidualCompletionRegressions.raw_negative_center_control",
      "Navier.FreeSurface.ResidualCompletionRegressions.conditional_first_phase_precedes_second",
      "Navier.FreeSurface.ResidualCompletionRegressions.conditional_earlier_momentum_refusal_before_cancellation",
      "Navier.FreeSurface.ResidualCompletionRegressions.physical_time_once",
      "Navier.FreeSurface.ResidualCompletionRegressions.public_kinematic_unscaled",
      "Navier.FreeSurface.ResidualPhase.phase_source_success",
      "Navier.FreeSurface.ResidualDensity.density_source_success",
      "Navier.FreeSurface.ResidualDensity.auxiliary_curvature_source_success",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.source_affine_completion_integral",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.source_kinematic_square_integral",
      "Navier.Semantics.FreeSurfaceWeightedCandidateComparison.completionUpper",
      "Navier.Semantics.FreeSurfaceWeightedCandidateComparison.residualEnergy_le_completion",
      "NavierFreeSurfaceResidualSource.free_surface.residual.check_completion",
      "NavierFreeSurfaceResidualSource.free_surface.residual.mode_square",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.new",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.curvature",
      "NavierFreeSurfaceResidualSource.free_surface.residual.phase_data",
      "NavierFreeSurfaceResidualSource.free_surface.residual.finish_completion",
      "NavierFreeSurfaceResidualSource.free_surface.residual.kinematic",
      "NavierFreeSurfaceResidualSource.free_surface.residual.NonnegativeRational.new"
      ] : List String).map String.toName
    for n in contacts do
      unless dependencies.contains n do throwError "missing completion source contact: {n}"
    let terminals : List (String × List String) := [
      ("Navier.FreeSurface.ResidualCompletion.check_total", [
        "Navier.FreeSurface.ResidualContext.mode_square_spec",
        "Navier.FreeSurface.ResidualContext.context_new_total",
        "Navier.FreeSurface.ResidualDensity.curvature_spec",
        "Navier.FreeSurface.ResidualPhase.phase_total",
        "Navier.FreeSurface.ResidualFinish.finish_total"]),
      ("Navier.FreeSurface.ResidualCompletion.check_success", [
        "Navier.FreeSurface.ResidualCompletion.successful_source_calls",
        "Navier.FreeSurface.ResidualContext.mode_square_success",
        "Navier.FreeSurface.ResidualContext.context_new_meaning",
        "Navier.FreeSurface.ResidualFinish.finish_success"]),
      ("Navier.FreeSurface.ResidualCompletion.check_rational_results", [
        "Navier.FreeSurface.ResidualCompletion.check_success",
        "Navier.FreeSurface.ResidualFinish.SuccessFacts",
        "Navier.FreeSurface.ResidualRational.ZeroNormalized"]),
      ("Navier.FreeSurface.ResidualCompletionIntegral.integrated_center_denotes", [
        "Navier.FreeSurface.ResidualFinish.integrated_center_normalized",
        "Navier.FreeSurface.ResidualMomentIntegral.phase_inner"]),
      ("Navier.FreeSurface.ResidualCompletionIntegral.source_kinematic_integral_success", [
        "Navier.FreeSurface.ResidualCompletion.phase_native_calls",
        "Navier.FreeSurface.ResidualCompletion.finish_kinematic_call",
        "Navier.FreeSurface.ResidualKinematicIntegral.source_kinematic_integral_success"]),
      ("Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate", [
        "Navier.FreeSurface.ResidualCompletion.check_success",
        "Navier.FreeSurface.ResidualPhase.phase_source_success",
        "Navier.FreeSurface.ResidualDensity.density_source_success",
        "Navier.FreeSurface.ResidualDensity.auxiliary_curvature_source_success",
        "Navier.FreeSurface.ResidualFinish.integrated_center_normalized",
        "Navier.FreeSurface.ResidualFinish.correction_normalized",
        "Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.source_affine_completion_integral",
        "Navier.Semantics.FreeSurfaceWeightedCandidateComparison.residualEnergy_le_completion",
        "Navier.FreeSurface.ResidualCompletionIntegral.source_kinematic_integral_success"]),
      ("Navier.FreeSurface.ResidualCompletionIntegral.check_completion_source_spec", [
        "Navier.FreeSurface.ResidualCompletion.check_total",
        "Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate",
        "Navier.FreeSurface.ResidualCompletion.refusal_path_iff"]),
      ("Navier.FreeSurface.ResidualCompletionRegressions.zero_mode_precedes_invalid_cached_parameters", [
        "Navier.FreeSurface.ResidualCompletion.zero_mode_refusal",
        "Navier.FreeSurface.ResidualContext.context_new_admission_refusal"]),
      ("Navier.FreeSurface.ResidualCompletionRegressions.conditional_earlier_momentum_refusal_before_cancellation", [
        "Navier.FreeSurface.ResidualCompletion.final_refusal",
        "Navier.FreeSurface.ResidualFinishRegressions.doubled_refusal_preserved"])]
    let mut terminalRows : Array Json := #[]
    for (terminal, needed) in terminals do
      let terminalClosure ← match closure references env 6000000 [terminal.toName] with
        | .ok names => pure names
        | .error error => throwError error
      for target in needed do
        unless terminalClosure.contains target.toName do throwError "missing terminal proof contact: {terminal} -> {target}"
      terminalRows := terminalRows.push (Json.mkObj [
        ("terminal", toJson terminal), ("closure_count", toJson terminalClosure.size),
        ("required_proof_contacts", toJson needed)])
    let mut graph : Array Json := #[]
    for n in kernel.toList do
      let some c := env.find? n | throwError "graph node disappeared: {n}"
      graph := graph.push (Json.mkObj [
        ("name", toJson n.toString),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match c.value? (allowOpaque := true) with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => [])),
        ("kernel_constants", toJson (c.getUsedConstantsAsSet.toList.map Name.toString))])
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned", Json.arr rows),
      ("closure_count", toJson dependencies.size),
      ("kernel_closure_count", toJson kernel.size),
      ("kernel_dependencies", toJson (kernel.toList.map Name.toString)),
      ("complete_graph", Json.arr graph), ("terminals", Json.arr terminalRows),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueBodies),
      ("contacts", toJson (contacts.map Name.toString)),
      ("scope", toJson "Actual finite public check_completion unconditional outer totality, exact original receipt/mode/auxiliary custody, ordered checked refusal, nonnegative ratios with positive denominators and canonical zero, source-derived physical full-space squared temporal momentum dual-norm bounds, exact equality with existing completionUpper, and separate unscaled kinematic square/integral. No caller ContextMeaning, fit, selected-sample, endpoint-meaning or residual-representation oracle; no countable tails, nonlinear-fluid or output-error lower bound. Auditor implementation is outside semantic roots; independent provider qualification is separate.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_COMPLETION_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "moment audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_completion

end Navier.FreeSurface.ResidualCompletionAudit
