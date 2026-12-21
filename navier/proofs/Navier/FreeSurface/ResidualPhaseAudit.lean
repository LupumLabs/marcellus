import Lean
import Navier.FreeSurface.ResidualPhaseRegressions

/-! Owned declaration, type/value/kernel, axiom, opaque-body and source-contact audit of source phase assembly. Auditor implementation has no semantic authority. -/

namespace Navier.FreeSurface.ResidualPhaseAudit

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
    | 0 => .error "phase dependency audit exhausted its finite traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure edges env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing phase dependency: {n}"
        | some c => closure edges env fuel ((edges c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_phase" : command

elab_rules : command
  | `(#audit_residual_phase) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualPhase", "Navier.FreeSurface.ResidualPhaseRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty phase source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing phase source module: {moduleName}"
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
      let some c := env.find? n | throwError "phase dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial phase dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved phase axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable phase dependency body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
      | _ => pure ()
    let contacts := ([
      "Navier.FreeSurface.ResidualPhase.forceWord",
      "Navier.FreeSurface.ResidualPhase.etaWord",
      "Navier.FreeSurface.ResidualPhase.auxiliaryWords",
      "Navier.FreeSurface.ResidualPhase.checked_signed_spec",
      "Navier.FreeSurface.ResidualPhase.checked_signed_source_success",
      "Navier.FreeSurface.ResidualPhase.success_path_iff",
      "Navier.FreeSurface.ResidualPhase.refusal_path_iff",
      "Navier.FreeSurface.ResidualPhase.phase_total",
      "Navier.FreeSurface.ResidualPhase.phase_zero_total",
      "Navier.FreeSurface.ResidualPhase.phase_one_total",
      "Navier.FreeSurface.ResidualPhase.phase_refusal",
      "Navier.FreeSurface.ResidualPhase.PhaseCalls",
      "Navier.FreeSurface.ResidualPhase.phase_calls",
      "Navier.FreeSurface.ResidualPhase.PhaseSourceFacts",
      "Navier.FreeSurface.ResidualPhase.phase_source_success",
      "Navier.FreeSurface.ResidualPhase.RawSuccessFacts",
      "Navier.FreeSurface.ResidualPhase.phase_success",
      "Navier.FreeSurface.ResidualPhase.PhaseReply",
      "Navier.FreeSurface.ResidualPhase.phase_spec",
      "Navier.FreeSurface.ResidualPhase.AllowedRefusal",
      "Navier.FreeSurface.ResidualPhase.phase_refusal_stages",
      "Navier.FreeSurface.ResidualPhase.stored_degree",
      "Navier.FreeSurface.ResidualPhaseRegressions.second_phase_slope_words",
      "Navier.FreeSurface.ResidualPhaseRegressions.second_phase_intercept_words",
      "Navier.FreeSurface.ResidualPhaseRegressions.nonzero_second_phase_auxiliary_source",
      "Navier.FreeSurface.ResidualPhaseRegressions.phase_one_keeps_nonzero_auxiliary_source",
      "Navier.FreeSurface.ResidualPhaseRegressions.invalid_phase_two_outer_failure_source",
      "Navier.FreeSurface.ResidualPhaseRegressions.temporal_end_is_not_slope_source",
      "Navier.FreeSurface.ResidualPhaseRegressions.rate_capacity_source",
      "Navier.FreeSurface.ResidualPhaseRegressions.rate_capacity_before_target_source",
      "Navier.FreeSurface.ResidualPhaseRegressions.poor_auxiliary_retains_defect_source",
      "NavierFreeSurfaceResidualSource.free_surface.residual.phase_data",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.endpoint",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.density",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.curvature",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Polynomial.auxiliary",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Polynomial.zero",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Polynomial.add_scaled",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Polynomial.subtract",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.subtract",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale_word",
      "NavierFreeSurfaceResidualSource.free_surface.residual.checked",
      "NavierFreeSurfaceSource.free_surface.Q44Phase.impl.words",
      "NavierFreeSurfaceResidualSource.free_surface.CellReconstruction.impl.force_start",
      "NavierFreeSurfaceResidualSource.free_surface.CellReconstruction.impl.force_end",
      "NavierFreeSurfaceResidualSource.free_surface.CellReconstruction.impl.eta_start",
      "NavierFreeSurfaceResidualSource.free_surface.CellReconstruction.impl.eta_end",
      "Navier.FreeSurface.ResidualContext.context_new_meaning",
      "Navier.FreeSurface.ResidualContext.endpoint_spec",
      "Navier.FreeSurface.ResidualContext.endpoint_success",
      "Navier.FreeSurface.ResidualContext.endpoint_source_success",
      "Navier.FreeSurface.ResidualDensity.density_spec",
      "Navier.FreeSurface.ResidualDensity.curvature_spec",
      "Navier.FreeSurface.ResidualDensity.density_source_success",
      "Navier.FreeSurface.ResidualDensity.auxiliary_curvature_source_success",
      "Navier.FreeSurface.ResidualDensity.native_rate_source_success",
      "Navier.FreeSurface.ResidualDensity.alpha_rational",
      "Navier.FreeSurface.ResidualPolynomial.auxiliary_spec",
      "Navier.FreeSurface.ResidualPolynomial.auxiliary_rational_spec",
      "Navier.FreeSurface.ResidualPolynomial.auxiliary_rational_degree",
      "Navier.FreeSurface.ResidualPolynomial.add_scaled_spec",
      "Navier.FreeSurface.ResidualPolynomial.add_scaled_rational_success",
      "Navier.FreeSurface.ResidualPolynomial.subtract_rational_success",
      "Navier.FreeSurface.ResidualPolynomial.subtract_success_contract",
      "Navier.FreeSurface.ResidualPolynomial.rational_coefficient",
      "Navier.FreeSurface.ResidualPolynomial.primitive_spec",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.densityRat",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeEndpoint",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.targetEndpoint",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.nativeRate",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.curvatureRat",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.chartRat",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.massRat",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.alphaRat",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.depthSquareRat",
      "Navier.FreeSurface.ResidualArithmetic.signed_subtract_spec",
      "Navier.FreeSurface.ResidualArithmetic.signed_scale_word_spec",
      "Navier.FreeSurface.ResidualPolynomialRegressions.high_double_capacity"
      ] : List String).map String.toName
    for n in contacts do
      unless dependencies.contains n do throwError "missing phase source contact: {n}"
    let terminals : List (String × List String) := [
      ("Navier.FreeSurface.ResidualPhase.phase_total", [
        "NavierFreeSurfaceResidualSource.free_surface.residual.phase_data",
        "Navier.FreeSurface.ResidualContext.endpoint_spec",
        "Navier.FreeSurface.ResidualDensity.density_spec",
        "Navier.FreeSurface.ResidualDensity.curvature_spec",
        "Navier.FreeSurface.ResidualPolynomial.auxiliary_spec",
        "Navier.FreeSurface.ResidualPolynomial.add_scaled_spec"]),
      ("Navier.FreeSurface.ResidualPhase.phase_success", [
        "Navier.FreeSurface.ResidualPhase.phase_calls",
        "Navier.FreeSurface.ResidualContext.endpoint_success",
        "Navier.FreeSurface.ResidualDensity.density_success",
        "Navier.FreeSurface.ResidualDensity.curvature_success",
        "Navier.FreeSurface.ResidualPolynomial.subtract_rational_success",
        "Navier.FreeSurface.ResidualPolynomial.add_scaled_rational_success"]),
      ("Navier.FreeSurface.ResidualPhase.phase_source_success", [
        "Navier.FreeSurface.ResidualPhase.phase_calls",
        "Navier.FreeSurface.ResidualContext.context_new_meaning",
        "Navier.FreeSurface.ResidualContext.endpoint_source_success",
        "Navier.FreeSurface.ResidualDensity.density_source_success",
        "Navier.FreeSurface.ResidualDensity.auxiliary_curvature_source_success",
        "Navier.FreeSurface.ResidualDensity.native_rate_source_success",
        "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.densityRat"]),
      ("Navier.FreeSurface.ResidualPhase.phase_refusal_stages", [
        "Navier.FreeSurface.ResidualPhase.refusal_path_iff",
        "Navier.FreeSurface.ResidualContext.endpoint_spec",
        "Navier.FreeSurface.ResidualDensity.curvature_spec",
        "Navier.FreeSurface.ResidualDensity.density_spec",
        "Navier.FreeSurface.ResidualPolynomial.add_scaled_spec"]),
      ("Navier.FreeSurface.ResidualPhaseRegressions.invalid_phase_two_outer_failure_source", [
        "NavierFreeSurfaceResidualSource.free_surface.residual.phase_data",
        "Aeneas.Std.Array.index_usize"]),
      ("Navier.FreeSurface.ResidualPhaseRegressions.rate_capacity_before_target_source", [
        "Navier.FreeSurface.ResidualPhase.refusal_path_iff",
        "Navier.FreeSurface.ResidualPhaseRegressions.rate_capacity_source",
        "Navier.FreeSurface.ResidualPolynomialRegressions.high_double_capacity",
        "Navier.FreeSurface.ResidualArithmetic.signed_scale_word_spec"]),
      ("Navier.FreeSurface.ResidualPhaseRegressions.poor_auxiliary_retains_defect_source", [
        "Navier.FreeSurface.ResidualPhase.phase_source_success",
        "Navier.FreeSurface.ResidualDensity.alpha_rational",
        "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.curvatureRat"]),
      ("Navier.FreeSurface.ResidualPhaseRegressions.phase_one_keeps_nonzero_auxiliary_source", [
        "Navier.FreeSurface.ResidualPhase.phase_success",
        "Navier.FreeSurface.ResidualPolynomial.auxiliary_spec",
        "NavierFreeSurfaceResidualSource.free_surface.residual.Polynomial.auxiliary"])]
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
    for n in owned do
      let some c := env.find? n | throwError "phase declaration disappeared: {n}"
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
      ("scope", toJson "Actual phase_data for explicit valid phase0/1: unconditional outer totality, exact first ordinary checked refusal with mutated-state custody and the four capacity stages; full twelve-coefficient raw endpoint/rate/density/auxiliary/curvature/defect identities; physical densityRat and alpha-curvature identities derived only from actual Context.new, mode identity and source calls. Source controls distinguish actual finite auxiliary/invalid-index/rate operations from conditional whole-phase success/prefix claims. No independent continuum-tail, universal numeric-success, whole evaluator, native or runtime authority. Auditor implementation is outside semantic roots; provider and independent Phase qualification remain separate.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_PHASE_AUDIT") then
      unless path.startsWith "/Volumes/helio/" || path.startsWith "/private/tmp/" do
        throwError "phase audit output must use the authorized private storage roots"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_phase

end Navier.FreeSurface.ResidualPhaseAudit
