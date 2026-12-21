import Lean
import Navier.Semantics.FreeSurfaceWeightedCandidateRegressions

/-! Type/value closure audit for the receipt-derived weighted candidate checkpoint. -/

namespace Navier.Semantics.FreeSurfaceWeightedCandidateAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384

private def typeValue (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private partial def closure (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then closure env rest seen
    else match env.find? n with
      | none => .error s!"missing candidate dependency: {n}"
      | some c => closure env ((typeValue c).toList ++ rest) (seen.insert n)

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def edges (n : Name) (c : ConstantInfo) : Json := Json.mkObj [
  ("name", toJson n.toString), ("kind", toJson (declarationKind c)),
  ("is_unsafe", toJson c.isUnsafe), ("is_partial", toJson c.isPartial),
  ("value_available", toJson (c.value? (allowOpaque := true)).isSome),
  ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
  ("value_constants", toJson (match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet.toList.map Name.toString
    | none => []))]

elab "#audit_free_surface_weighted_candidate" : command => do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeightedCandidateComparison",
    "Navier.Semantics.FreeSurfaceWeightedCandidateHistory",
    "Navier.Semantics.FreeSurfaceWeightedCandidateObservation",
    "Navier.Semantics.FreeSurfaceWeightedCandidateRegressions"]
  let owned := env.constants.toList.filterMap fun (n, _) => do
    let index ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
  unless !owned.isEmpty do throwError "empty candidate inventory"
  for moduleName in modules do
    unless owned.any (fun n => match env.getModuleIdxFor? n with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "candidate module absent: {moduleName}"
  let dependencies ← match closure env owned with
    | .ok names => pure names
    | .error error => throwError error
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut axioms : List String := []
  let mut opaques : Array Json := #[]
  let mut graph : Array Json := #[]
  for n in dependencies.toList do
    let some c := env.find? n | throwError "candidate dependency disappeared: {n}"
    if c.isUnsafe || c.isPartial then throwError "unsafe or partial candidate dependency: {n}"
    graph := graph.push (edges n c)
    match c with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "unapproved candidate axiom: {n}"
      axioms := n.toString :: axioms
    | .opaqueInfo _ =>
      let some body := c.value? (allowOpaque := true) | throwError "unavailable opaque candidate body: {n}"
      opaques := opaques.push (Json.mkObj [
        ("name", toJson n.toString), ("body_constants", toJson (body.getUsedConstantsAsSet.toList.map Name.toString))])
    | _ => pure ()
  let contacts : List Name := [
    ``FreeSurfaceWeightedCandidateComparison.cell_completion_comparison,
    ``FreeSurfaceWeightedCandidateComparison.kinematicEnergy_le_square,
    ``FreeSurfaceWeightedCandidateHistory.solution_compatible,
    ``FreeSurfaceWeightedCandidateHistory.prefix_integral_pre_bound,
    ``FreeSurfaceWeightedCandidateHistory.receiptState_error_tail,
    ``FreeSurfaceWeightedCandidateHistory.receipt_initial_error_tail,
    ``FreeSurfaceWeightedCandidateHistory.assembled_error_truncation,
    ``FreeSurfaceWeightedCandidateHistory.completionState_error_sq,
    ``FreeSurfaceWeightedCandidateObservation.completion_fixedHit_E1,
    ``FreeSurfaceWeightedCandidateObservation.completion_fixedHit_E2,
    ``FreeSurfaceWeightedCandidateRegressions.retained_zero_initial_tail_nonzero,
    ``FreeSurfaceWeightedCandidateRegressions.zero_residual_matched_sharp,
    ``FreeSurfaceWeightedCandidateRegressions.actual_separate_kinematic_charge,
    ``FreeSurfaceWeightedCandidateRegressions.chart_switch_preserves_instantaneous_height,
    ``FreeSurfaceWeightedCandidateRegressions.actual_chart_jump_cannot_be_omitted,
    ``FreeSurfaceWeightedCandidateRegressions.partial_original_mass_nonzero,
    ``FreeSurfaceWeightedCandidateRegressions.coincident_same_event_side,
    ``FreeSurfaceWeightedCandidateRegressions.reversed_comparison,
    ``FreeSurfaceWeightedCandidateRegressions.late_physical_work_not_prorated]
  for n in contacts do
    unless dependencies.contains n do throwError "missing candidate contact: {n}"
  let terminal := ``FreeSurfaceWeightedCandidateObservation.completion_two_time_slope
  let terminalClosure ← match closure env [terminal] with
    | .ok names => pure names
    | .error error => throwError error
  let physicalContacts : List Name := [
    ``FreeSurfacePhysical.Positive,
    ``Navier.FreeSurface.Success.Executed,
    ``FreeSurfaceSourcePrefix.ExecutionView,
    ``FreeSurfaceWeightedCandidateHistory.ReceiptHistory,
    ``FreeSurfaceWeightedEvolution.physical_equation,
    ``FreeSurfaceWeightedEvolution.physical_trace_ae,
    ``FreeSurfaceModalCandidateComparison.reference_subtraction,
    ``FreeSurfaceModalCandidateComparison.cell_comparison,
    ``FreeSurfaceSourcePolynomialResidualTime.source_affine_completion_integral,
    ``FreeSurfaceSourcePolynomialResidualTime.source_kinematic_square_integral,
    ``FreeSurfaceSourcePolynomialResidual.represents_density,
    ``FreeSurfaceModalCandidatePrefix.adjacent_join,
    ``FreeSurfaceWeightedCandidateHistory.Accounting.squaredBound_summable,
    ``FreeSurfaceWeightedCandidateHistory.assemble,
    ``FreeSurfaceWeightedTemporal.slope_increment_le,
    ``FreeSurfaceWeightedEnergy.dissipation_series,
    ``FreeSurfaceWeightedPointSlope.pointSlope_hasSum]
  for n in physicalContacts do
    unless terminalClosure.contains n do throwError "candidate terminal bypasses: {n}"
  let observationTerminal := ``FreeSurfaceWeightedCandidateObservation.completion_fixedHit_E1
  let observationClosure ← match closure env [observationTerminal] with
    | .ok names => pure names
    | .error error => throwError error
  for n in [terminal, ``FreeSurfaceWeightedObservation.E1_le_cap,
    ``FreeSurfaceWeightedObservationMeasure.Observation.mass] do
    unless observationClosure.contains n do throwError "candidate fixed-hit terminal bypasses: {n}"
  let mut rows : Array Json := #[]
  for n in owned do
    let some c := env.find? n | throwError "owned candidate declaration absent: {n}"
    let statement ← liftTermElabM <| withOptions (fun options =>
      ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
      (Meta.ppExpr c.type)
    rows := rows.push (Json.mkObj [
      ("name", toJson n.toString), ("kind", toJson (declarationKind c)),
      ("statement", toJson statement.pretty),
      ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
      ("value_constants", toJson (match c.value? (allowOpaque := true) with
        | some body => body.getUsedConstantsAsSet.toList.map Name.toString
        | none => []))])
  let counts := modules.map fun moduleName => Json.mkObj [
    ("module", toJson moduleName), ("declarations", toJson ((owned.filter fun n =>
      match env.getModuleIdxFor? n with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false).length))]
  let report := Json.mkObj [
    ("status", toJson "pass"), ("modules", toJson modules), ("module_counts", toJson counts),
    ("owned_count", toJson owned.length), ("owned", Json.arr rows),
    ("axioms", toJson axioms), ("opaque_bodies", Json.arr opaques),
    ("dependencies", toJson (dependencies.toList.map Name.toString)), ("dependency_edges", Json.arr graph),
    ("terminal", toJson terminal.toString), ("terminal_dependencies", toJson (terminalClosure.toList.map Name.toString)),
    ("physical_contacts", toJson (physicalContacts.map Name.toString)), ("contacts", toJson (contacts.map Name.toString)),
    ("observation_terminal", toJson observationTerminal.toString),
    ("observation_dependencies", toJson (observationClosure.toList.map Name.toString)),
    ("boundary", toJson "Actual executed receipt families at one positive physical point and common finite coverage. Independent countable initial, residual, load mismatch, kinematic and jump obligations. Full-space completion and separate evaluated kinematic square. Explicit finite R>=1, actual exact-solution work/dissipation, fixed hits and original mass. No moving-hit geometry, nonlinear optical theorem, or native evaluator certification.")]
  if let some path ← liftIO (IO.getEnv "NAVIER_WEIGHTED_CANDIDATE_AUDIT") then
    unless path.startsWith "/Volumes/helio/" do throwError "candidate audit output must be on Helio"
    liftIO <| IO.FS.writeFile path report.pretty

#audit_free_surface_weighted_candidate

end Navier.Semantics.FreeSurfaceWeightedCandidateAudit
