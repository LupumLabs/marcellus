import Lean
import Navier.Semantics.FreeSurfaceWeightedTemporalPulseRegressions

/-! Type/value closure audit for the physical finite-cutoff temporal checkpoint.
The elaboration-time auditor is separate from the semantic declarations it inventories. -/

namespace Navier.Semantics.FreeSurfaceWeightedTemporalAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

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
      | none => .error s!"missing temporal dependency: {n}"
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

syntax "#audit_free_surface_temporal" : command

elab_rules : command
  | `(#audit_free_surface_temporal) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfaceModeTemporalBounds",
      "Navier.Semantics.FreeSurfaceWeightedTemporalLattice",
      "Navier.Semantics.FreeSurfaceWeightedTemporal",
      "Navier.Semantics.FreeSurfaceWeightedTemporalObservation",
      "Navier.Semantics.FreeSurfaceWeightedTemporalRegressions",
      "Navier.Semantics.FreeSurfaceWeightedTemporalPulseRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty physical temporal inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "temporal module absent: {moduleName}"
    let dependencies ← match closure env owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueNames : List String := []
    for n in dependencies.toList do
      let some c := env.find? n | throwError "temporal dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial temporal dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved temporal axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable opaque temporal body: {n}"
        opaqueNames := n.toString :: opaqueNames
      | _ => pure ()
    let contacts : List Name := [
      ``FreeSurfaceModeTemporalBounds.normalTrace_sq_le_kinetic,
      ``FreeSurfaceModeTemporalBounds.normalVelocityTrace_sq_le_form,
      ``FreeSurfaceWeightedTemporalLattice.finite_tail_le,
      ``FreeSurfaceWeightedTemporalLattice.headSquare_le,
      ``FreeSurfaceWeightedTemporal.slope_increment_le,
      ``FreeSurfaceWeightedTemporal.intervalDissipation_le_energyBudget,
      ``FreeSurfaceWeightedTemporal.slope_increment_le_enclosure,
      ``FreeSurfaceWeightedTemporalObservation.fixedHit_E1,
      ``FreeSurfaceWeightedTemporalObservation.fixedHit_E2,
      ``FreeSurfaceWeightedTemporalRegressions.water_startup_and_omitted_tail,
      ``FreeSurfaceWeightedTemporalRegressions.omitted_tail_moves,
      ``FreeSurfaceWeightedTemporalRegressions.zero_budget_static,
      ``FreeSurfaceWeightedTemporalRegressions.partial_original_mass,
      ``FreeSurfaceWeightedTemporalPulseRegressions.pulse_not_prorated,
      ``FreeSurfaceWeightedTemporalPulseRegressions.pulse_is_nonzero_physical_load,
      ``FreeSurfaceWeightedTemporalPulseRegressions.fresh_pulse_solution_and_modulus]
    for n in contacts do
      unless dependencies.contains n do throwError "missing actual temporal contact: {n}"
    let terminal := ``FreeSurfaceWeightedTemporal.slope_increment_le
    let terminalClosure ← match closure env [terminal] with
      | .ok names => pure names
      | .error error => throwError error
    let physicalContacts : List Name := [
      ``FreeSurfacePhysical.Positive,
      ``FreeSurfaceModeTemporalBounds.normalTrace_sq_le_kinetic,
      ``FreeSurfaceModeTemporalBounds.normalVelocityTrace_sq_le_form,
      ``FreeSurfaceModeContinuousKinematics.integrated_physicalHeight,
      ``FreeSurfaceWeightedEvolution.physical_trace_ae,
      ``FreeSurfaceWeightedEnergy.dissipation_series,
      ``FreeSurfaceWeightedPointSlope.pointSlope_hasSum,
      ``FreeSurfaceWeightedTemporalLattice.finite_tail_le]
    for n in physicalContacts do
      unless terminalClosure.contains n do throwError "terminal temporal theorem bypasses: {n}"
    let observationTerminal := ``FreeSurfaceWeightedTemporalObservation.fixedHit_E1
    let observationClosure ← match closure env [observationTerminal] with
      | .ok names => pure names
      | .error error => throwError error
    for n in [terminal, ``FreeSurfaceWeightedObservation.E1_le_cap,
      ``FreeSurfaceWeightedObservationMeasure.Observation.mass] do
      unless observationClosure.contains n do throwError "fixed-hit terminal bypasses: {n}"
    let mut rows : Array Json := #[]
    for n in owned do
      let some c := env.find? n | throwError "owned temporal declaration absent: {n}"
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
    let report := Json.mkObj [
      ("status", toJson "pass"),
      ("qualification", toJson "positive-physical-finite-cutoff-temporal-slope-and-fixed-hit-observation"),
      ("modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned", Json.arr rows), ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueNames),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("terminal", toJson terminal.toString),
      ("terminal_dependencies", toJson (terminalClosure.toList.map Name.toString)),
      ("physical_contacts", toJson (physicalContacts.map Name.toString)),
      ("observation_terminal", toJson observationTerminal.toString),
      ("observation_dependencies", toJson (observationClosure.toList.map Name.toString)),
      ("contacts", toJson (contacts.map Name.toString)),
      ("boundary", toJson "Explicit finite R>=1, actual s=2 source budgets and interval dissipation; fixed hits and original mass. No optimized 3/4 theorem, moving-hit geometry, or nonlinear pixel theorem.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_TEMPORAL_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "temporal audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_free_surface_temporal

/-- info: 'Navier.Semantics.FreeSurfaceWeightedTemporal.slope_increment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedTemporal.slope_increment_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedTemporalObservation.fixedHit_E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedTemporalObservation.fixedHit_E1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedTemporalRegressions.water_startup_and_omitted_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedTemporalRegressions.water_startup_and_omitted_tail

/-- info: 'Navier.Semantics.FreeSurfaceWeightedTemporalPulseRegressions.fresh_pulse_solution_and_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedTemporalPulseRegressions.fresh_pulse_solution_and_modulus

end Navier.Semantics.FreeSurfaceWeightedTemporalAudit
