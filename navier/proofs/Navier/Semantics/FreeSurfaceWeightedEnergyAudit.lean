import Lean
import Navier.Semantics.FreeSurfaceModeForcingAverages
import Navier.Semantics.FreeSurfaceModeWeakTraceFormula
import Navier.Semantics.FreeSurfaceModeWeakSolution
import Navier.Semantics.FreeSurfaceModeWeakUniqueness
import Navier.Semantics.FreeSurfaceModeTractionContinuous
import Navier.Semantics.FreeSurfaceModeTractionContinuousRegressions
import Navier.Semantics.FreeSurfaceModeContinuousKinematics
import Navier.Semantics.FreeSurfaceModeTractionContinuousProjection
import Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions
import Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions
import Navier.Semantics.FreeSurfaceModeIndex
import Navier.Semantics.FreeSurfaceGlobalStateSpace
import Navier.Semantics.FreeSurfaceCountableEnergy
import Navier.Semantics.FreeSurfaceGlobalTraction
import Navier.Semantics.FreeSurfaceGlobalEvolution
import Navier.Semantics.FreeSurfaceGlobalEnergy
import Navier.Semantics.FreeSurfaceGlobalProjection
import Navier.Semantics.FreeSurfaceGlobalRegressions
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries

import Navier.Semantics.FreeSurfaceWeightedStateSpace
import Navier.Semantics.FreeSurfaceWeightedEvolution
import Navier.Semantics.FreeSurfaceWeightedEnergy
import Navier.Semantics.FreeSurfaceWeightedRegressions
/-! Combined qualification of weighted and countable modal energy with accepted modal predecessors.
The five fresh pinned Mathlib provider modules are also complete declaration roots.
Types, available values, opaque bodies and causal kernel metadata are traversed.
The elaboration-time auditor implementation is inventoried separately from the semantic roots.
This does not extend the frozen native producer qualification. -/

namespace Navier.Semantics.FreeSurfaceWeightedEnergyAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private def typeValue (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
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

private partial def closure (edges : ConstantInfo → NameSet) (env : Environment)
    (pending : List Name) (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then closure edges env rest seen
    else match env.find? n with
      | none => .error s!"missing dependency: {n}"
      | some c => closure edges env ((edges c).toList ++ rest) (seen.insert n)

syntax "#audit_free_surface_weighted_energy" : command

elab_rules : command
  | `(#audit_free_surface_weighted_energy) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfaceModeForcingAverages",
      "Navier.Semantics.FreeSurfaceModeWeakTraceFormula",
      "Navier.Semantics.FreeSurfaceModeWeakSolution",
      "Navier.Semantics.FreeSurfaceModeWeakUniqueness",
      "Navier.Semantics.FreeSurfaceModeTractionContinuous",
      "Navier.Semantics.FreeSurfaceModeTractionContinuousRegressions",
      "Navier.Semantics.FreeSurfaceModeContinuousKinematics",
      "Navier.Semantics.FreeSurfaceModeTractionContinuousProjection",
      "Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions",
      "Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions",
      "Navier.Semantics.FreeSurfaceModeIndex",
      "Navier.Semantics.FreeSurfaceGlobalStateSpace",
      "Navier.Semantics.FreeSurfaceCountableEnergy",
      "Navier.Semantics.FreeSurfaceGlobalTraction",
      "Navier.Semantics.FreeSurfaceGlobalEvolution",
      "Navier.Semantics.FreeSurfaceGlobalEnergy",
      "Navier.Semantics.FreeSurfaceGlobalProjection",
      "Navier.Semantics.FreeSurfaceGlobalRegressions",
      "Mathlib.Analysis.Normed.Lp.lpSpace",
      "Mathlib.Analysis.InnerProductSpace.l2Space",
      "Mathlib.Analysis.SumOverResidueClass",
      "Mathlib.Analysis.Asymptotics.SpecificAsymptotics",
      "Mathlib.Analysis.PSeries",
      "Navier.Semantics.FreeSurfaceWeightedStateSpace",
      "Navier.Semantics.FreeSurfaceWeightedEvolution",
      "Navier.Semantics.FreeSurfaceWeightedEnergy",
      "Navier.Semantics.FreeSurfaceWeightedRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    let publicNames := owned.filter fun n => !n.isInternal && modules.contains n.getPrefix.toString
    unless !owned.isEmpty do throwError "empty modal traction qualification"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent: {moduleName}"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let explicit ← match closure typeValue env owned with
      | .ok names => pure names
      | .error error => throwError error
    let broad ← match closure ConstantInfo.getUsedConstantsAsSet env owned with
      | .ok names => pure names
      | .error error => throwError error
    for n in explicit.toList do
      unless broad.contains n do throwError "kernel API omitted explicit dependency: {n}"
    unless env.mainModule.toString == "Navier.Semantics.FreeSurfaceWeightedEnergyAudit" do
      throwError "unexpected auditor implementation module"
    let auditor := env.constants.toList.filter fun (n, _) => !env.isImportedConst n
    unless !auditor.isEmpty do throwError "missing auditor implementation inventory"
    let mut auditorRows : Array Json := #[]
    for (n, c) in auditor do
      unless !explicit.contains n && !broad.contains n do
        throwError "semantic closure reaches elaboration-time auditor implementation: {n}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      let value := c.value? (allowOpaque := true)
      auditorRows := auditorRows.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("classification", toJson "elaboration-time auditor implementation; outside semantic roots"),
        ("is_unsafe", toJson c.isUnsafe), ("is_partial", toJson c.isPartial),
        ("statement", toJson statement.pretty), ("value_available", toJson value.isSome),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match value with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let contacts : List Name := [
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.scaling,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.erase,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.physical_energy,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.weighted_energy_summable,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.erasedSolution,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.physical_equation,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.physical_trace_ae,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.weak_derivative_smul,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.solution_unique,
      ``Navier.Semantics.FreeSurfaceWeightedEnergy.dissipation_series,
      ``Navier.Semantics.FreeSurfaceWeightedEnergy.raw_form_energy_series,
      ``Navier.Semantics.FreeSurfaceWeightedEnergy.weighted_energy_bound,
      ``Navier.Semantics.FreeSurfaceWeightedEnergy.uniform_weighted_truncation,
      ``Navier.Semantics.FreeSurfaceWeightedEnergy.weighted_load_comparison,
      ``Navier.Semantics.FreeSurfaceWeightedRegressions.explicitErasure,
      ``Navier.Semantics.FreeSurfaceWeightedRegressions.sineInitial_not_l1,
      ``Navier.Semantics.FreeSurfaceWeightedRegressions.sineInitial_physical_height,
      ``Navier.Semantics.FreeSurfaceWeightedRegressions.infinite_sine_weighted_evolution,
      ``Navier.Semantics.FreeSurfaceModeIndex.sign_representative_unique,
      ``Navier.Semantics.FreeSurfaceModeIndex.waveNumber_ge_one,
      ``Navier.Semantics.FreeSurfaceGlobalStateSpace.continuousOn_of_squared_bound,
      ``Navier.Semantics.FreeSurfaceGlobalStateSpace.finite_truncation_physical_energy,
      ``Navier.Semantics.FreeSurfaceCountableEnergy.nonnegative_series,
      ``Navier.Semantics.FreeSurfaceGlobalTraction.modalLoad_energy_series,
      ``Navier.Semantics.FreeSurfaceGlobalEvolution.solution_exists,
      ``Navier.Semantics.FreeSurfaceGlobalEvolution.uniform_truncation_convergence,
      ``Navier.Semantics.FreeSurfaceGlobalEvolution.solution_unique,
      ``Navier.Semantics.FreeSurfaceGlobalEvolution.finite_weak_tests,
      ``Navier.Semantics.FreeSurfaceGlobalEnergy.global_energy_bound,
      ``Navier.Semantics.FreeSurfaceGlobalEnergy.raw_form_energy_series,
      ``Navier.Semantics.FreeSurfaceGlobalEnergy.global_load_comparison,
      ``Navier.Semantics.FreeSurfaceGlobalProjection.projectedSolution,
      ``Navier.Semantics.FreeSurfaceGlobalProjection.pure_transverse_zero_surface,
      ``Navier.Semantics.FreeSurfaceGlobalRegressions.harmonicInitial_not_l1,
      ``Navier.Semantics.FreeSurfaceGlobalRegressions.infinite_harmonic_transverse_evolution,
      ``Navier.Semantics.FreeSurfaceModeContinuousKinematics.integrated_physicalHeight,
      ``Navier.Semantics.FreeSurfaceModeContinuousKinematics.physicalHeight_hasDerivWithinAt,
      ``Navier.Semantics.FreeSurfaceModeContinuousKinematics.weak_derivative_localize,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.longitudinalDualPullback,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.weak_derivative_longitudinal,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.longitudinal_solution_unique,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.transverse_surface_independence,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuousProjection.pressure_equilibrium_transverse_robust,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuousProjectionRegressions.transverse_pulse_zero_surface_nonzero_energy,
      ``Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions.nonunit_rough_moving_initial_kinematics,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_traction_solution_exists_unique,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuous.physicalLoad,
      ``Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_energy_bound,
      ``Navier.Semantics.FreeSurfaceModeWeakSolution.history_weak_subsequence,
      ``Navier.Semantics.FreeSurfaceModeWeakSolution.weak_limit_boundary,
      ``Navier.Semantics.FreeSurfaceModeForcingAverages.test_consistency,
      ``Navier.Semantics.FreeSurfaceModeWeakTraceFormula.initial_trace_of_leftTest_identity,
      ``Navier.Semantics.FreeSurfaceModeWeakUniqueness.same_initial_unique,
      ``Navier.Semantics.FreeSurfaceModeWeakUniqueness.load_comparison_dissipation,
      ``Navier.Semantics.FreeSurfaceModeTraction.phaseTurn,
      ``Navier.Semantics.FreeSurfaceModeTraction.tractionLoad,
      ``Navier.Semantics.FreeSurfaceModeTraction.normalVelocityTrace,
      ``Navier.Semantics.FreeSurfaceModeTraction.longitudinalVelocityTrace,
      ``Navier.Semantics.FreeSurfaceModeTraction.transverseVelocityTrace,
      ``Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert,
      ``Navier.Semantics.FreeSurfaceModeStateSpace.coupledForm,
      ``Navier.Semantics.FreeSurfaceModeEvolutionHistory.state,
      ``Navier.Semantics.FreeSurfaceModeEvolutionHistory.boundary_formula,
      ``Navier.Semantics.FreeSurfaceModeEvolutionHistory.defect,
      ``Navier.Semantics.FreeSurfaceWeakCompactness.exists_weak_subsequence,
      ``Navier.Semantics.FreeSurfaceModeWeakEnergy.weak_energy_representative]
    for n in contacts do
      unless explicit.contains n do throwError "physical traction contact absent: {n}"
    let mut ownedRows : Array Json := #[]
    for n in owned do
      let some c := env.find? n | throwError "missing owned declaration: {n}"
      unless !c.isUnsafe && !c.isPartial do throwError "unsafe or partial owned declaration: {n}"
      unless kind c != "axiom" do throwError "owned axiom: {n}"
      match c with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do throwError "owned value unavailable: {n}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned kernel kind: {n}"
      let some index := env.getModuleIdxFor? n | throwError "missing owner: {n}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      let declarationAxioms ← collectAxioms n
      for axiomName in declarationAxioms do
        unless allowed.contains axiomName do
          throwError "unapproved axiom in owned declaration {n}: {axiomName}"
      ownedRows := ownedRows.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("statement", toJson statement.pretty),
        ("axioms", toJson (declarationAxioms.toList.map Name.toString)),
        ("value_available", toJson (c.value? (allowOpaque := true)).isSome)])
    let mut edges : Array Json := #[]
    let mut opaques : Array Json := #[]
    let mut metadata : Array Json := #[]
    let mut metadataRoots : List Name := []
    let mut axioms : List Name := []
    for n in broad.toList do
      let some c := env.find? n | throwError "missing reached declaration: {n}"
      if kind c == "axiom" then
        unless allowed.contains n do throwError "unapproved axiom: {n}"
        axioms := n :: axioms
      let value := c.value? (allowOpaque := true)
      edges := edges.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_available", toJson value.isSome),
        ("value_constants", toJson (match value with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
      if kind c == "opaque" then
        let some body := value | throwError "reached opaque body unavailable: {n}"
        let rendered ← liftTermElabM <| withOptions (fun options =>
          ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
          (Meta.ppExpr body)
        opaques := opaques.push (Json.mkObj [
          ("name", toJson n.toString), ("body", toJson rendered.pretty),
          ("body_constants", toJson (body.getUsedConstantsAsSet.toList.map Name.toString))])
      let direct := typeValue c
      for child in c.getUsedConstantsAsSet.toList do
        unless direct.contains child do
          let lawful := match c with
            | .inductInfo data => data.ctors.contains child
            | .ctorInfo data => data.name == child
            | .recInfo data => data.all.contains child
            | _ => false
          unless lawful do throwError "unexplained kernel metadata edge: {n} -> {child}"
          metadataRoots := child :: metadataRoots
          metadata := metadata.push (Json.mkObj [
            ("parent", toJson n.toString), ("kind", toJson (kind c)), ("child", toJson child.toString)])
    let causal ← match closure typeValue env metadataRoots with
      | .ok names => pure names
      | .error error => throwError error
    for n in broad.toList do
      unless explicit.contains n || causal.contains n do
        throwError "unexplained transitive kernel metadata: {n}"
    let mut imports : Array Json := #[]
    for moduleName in env.header.moduleNames do
      let file ← liftIO (Lean.findOLean moduleName)
      imports := imports.push (Json.mkObj [
        ("module", toJson moduleName.toString), ("artifact", toJson file.toString)])
    let report := Json.mkObj [
      ("status", toJson "pass"), ("qualification", toJson "semantic-weighted-modal-energy-only"),
      ("modules", toJson modules), ("owned_count", toJson owned.length), ("owned", Json.arr ownedRows),
      ("public_count", toJson publicNames.length), ("public_names", toJson (publicNames.map Name.toString)),
      ("semantic_root_scope", toJson "all declarations in twenty-two Navier semantic/regression modules and five freshly compiled pinned Mathlib provider modules"),
      ("auditor_implementation_scope", toJson "inventoried elaboration-time code; excluded explicitly from semantic logical qualification"),
      ("auditor_implementation", Json.arr auditorRows),
      ("required_contacts", toJson (contacts.map Name.toString)),
      ("explicit_count", toJson explicit.size), ("kernel_api_count", toJson broad.size),
      ("explicit_names", toJson (explicit.toList.map Name.toString)),
      ("kernel_api_names", toJson (broad.toList.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("dependency_edges", Json.arr edges),
      ("opaque_bodies", Json.arr opaques), ("causal_metadata_edges", Json.arr metadata),
      ("actual_import_modules", Json.arr imports)]
    if let some destination ← liftIO (IO.getEnv "NAVIER_WEIGHTED_ENERGY_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "audit report path must be absolute"
      if ← liftIO file.pathExists then throwError "audit report path already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

#audit_free_surface_weighted_energy

end Navier.Semantics.FreeSurfaceWeightedEnergyAudit
