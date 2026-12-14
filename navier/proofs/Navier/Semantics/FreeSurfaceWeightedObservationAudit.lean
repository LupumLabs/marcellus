import Lean
import Navier.Semantics.FreeSurfaceWeightedObservationMeasure
import Navier.Semantics.FreeSurfaceWeightedObservation
import Navier.Semantics.FreeSurfaceWeightedObservationCoverage
import Navier.Semantics.FreeSurfaceWeightedCameraCompatibility
import Navier.Semantics.FreeSurfaceWeightedObservationRegressions

/-! Complete type, value, opaque and causal-kernel audit of weighted physical common-hit observations. -/

namespace Navier.Semantics.FreeSurfaceWeightedObservationAudit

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

syntax "#audit_free_surface_weighted_observation" : command

elab_rules : command
  | `(#audit_free_surface_weighted_observation) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfaceWeightedObservationMeasure",
      "Navier.Semantics.FreeSurfaceWeightedObservation",
      "Navier.Semantics.FreeSurfaceWeightedObservationCoverage",
      "Navier.Semantics.FreeSurfaceWeightedCameraCompatibility",
      "Navier.Semantics.FreeSurfaceWeightedObservationRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    let publicNames := owned.filter fun n => !n.isInternal
    unless !owned.isEmpty do throwError "empty weighted observation qualification"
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
    unless env.mainModule.toString == "Navier.Semantics.FreeSurfaceWeightedObservationAudit" do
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
      ``Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope_ae,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_tail,
      ``Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.sampledSlope_eq_camera,
      ``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atomic_initial_nonzero,
      ``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.infinite_non_l1_atomic_observation,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_tail,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_memLp_original,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.continuous_jointField,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.jointField_sq_bound,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_state_bound,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.physicalCoordinate,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_le_cap,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.finiteField_literal,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_finite,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_slope_tail_sq,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.energyBudget,
      ``Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_lattice_tail_le,
      ``Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.physical_sections,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.physical_slope_class,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_toL2,
      ``Navier.Semantics.FreeSurfaceCamera.sampleSlope_representative_independent,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.jointField_memLp,
      ``Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ofCamera,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.initial_slopeTrace,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sine_origin,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.weightedSingle,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_height,
      ``Navier.Semantics.FreeSurfaceWeightedRegressions.sineInitial_not_l1,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_has_point,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_eq,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_omission,
      ``Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission_fraction,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_sq_bound,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.E1_tail_sq,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.tail_cutoff,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.jointField_initial,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.jointField_end,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.E1_omitted,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.split_cutoff,
      ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_zeroFilled_head,
      ``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atomic_fractional_split,
      ``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half_and_zero_errors,
      ``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.old_camera_rejects_fixed_hit,
      ``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.unweighted_state_rejected,
      ``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.unweighted_solution_rejected]
    for n in contacts do
      unless explicit.contains n do throwError "weighted observation contact absent: {n}"
    let rootChecks : List (Name × List Name) := [
      (``Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope_ae, [
        ``Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_memLp_original,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.continuous_jointField,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.jointField_sq_bound,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_state_bound,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope,
        ``Navier.Semantics.FreeSurfaceWeightedStateSpace.physicalCoordinate] ),
      (``Navier.Semantics.FreeSurfaceWeightedObservation.E2_tail, [
        ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_le_cap,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.finiteField_literal,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_finite,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_slope_tail_sq,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.energyBudget,
        ``Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_lattice_tail_le,
        ``Navier.Semantics.FreeSurfaceWeightedStateSpace.physicalCoordinate] ),
      (``Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.sampledSlope_eq_camera, [
        ``Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.physical_sections,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.physical_slope_class,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_toL2,
        ``Navier.Semantics.FreeSurfaceCamera.sampleSlope_representative_independent,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.jointField_memLp,
        ``Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ofCamera] ),
      (``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atomic_initial_nonzero, [
        ``Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.initial_slopeTrace,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sine_origin,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.weightedSingle,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_height] ),
      (``Navier.Semantics.FreeSurfaceWeightedObservationRegressions.infinite_non_l1_atomic_observation, [
        ``Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists,
        ``Navier.Semantics.FreeSurfaceWeightedRegressions.sineInitial_not_l1,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_has_point,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_tail,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_memLp_original] ),
      (``Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_tail, [
        ``Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_eq,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_omission,
        ``Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission_fraction,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_sq_bound,
        ``Navier.Semantics.FreeSurfaceWeightedObservation.E2_tail] )]
    let mut rootRows : Array Json := #[]
    for (root, required) in rootChecks do
      let reached ← match closure typeValue env [root] with
        | .ok names => pure names
        | .error error => throwError error
      for n in required do
        unless reached.contains n do throwError "weighted observation root contact absent: {root} -> {n}"
      rootRows := rootRows.push (Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString)),
        ("reachable_constant_count", toJson reached.size)])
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
      ("status", toJson "pass"), ("qualification", toJson "semantic-weighted-physical-common-hit-observation-only"),
      ("modules", toJson modules), ("owned_count", toJson owned.length), ("owned", Json.arr ownedRows),
      ("public_count", toJson publicNames.length), ("public_names", toJson (publicNames.map Name.toString)),
      ("semantic_root_scope", toJson "all declarations in five weighted observation semantic/regression modules; accepted point-slope and camera providers remain inherited"),
      ("auditor_implementation_scope", toJson "inventoried elaboration-time code; excluded explicitly from semantic logical qualification"),
      ("auditor_implementation", Json.arr auditorRows),
      ("required_contacts", toJson (contacts.map Name.toString)),
      ("root_reachability", Json.arr rootRows),
      ("explicit_count", toJson explicit.size), ("kernel_api_count", toJson broad.size),
      ("explicit_names", toJson (explicit.toList.map Name.toString)),
      ("kernel_api_names", toJson (broad.toList.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("dependency_edges", Json.arr edges),
      ("opaque_bodies", Json.arr opaques), ("causal_metadata_edges", Json.arr metadata),
      ("actual_import_modules", Json.arr imports)]
    if let some destination ← liftIO (IO.getEnv "NAVIER_WEIGHTED_OBSERVATION_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "audit report path must be absolute"
      if ← liftIO file.pathExists then throwError "audit report path already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.finiteSample_eq_camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.finiteSample_eq_camera

/-- info: 'Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.physical_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.physical_sections

/-- info: 'Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.sampledSlope_eq_camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedCameraCompatibility.sampledSlope_eq_camera

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1_indicator

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1_le_cap

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1_omission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1_omission

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1_omitted

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1_sq_le_fraction_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1_sq_le_fraction_E2

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E1_tail_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E1_tail_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_class

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_indicator

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_le_cap

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_omission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_omission

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_omitted

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_tail

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_zeroFilled_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_zeroFilled_head

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.E2_zeroFilled_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.E2_zeroFilled_split

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.continuous_jointField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.continuous_jointField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.finiteField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.finiteField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.finiteField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.finiteField.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.finiteField_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.finiteField_literal

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.finiteField_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.finiteField_memLp

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.finiteSample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.finiteSample

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.finite_error_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.finite_error_class

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField_end

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField_eq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField_initial

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField_memLp

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField_norm_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.jointField_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.jointField_sq_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.missing_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.missing_fraction

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.omittedField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.omittedField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.omittedField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.omittedField.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampleField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampleField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampleField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampleField.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_ae

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_memLp

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_memLp_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_memLp_original

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampleField_sq_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.sampledSlope_ae

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.slopeTrace_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.slopeTrace_sq_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.splitE1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.splitE1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.splitE1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.splitE1.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.splitE1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.splitE1_eq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.splitE2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.splitE2

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.splitE2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.splitE2.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_eq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.splitE2_tail

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.split_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.split_cutoff

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.tailField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.tailField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.tailField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.tailField.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.tailField_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.tailField_memLp

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.tailField_memLp_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.tailField_memLp_original

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.tailField_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.tailField_sq_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.tail_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.tail_cutoff

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilled

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilled.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilled.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilledError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilledError

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilledError.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilledError.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilledError_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservation.zeroFilledError_memLp

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.empty

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.empty.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.empty.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.finite

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction_le_one

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.fraction_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.full

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.full.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.full.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.hit

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.hit_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.hit_measurable

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.le_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.le_original

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mass_pos

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.measure_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.measure_split

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.inj

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ofCamera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ofCamera

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ofCamera_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.ofCamera_identities

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omission_fraction

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted_finite

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.omitted_mass

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.onSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.onSet

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.onSet.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.onSet.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.original_finite

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.positive

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.rec

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.recOn

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained_finite

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained_time_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.retained_time_inside

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time_inside

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationMeasure.Observation.time_measurable

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atom_E2

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atomic_fractional_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atomic_fractional_split

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atomic_initial_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.atomic_initial_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.fixed_spatial_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.fixed_spatial_atom

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half_and_zero_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half_and_zero_errors

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half_and_zero_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.half_and_zero_original_mass

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.infinite_non_l1_atomic_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.infinite_non_l1_atomic_observation

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.literal_finiteGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.literal_finiteGradient

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.old_camera_rejects_fixed_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.old_camera_rejects_fixed_hit

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.sampledSlope_atom_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.sampledSlope_atom_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.splitE1_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.splitE1_constants

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.splitE2_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.splitE2_constants

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.unweighted_solution_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.unweighted_solution_rejected

/-- info: 'Navier.Semantics.FreeSurfaceWeightedObservationRegressions.unweighted_state_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedObservationRegressions.unweighted_state_rejected

#audit_free_surface_weighted_observation

end Navier.Semantics.FreeSurfaceWeightedObservationAudit
