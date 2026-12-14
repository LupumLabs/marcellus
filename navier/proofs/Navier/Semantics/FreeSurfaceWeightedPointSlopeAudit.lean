import Lean
import Navier.Semantics.FreeSurfaceWeightedSquareBand
import Navier.Semantics.FreeSurfaceWeightedPointSlope
import Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution
import Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions
import Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction

/-! Complete type, value, opaque and causal-kernel audit of weighted s=2 physical point slopes. -/

namespace Navier.Semantics.FreeSurfaceWeightedPointSlopeAudit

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

syntax "#audit_free_surface_weighted_point_slope" : command

elab_rules : command
  | `(#audit_free_surface_weighted_point_slope) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfaceWeightedSquareBand",
      "Navier.Semantics.FreeSurfaceWeightedPointSlope",
      "Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution",
      "Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions",
      "Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    let publicNames := owned.filter fun n => !n.isInternal
    unless !owned.isEmpty do throwError "empty weighted point-slope qualification"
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
    unless env.mainModule.toString == "Navier.Semantics.FreeSurfaceWeightedPointSlopeAudit" do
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
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_weak_gradient_integral,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_sq,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.continuous_slopeTrace,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_point_evolution,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.no_unweighted_point_operator,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_toL2,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_ae,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.physicalCoordinate,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.erase,
      ``Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.weak_gradient_integral,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.mode_axis_integration_by_parts,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_hasSum,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_hasSum,
      ``Navier.Semantics.FreeSurfaceHorizontalRealization.slope,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_norm_sum_sq_le,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_factor_tail_le,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.weighted_height_le_scaled,
      ``Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_lattice_tail_le,
      ``Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant_le_telescope,
      ``Navier.Semantics.FreeSurfaceWeightedSquareBand.shell_card,
      ``Navier.Semantics.FreeSurfaceWeightedSquareBand.mem_squareBand,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.truncate,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.trace,
      ``Navier.Semantics.FreeSurfaceWeightedStateSpace.scaling,
      ``Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.initial_slopeTrace,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_slope_tail_sq,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_nonzero,
      ``Navier.Semantics.FreeSurfaceWeightedRegressions.sineInitial,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.finite_unweighted_energy_obstruction,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_norm_sq_le,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_norm_sq,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_origin,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_height,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_finite,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_periodic,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_uniformContinuous,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_cutoff,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal_origin_norm_sq,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cosine_quarter_turn,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_non_l1_height_trace,
      ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.unweighted_rejected]
    for n in contacts do
      unless explicit.contains n do throwError "weighted point-slope contact absent: {n}"
    let rootChecks : List (Name × List Name) := [
      (``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_weak_gradient_integral, [
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_toL2,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_ae,
        ``Navier.Semantics.FreeSurfaceWeightedStateSpace.physicalCoordinate,
        ``Navier.Semantics.FreeSurfaceWeightedStateSpace.erase,
        ``Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight,
        ``Navier.Semantics.FreeSurfacePhysicalFourier.weak_gradient_integral,
        ``Navier.Semantics.FreeSurfacePhysicalFourier.mode_axis_integration_by_parts,
        ``Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_hasSum,
        ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_hasSum,
        ``Navier.Semantics.FreeSurfaceHorizontalRealization.slope] ),
      (``Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_sq, [
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_norm_sum_sq_le,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_factor_tail_le,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.weighted_height_le_scaled,
        ``Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_lattice_tail_le,
        ``Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant_le_telescope,
        ``Navier.Semantics.FreeSurfaceWeightedSquareBand.shell_card,
        ``Navier.Semantics.FreeSurfaceWeightedSquareBand.mem_squareBand,
        ``Navier.Semantics.FreeSurfaceWeightedStateSpace.physicalCoordinate,
        ``Navier.Semantics.FreeSurfaceWeightedStateSpace.truncate] ),
      (``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.continuous_slopeTrace, [
        ``Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope,
        ``Navier.Semantics.FreeSurfaceWeightedEvolution.trace,
        ``Navier.Semantics.FreeSurfaceWeightedStateSpace.scaling] ),
      (``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_point_evolution, [
        ``Navier.Semantics.FreeSurfaceWeightedEvolution.solution_exists,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.continuous_slopeTrace,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.initial_slopeTrace,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_slope_tail_sq,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_nonzero,
        ``Navier.Semantics.FreeSurfaceWeightedRegressions.sineInitial] ),
      (``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.no_unweighted_point_operator, [
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.finite_unweighted_energy_obstruction,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_norm_sq_le,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_norm_sq,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_origin,
        ``Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_height] )]
    let mut rootRows : Array Json := #[]
    for (root, required) in rootChecks do
      let reached ← match closure typeValue env [root] with
        | .ok names => pure names
        | .error error => throwError error
      for n in required do
        unless reached.contains n do throwError "weighted point-slope root contact absent: {root} -> {n}"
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
      ("status", toJson "pass"), ("qualification", toJson "semantic-weighted-s2-physical-point-slope-only"),
      ("modules", toJson modules), ("owned_count", toJson owned.length), ("owned", Json.arr ownedRows),
      ("public_count", toJson publicNames.length), ("public_names", toJson (publicNames.map Name.toString)),
      ("semantic_root_scope", toJson "all declarations in five weighted point-slope semantic/regression modules; accepted weighted and physical Fourier providers remain inherited"),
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
    if let some destination ← liftIO (IO.getEnv "NAVIER_WEIGHTED_POINT_SLOPE_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "audit report path must be absolute"
      if ← liftIO file.pathExists then throwError "audit report path already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'MeasureTheory.measureUnivNNReal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.measureUnivNNReal.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModeIndex.yAxis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeIndex.yAxis.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.SlopeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.SlopeField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.finiteGradient_uniformContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.finiteGradient_uniformContinuous

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_factor_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_factor_tail_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_norm_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_norm_sum_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_norm_sum_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.finite_norm_sum_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_periodic

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_uniformContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.gradient_uniformContinuous

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.heightCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.heightCoefficient

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.heightCoefficient_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.heightCoefficient_apply

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.modeFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.modeFactor

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.modeFactor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.modeFactor_eq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.modeFactor_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.modeFactor_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.modeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.modeField

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.modeField_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.modeField_apply

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.modeField_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.modeField_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.norm_tsum_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.norm_tsum_term_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_ae

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_apply

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_finite

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_hasSum

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_is_weakGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_is_weakGradient

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_norm_le_of_zero_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_norm_le_of_zero_head

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_periodic

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_toL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_toL2

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_truncate

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_uniformContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_uniformContinuous

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_weak_gradient_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.pointSlope_weak_gradient_integral

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.slopeToL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.slopeToL2

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.slopeToL2_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.slopeToL2_term

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.square_heads_converge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.square_heads_converge

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.square_heads_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.square_heads_uniform

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor_parameter_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.tailFactor_parameter_floor

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term_add

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term_norm_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term_norm_summable

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term_smul

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term_sub

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term_summable

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.term_truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.term_truncate

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_cutoff

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_sq_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.uniform_tail_sq_total

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.weighted_height_le_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.weighted_height_le_scaled

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlope.weighted_tail_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlope.weighted_tail_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.continuous_pointTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.continuous_pointTrace

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.continuous_slopeTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.continuous_slopeTrace

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.energyBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.energyBudget

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.energyBudget_eq_stateBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.energyBudget_eq_stateBudget

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.initial_slopeTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.initial_slopeTrace

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.physical_slope_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.physical_slope_class

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.physical_weak_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.physical_weak_gradient

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.slopeTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.slopeTrace

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_slope_tail_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_slope_tail_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution.uniform_state_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisBand

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisBand.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisBand.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisBand_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisBand_card

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisEmbedding

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisEmbedding.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisEmbedding.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_coordinate

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_height

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_norm_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axisState_slope_origin

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axis_gradient_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.axis_gradient_origin

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.finite_unweighted_energy_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.finite_unweighted_energy_obstruction

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.mem_axisBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.mem_axisBand

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.no_unweighted_point_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.no_unweighted_point_operator

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.nominalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.nominalPoint

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.nominalPoint.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.nominalPoint.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.sinePhase_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.sinePhase_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.waveNumber_xAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction.waveNumber_xAxis

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cosinePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cosinePhase

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cosinePhase.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cosinePhase.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cosine_quarter_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cosine_quarter_turn

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cutoff_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.cutoff_constants

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal_origin

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal_origin_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.diagonal_origin_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.first_shell_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.first_shell_members

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_has_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_has_point

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_nonzero

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_point_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_height_point_evolution

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_non_l1_height_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.infinite_non_l1_height_trace

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_height

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.physicalCell_velocity

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sinePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sinePhase

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sinePhase.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sinePhase.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sine_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.sine_origin

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.single_heightCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.single_heightCoefficient

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.single_pointSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.single_pointSlope

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.single_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.single_term

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.square_zero_and_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.square_zero_and_counts

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.telescoper_zero_and_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.telescoper_zero_and_one

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.unweighted_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.unweighted_rejected

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.weightedSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.weightedSingle

/-- info: 'Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.weighted_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions.weighted_only

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_lattice_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_lattice_tail_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_shell_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.finite_shell_tail_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.latticeWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.latticeWeight

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.latticeWeight_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.latticeWeight_nonnegative

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.latticeWeight_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.latticeWeight_summable

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.lattice_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.lattice_tail_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.lattice_tail_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.lattice_tail_summable

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.mem_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.mem_shell

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.mem_squareBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.mem_squareBand

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.radius' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.radius

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.radius.eq_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.radius.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.radius_pos

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.radius_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.radius_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.reciprocal

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.reciprocal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.reciprocal.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.rightBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.rightBlock

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.rightBlock.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.rightBlock.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.rightEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.rightEmbedding

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.rightEmbedding.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.rightEmbedding.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.rightMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.rightMode

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.rightMode.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.rightMode.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.right_vertical_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.right_vertical_disjoint

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.shell

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.shell.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.shell.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant_le_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.shellMajorant_le_telescope

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.shell_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.shell_card

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.shell_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.shell_sum_le

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_card

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_cofinal

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_mono

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.squareBand_zero

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalBlock

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalBlock.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalBlock.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalEmbedding

/-- info: 'Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalEmbedding.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeightedSquareBand.verticalEmbedding.eq_1

#audit_free_surface_weighted_point_slope

end Navier.Semantics.FreeSurfaceWeightedPointSlopeAudit
