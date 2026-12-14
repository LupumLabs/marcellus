import Lean
import Navier.Semantics.FreeSurfacePhaseFields

/-! Complete type, value and opaque-body audit of the actual phase enclosure bridge. -/

namespace Navier.Semantics.FreeSurfacePhaseAudit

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

private partial def reachableCached (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    if seen.contains constantName then reachableCached graph rest seen
    else match graph[constantName]? with
      | none => .error s!"missing cached dependency {constantName}"
      | some direct => reachableCached graph (direct ++ rest) (seen.insert constantName)

syntax "#audit_free_surface_phase" : command

elab_rules : command
  | `(#audit_free_surface_phase) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.FreeSurfacePhaseSource.Types",
      "Navier.FreeSurfacePhaseSource.Funs",
      "Navier.FreeSurface.PhaseModel",
      "Navier.FreeSurface.PhaseSource",
      "Navier.FreeSurface.PhaseSeries",
      "Navier.FreeSurface.PhaseEvaluation",
      "Navier.Semantics.FreeSurfacePhaseTaylor",
      "Navier.Semantics.FreeSurfacePhaseRounding",
      "Navier.Semantics.FreeSurfacePhaseGeometry",
      "Navier.Semantics.FreeSurfacePhaseEnclosure",
      "Navier.Semantics.FreeSurfacePhaseFields"]
    let sourceRoots : List Name := [
      `NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS,
      `NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate,
      `NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD,
      `NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER,
      `NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH,
      `NavierFreeSurfacePhaseSource.free_surface.phase.HALF,
      `NavierFreeSurfacePhaseSource.free_surface.phase.SCALE,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.from_word,
      `NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.impl.word,
      `NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.lower_q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.upper_q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.cosine,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.sine,
      `NavierFreeSurfacePhaseSource.free_surface.phase.modular_product,
      `NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase,
      `NavierFreeSurfacePhaseSource.free_surface.phase.next_term,
      `NavierFreeSurfacePhaseSource.free_surface.phase.octant_series,
      `NavierFreeSurfacePhaseSource.free_surface.phase.normalize,
      `NavierFreeSurfacePhaseSource.free_surface.phase.interval,
      `NavierFreeSurfacePhaseSource.free_surface.phase.evaluate]
    let generatedTypeRoots : List Name := [
      `NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate,
      `NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure]
    let sourceContacts : List Name := [
      `NavierFreeSurfacePhaseSource.free_surface.phase.evaluate,
      `NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase,
      `NavierFreeSurfacePhaseSource.free_surface.phase.modular_product,
      `NavierFreeSurfacePhaseSource.free_surface.phase.next_term,
      `NavierFreeSurfacePhaseSource.free_surface.phase.octant_series,
      `NavierFreeSurfacePhaseSource.free_surface.phase.normalize,
      `NavierFreeSurfacePhaseSource.free_surface.phase.interval,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD,
      `NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER,
      `NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH,
      `NavierFreeSurfacePhaseSource.free_surface.phase.HALF,
      `NavierFreeSurfacePhaseSource.free_surface.phase.SCALE,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS]
    let analyticContacts : List Name := [
      `Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds,
      `Navier.Semantics.FreeSurfacePhaseTaylor.sqrt_two_q48_bounds,
      `Navier.Semantics.FreeSurfacePhaseTaylor.cosinePolynomial_error_le,
      `Navier.Semantics.FreeSurfacePhaseTaylor.sinePolynomial_error_le,
      `Navier.Semantics.FreeSurfacePhaseTaylor.normalization_budget,
      `Navier.Semantics.FreeSurfacePhaseRounding.angle_quantization,
      `Navier.Semantics.FreeSurfacePhaseRounding.square_quantization,
      `Navier.Semantics.FreeSurfacePhaseRounding.term_error,
      `Navier.Semantics.FreeSurfacePhaseRounding.cosine_series_error,
      `Navier.Semantics.FreeSurfacePhaseRounding.sine_series_error,
      `Navier.Semantics.FreeSurfacePhaseGeometry.centers_error,
      `Navier.Semantics.FreeSurfacePhaseGeometry.reducedPhase_trig]
    let publicContacts : List Name := [
      `NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.from_word,
      `NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.impl.word,
      `NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.lower_q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.upper_q48,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.cosine,
      `NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.sine]
    let physicalContacts : List Name := [
      `Navier.Semantics.FreeSurfacePhaseFields.evaluation_error,
      `Navier.Semantics.FreeSurfacePhaseFields.finite_error,
      `Navier.Semantics.FreeSurfacePhaseFields.height_formula,
      `Navier.Semantics.FreeSurfacePhaseFields.gradient_formula,
      `Navier.Semantics.FreeSurfaceModalPresentation.Family.additive_errors,
      `Navier.Semantics.FreeSurfaceModalPresentation.Family.uniform_error,
      `Navier.Semantics.FreeSurfaceModalPresentation.Track.state_error,
      `Navier.FreeSurface.ObservationExecution.transcript_view,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.advance,
      `NavierFreeSurfaceSource.free_surface.commit.Producer.advance]
    let composed : List (Name × List Name) := [
      (`Navier.FreeSurface.PhaseSource.evaluate_total, sourceContacts),
      (`Navier.Semantics.FreeSurfacePhaseEnclosure.evaluate_encloses, sourceContacts ++ publicContacts ++ analyticContacts ++ [
        `Navier.FreeSurface.PhaseSource.evaluate_total]),
      (`Navier.Semantics.FreeSurfacePhaseFields.finite_evaluations,
        sourceContacts ++ publicContacts ++ analyticContacts ++ [
          `Navier.Semantics.FreeSurfacePhaseFields.finite_error,
          `Navier.Semantics.FreeSurfacePhaseEnclosure.evaluate_encloses]),
      (`Navier.Semantics.FreeSurfacePhaseFields.presentation_error,
        sourceContacts ++ publicContacts ++ analyticContacts ++ physicalContacts ++ [
          `Navier.Semantics.FreeSurfacePhaseEnclosure.evaluate_encloses])]
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let owned := (env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty phase audit"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    for root in sourceRoots do
      unless owned.contains root do throwError "source root outside owned inventory {root}"
    let compilerCompanions : List (Name × Name) := [
      (`Navier.FreeSurface.PhaseModel.term._unsafe_rec, `Navier.FreeSurface.PhaseModel.term),
      (`Navier.Semantics.FreeSurfacePhaseRounding.exactTerm._unsafe_rec,
        `Navier.Semantics.FreeSurfacePhaseRounding.exactTerm)]
    let companionNames := compilerCompanions.map Prod.fst
    let logicalRoots := owned.filter (fun constantName => !companionNames.contains constantName)
    let guards := logicalRoots.filter (fun constantName => !constantName.isInternal)
    let allOwned ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
    let logicalAll ← match reachable env logicalRoots with
      | .ok names => pure names
      | .error error => throwError error
    for constantName in logicalAll.toList do
      let some info := env.find? constantName | throwError "missing logical dependency {constantName}"
      unless !info.isUnsafe && !info.isPartial do
        throwError "unsafe or partial logical dependency {constantName}"
    let mut companions : Array Json := #[]
    for (companion, original) in compilerCompanions do
      unless owned.contains companion && owned.contains original do
        throwError "missing exact compiler companion or original {companion}"
      unless !logicalAll.contains companion do
        throwError "compiler companion in logical type/value closure {companion}"
      let some companionInfo := env.find? companion | throwError "missing compiler companion {companion}"
      let some originalInfo := env.find? original | throwError "missing compiler original {original}"
      unless companionInfo.isPartial && !companionInfo.isUnsafe &&
          !originalInfo.isPartial && !originalInfo.isUnsafe do
        throwError "unexpected compiler companion safety {companion}"
      unless companionInfo.type == originalInfo.type &&
          companionInfo.levelParams == originalInfo.levelParams &&
          env.getModuleIdxFor? companion == env.getModuleIdxFor? original do
        throwError "compiler companion signature or owner mismatch {companion}"
      let some value := companionInfo.value? (allowOpaque := true) |
        throwError "compiler companion body unavailable {companion}"
      companions := companions.push (Json.mkObj [
        ("name", toJson companion.toString), ("original", toJson original.toString),
        ("kind", toJson (kind companionInfo)), ("is_unsafe", toJson companionInfo.isUnsafe),
        ("is_partial", toJson companionInfo.isPartial), ("absent_from_logical_closures", toJson true),
        ("type_expression", toJson (reprStr companionInfo.type)),
        ("value_expression", toJson (reprStr value)),
        ("type_fingerprint", toJson (toString companionInfo.type.hash)),
        ("value_fingerprint", toJson (toString value.hash))])
    let mut graph : Std.HashMap Name (List Name) := {}
    for constantName in allOwned.toList do
      let some info := env.find? constantName | throwError "missing graph dependency {constantName}"
      graph := graph.insert constantName (typeValue info).toList
    for (root, contacts) in composed do
      unless !contacts.isEmpty do throwError "empty physical source-contact requirement {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in contacts do
        unless all.contains contact do throwError "public theorem {root} misses contact {contact}"
    let mut inventory : Array Json := #[]
    for constantName in owned do
      let some info := env.find? constantName | throwError "missing owned declaration {constantName}"
      unless companionNames.contains constantName || (!info.isUnsafe && !info.isPartial) do
        throwError "unsafe or partial owned declaration {constantName}"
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
        ("is_partial", toJson info.isPartial), ("value_available", toJson value.isSome),
        ("is_logical_root", toJson (logicalRoots.contains constantName))])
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
      if sourceRoots.contains root then
        if generatedTypeRoots.contains root then
          match info with
          | .inductInfo _ => pure ()
          | _ => throwError "not an emitted inductive {root}"
        else unless isDefinition do throwError "not an emitted definition {root}"
      let all ← match reachableCached graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      let axioms ← collectAxioms root
      for constantName in axioms do unless allowed.contains constantName do throwError "nonstandard axiom {constantName} in {root}"
      rows := rows.push (Json.mkObj [
        ("root", toJson root.toString), ("is_definition", toJson isDefinition),
        ("direct_constants", toJson ((typeValue info).toList.map Name.toString)),
        ("reachable_constant_count", toJson all.size), ("axioms", toJson (axioms.toList.map Name.toString))])
    let report := Json.mkObj [
      ("status", toJson "strict-free-surface-phase-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("guard_roots", toJson (guards.map Name.toString)), ("owned_modules", toJson modules),
      ("source_roots", toJson (sourceRoots.map Name.toString)),
      ("logical_roots", toJson (logicalRoots.map Name.toString)),
      ("compiler_companions", Json.arr companions),
      ("logical_union_transitive_type_and_value_constants", toJson (logicalAll.toList.map Name.toString)),
      ("generated_type_roots", toJson (generatedTypeRoots.map Name.toString)),
      ("owned_declarations", Json.arr inventory), ("opaque_dependencies", Json.arr opaques),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (allOwned.toList.map Name.toString)),
      ("actual_import_modules", toJson (env.header.moduleNames.toList.map Name.toString |>.mergeSort (· ≤ ·))),
      ("composed_root_reachability", toJson (composed.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))]))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_FREE_SURFACE_PHASE_DEPENDENCY_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)

#audit_free_surface_phase

end Navier.Semantics.FreeSurfacePhaseAudit

/-- info: 'Aeneas.Std.Array.make.congr_simp' does not depend on any axioms -/
#guard_msgs in
#print axioms Aeneas.Std.Array.make.congr_simp

/-- info: 'Aeneas.Std.Array.make.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Aeneas.Std.Array.make.eq_1

/-- info: 'Aeneas.Std.I64.ofInt.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aeneas.Std.I64.ofInt.congr_simp

/-- info: 'Navier.FreeSurface.PhaseModel.angle' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.angle

/-- info: 'Navier.FreeSurface.PhaseModel.angle.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.angle.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.angle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.angle_bound

/-- info: 'Navier.FreeSurface.PhaseModel.centers' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.centers

/-- info: 'Navier.FreeSurface.PhaseModel.centers.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.centers.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.denominator' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.denominator

/-- info: 'Navier.FreeSurface.PhaseModel.denominator.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.denominator.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.denominator_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.denominator_ge

/-- info: 'Navier.FreeSurface.PhaseModel.eighth' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.eighth

/-- info: 'Navier.FreeSurface.PhaseModel.eighth.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.eighth.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.folded' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.folded

/-- info: 'Navier.FreeSurface.PhaseModel.folded.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.folded.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.folded_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.folded_bound

/-- info: 'Navier.FreeSurface.PhaseModel.half' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.half

/-- info: 'Navier.FreeSurface.PhaseModel.half.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.half.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.modularProduct' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.modularProduct

/-- info: 'Navier.FreeSurface.PhaseModel.modularProduct.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.modularProduct.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.modularProduct_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.modularProduct_lt

/-- info: 'Navier.FreeSurface.PhaseModel.modularProduct_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.modularProduct_negative

/-- info: 'Navier.FreeSurface.PhaseModel.modularProduct_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.modularProduct_nonnegative

/-- info: 'Navier.FreeSurface.PhaseModel.normalize' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.normalize

/-- info: 'Navier.FreeSurface.PhaseModel.normalize.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.normalize.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.period' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.period

/-- info: 'Navier.FreeSurface.PhaseModel.period.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.period.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.piWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.piWord

/-- info: 'Navier.FreeSurface.PhaseModel.piWord.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.piWord.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.quarter' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.quarter

/-- info: 'Navier.FreeSurface.PhaseModel.quarter.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.quarter.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.reducedPhase' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.reducedPhase

/-- info: 'Navier.FreeSurface.PhaseModel.reducedPhase_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.reducedPhase_add

/-- info: 'Navier.FreeSurface.PhaseModel.rootWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.rootWord

/-- info: 'Navier.FreeSurface.PhaseModel.rootWord.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.rootWord.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.scale' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.scale

/-- info: 'Navier.FreeSurface.PhaseModel.scale.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.scale.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.scale_pos

/-- info: 'Navier.FreeSurface.PhaseModel.series' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.series

/-- info: 'Navier.FreeSurface.PhaseModel.series.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.series.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.series_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.series_bounds

/-- info: 'Navier.FreeSurface.PhaseModel.square' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.square

/-- info: 'Navier.FreeSurface.PhaseModel.square.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.square.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.square_bound

/-- info: 'Navier.FreeSurface.PhaseModel.term' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.term

/-- info: 'Navier.FreeSurface.PhaseModel.term.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.term.eq_1

/-- info: 'Navier.FreeSurface.PhaseModel.term.eq_2' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.term.eq_2

/-- info: 'Navier.FreeSurface.PhaseModel.term.eq_def' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.term.eq_def

/-- info: 'Navier.FreeSurface.PhaseModel.term.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.FreeSurface.PhaseModel.term.match_1

/-- info: 'Navier.FreeSurface.PhaseModel.term_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.term_decreasing

/-- info: 'Navier.FreeSurface.PhaseModel.term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.term_le

/-- info: 'Navier.FreeSurface.PhaseModel.term_step_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseModel.term_step_le

/-- info: 'Navier.FreeSurface.PhaseSource.Coordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.Coordinate

/-- info: 'Navier.FreeSurface.PhaseSource.Enclosure' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.Enclosure

/-- info: 'Navier.FreeSurface.PhaseSource.Endpoints' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.Endpoints

/-- info: 'Navier.FreeSurface.PhaseSource.Endpoints.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.Endpoints.eq_1

/-- info: 'Navier.FreeSurface.PhaseSource.Interval' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.Interval

/-- info: 'Navier.FreeSurface.PhaseSource.arrayWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.arrayWord

/-- info: 'Navier.FreeSurface.PhaseSource.arrayWord.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.arrayWord.eq_1

/-- info: 'Navier.FreeSurface.PhaseSource.array_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.array_read

/-- info: 'Navier.FreeSurface.PhaseSource.eighth_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.eighth_value

/-- info: 'Navier.FreeSurface.PhaseSource.evaluate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.evaluate_total

/-- info: 'Navier.FreeSurface.PhaseSource.folding_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.folding_total

/-- info: 'Navier.FreeSurface.PhaseSource.half_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.half_value

/-- info: 'Navier.FreeSurface.PhaseSource.interval_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.interval_total

/-- info: 'Navier.FreeSurface.PhaseSource.magnitude_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.magnitude_total

/-- info: 'Navier.FreeSurface.PhaseSource.modular_product_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.modular_product_total

/-- info: 'Navier.FreeSurface.PhaseSource.negate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.negate_total

/-- info: 'Navier.FreeSurface.PhaseSource.next_term_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.next_term_total

/-- info: 'Navier.FreeSurface.PhaseSource.normalize_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.normalize_total

/-- info: 'Navier.FreeSurface.PhaseSource.octant_series_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.octant_series_total

/-- info: 'Navier.FreeSurface.PhaseSource.period_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.period_value

/-- info: 'Navier.FreeSurface.PhaseSource.pi_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.pi_value

/-- info: 'Navier.FreeSurface.PhaseSource.quarter_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.quarter_value

/-- info: 'Navier.FreeSurface.PhaseSource.reduced_phase_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.reduced_phase_total

/-- info: 'Navier.FreeSurface.PhaseSource.representedPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.representedPhase

/-- info: 'Navier.FreeSurface.PhaseSource.root_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.root_value

/-- info: 'Navier.FreeSurface.PhaseSource.rotated' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.rotated

/-- info: 'Navier.FreeSurface.PhaseSource.rotated.eq_1' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.rotated.eq_1

/-- info: 'Navier.FreeSurface.PhaseSource.rotationCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.rotationCall

/-- info: 'Navier.FreeSurface.PhaseSource.rotationCall.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.rotationCall.eq_1

/-- info: 'Navier.FreeSurface.PhaseSource.rotation_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.rotation_total

/-- info: 'Navier.FreeSurface.PhaseSource.scale_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.scale_value

/-- info: 'Navier.FreeSurface.PhaseSource.unsigned_to_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurface.PhaseSource.unsigned_to_signed

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateGradient.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateGradient.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateHeight.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateHeight.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.casesOn

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.cosine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.cosine

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.cosine_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.cosine_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.cosine_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.cosine_width

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.mk

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.public_access' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.public_access

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.rec

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.recOn

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.sine

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.sine_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.sine_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.sine_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds.sine_width

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.Contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.Contains

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.PublicAccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.PublicAccess

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.endpoints_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.endpoints_bounds

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.evaluate_encloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.evaluate_encloses

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.interval_contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.interval_contains

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.interval_midpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.interval_midpoint

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.midpoint

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.midpoint.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.midpoint.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.public_access_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.public_access_exact

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.radius

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.radius.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.radius_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.radius_eq

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.radius_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.radius_positive

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.represented_phase_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.represented_phase_bound

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.successful_encloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.successful_encloses

/-- info: 'Navier.Semantics.FreeSurfacePhaseEnclosure.width_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseEnclosure.width_lt

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.coefficientMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.coefficientMass

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.coefficientMass.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.coefficientMass.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.evaluate_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.evaluate_field

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.evaluation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.evaluation_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.finite_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.finite_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.finite_evaluations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.finite_evaluations

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.gradient_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.gradient_formula

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.height_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.height_formula

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.linear_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.linear_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.modeVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.modeVector

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.modeVector.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.modeVector.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.numericalGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.numericalGradient

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.numericalGradient.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.numericalGradient.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.numericalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.numericalHeight

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.numericalSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.numericalSlope

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.numericalSlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.numericalSlope.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.phase_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.phase_angle

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.position

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.position.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.position.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.presentation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.presentation_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.wavevector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.wavevector

/-- info: 'Navier.Semantics.FreeSurfacePhaseFields.wavevector.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseFields.wavevector.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.centers_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.centers_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.folded_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.folded_trig

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.normalization_floor_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.normalization_floor_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.phaseAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.phaseAngle

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.phaseAngle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.phaseAngle.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.phaseAngle_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.phaseAngle_decomposition

/-- info: 'Navier.Semantics.FreeSurfacePhaseGeometry.reducedPhase_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseGeometry.reducedPhase_trig

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.angle_quantization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.angle_quantization

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.cosine_series_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.cosine_series_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.cosine_series_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.cosine_series_rounding

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactSeries

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactSeries.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactSeries.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactSeries_cosine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactSeries_cosine

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactSeries_sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactSeries_sine

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactTerm

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.eq_2

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.eq_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.eq_def

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.match_1' does not depend on any axioms -/
#guard_msgs in
set_option linter.auxLemma false in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.exactTerm.match_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.reducedAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.reducedAngle

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.reducedAngle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.reducedAngle.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.roundedAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.roundedAngle

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.roundedAngle_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.roundedAngle_lt_one

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.roundedAngle_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.roundedAngle_nonnegative

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.series_rounding_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.series_rounding_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.sine_series_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.sine_series_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.sine_series_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.sine_series_rounding

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.square_quantization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.square_quantization

/-- info: 'Navier.Semantics.FreeSurfacePhaseRounding.term_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseRounding.term_error

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.abs_cosinePolynomial_sub_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.abs_cosinePolynomial_sub_cos

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.abs_sinePolynomial_sub_sin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.abs_sinePolynomial_sub_sin

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.cosinePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.cosinePolynomial

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.cosinePolynomial.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.cosinePolynomial.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.cosinePolynomial_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.cosinePolynomial_error_le

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.normalization_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.normalization_budget

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.normalization_error_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.normalization_error_lt

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.scale

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.scale.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.scale.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.scale_pos

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.sinePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.sinePolynomial

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.sinePolynomial.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.sinePolynomial.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.sinePolynomial_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.sinePolynomial_error_le

/-- info: 'Navier.Semantics.FreeSurfacePhaseTaylor.sqrt_two_q48_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfacePhaseTaylor.sqrt_two_q48_bounds

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.HALF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.HALF

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.HALF.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.HALF.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.casesOn

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.cosine' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.cosine

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.ctorIdx

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.cosine' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.cosine

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.sine' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.sine

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.inj

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.injEq

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.noConfusion

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.mk.sizeOf_spec

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.noConfusion

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.noConfusionType

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.rec

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.recOn

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.sine' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.sine

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.casesOn

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.ctorIdx

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.lower' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.lower

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.lower_q48' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.lower_q48

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.inj

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.injEq

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.noConfusion

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.mk.sizeOf_spec

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.noConfusion

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.noConfusionType

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.rec

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.recOn

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.upper' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.upper

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.upper_q48' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.upper_q48

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.SCALE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.SCALE

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.SCALE.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.SCALE.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.casesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.casesOn

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.ctorIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.ctorIdx

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.from_word' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.from_word

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.impl.word' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.impl.word

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.inj' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.inj

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.injEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.injEq

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.noConfusion

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.sizeOf_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.mk.sizeOf_spec

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.noConfusion' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.noConfusion

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.noConfusionType' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.noConfusionType

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.rec

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.recOn' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.recOn

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.word' does not depend on any axioms -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.word

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.evaluate

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.evaluate.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.evaluate.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.interval

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.interval.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.interval.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.modular_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.modular_product

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.next_term' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.next_term

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.next_term.eq_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.next_term.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.normalize

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.normalize.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.normalize.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.octant_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.octant_series

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.octant_series.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.octant_series.eq_1

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase

/-- info: 'NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase.eq_1
