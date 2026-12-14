import Lean
import Navier.Semantics.FreeSurfaceModalPresentationRegressions
import Navier.Semantics.FreeSurfaceModalPresentationAccounting
import Navier.Semantics.FreeSurfaceModalPresentationSamples

/-! Complete type, value and opaque-body audit of the owned modal source bridge. -/

namespace Navier.Semantics.FreeSurfaceModalPresentationAudit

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

syntax "#audit_free_surface_modal_presentation" : command

elab_rules : command
  | `(#audit_free_surface_modal_presentation) => do
    let env ← getEnv
    let modules : List String := [
      "Navier.Semantics.FreeSurfaceModalPresentationCore",
      "Navier.Semantics.FreeSurfaceModalPresentationReference",
      "Navier.Semantics.FreeSurfaceModalPresentationFixtures",
      "Navier.Semantics.FreeSurfaceModalPresentationRegressions",
      "Navier.Semantics.FreeSurfaceModalPresentationAccounting",
      "Navier.Semantics.FreeSurfaceModalPresentationSamples"]
    let sourceRoots : List Name := []
    let contacts : List Name := [
      `Navier.FreeSurface.ObservationExecution.transcript_view,
      `Navier.FreeSurface.ObservationExecution.transcript_execution,
      `Navier.FreeSurface.Observation.advance_success,
      `NavierFreeSurfaceObservationSource.free_surface.observation.History.advance,
      `NavierFreeSurfaceSource.free_surface.commit.Producer.advance,
      `NavierFreeSurfaceSource.free_surface.evolution.Producer.candidate,
      `Navier.Semantics.FreeSurfaceModalCandidatePhysical.transcript_modal_comparison,
      `Navier.Semantics.FreeSurfaceModalCandidatePrefix.prefix_pre_bound,
      `Navier.Semantics.FreeSurfaceModalCandidateComparison.reference_subtraction,
      `Navier.Semantics.FreeSurfaceModalCandidateResidual.residual,
      `Navier.Semantics.FreeSurfaceModalCandidateBounds.residual_squared_integral,
      `Navier.Semantics.FreeSurfaceModalCandidateBounds.kinematic_bound,
      `Navier.Semantics.FreeSurfaceModalCandidatePrefix.jump_bound,
      `Navier.Semantics.FreeSurfaceModalPresentation.Source.view,
      `Navier.Semantics.FreeSurfaceModalPresentation.Source.conclusions,
      `Navier.Semantics.FreeSurfaceModalPresentation.Track.state_error,
      `Navier.Semantics.FreeSurfaceModalPresentation.physical_height_error,
      `Navier.Semantics.FreeSurfaceModalCandidatePhysical.physical_gradient_error,
      `Navier.Semantics.FreeSurfaceModalPresentation.Family.uniform_error,
      `Navier.Semantics.FreeSurfaceModalPresentation.fieldHeight,
      `Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient,
      `Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight,
      `Navier.Semantics.FreeSurfacePhysicalFourier.gradient]
    let derivativeContacts := contacts ++ [
      `Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient_derivative,
      `Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_hasDerivAt]
    let constructedContacts := derivativeContacts ++ [
      `Navier.Semantics.FreeSurfaceModalPresentationFixtures.wrapper_actual,
      `Navier.Semantics.FreeSurfaceModalPresentationFixtures.record_actual,
      `Navier.Semantics.FreeSurfaceModalPresentation.one_cell_reference,
      `Navier.Semantics.FreeSurfaceModalCandidateReference.cell_reference_exists,
      `Navier.Semantics.FreeSurfaceModeTractionContinuous.physical_traction_solution_exists_unique,
      `Navier.Semantics.FreeSurfaceModalPresentationRegressions.diagonal_defect,
      `Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_height,
      `Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_slope_norm]
    let composed : List (Name × List Name) := [
      (`Navier.Semantics.FreeSurfaceModalPresentation.Family.physical_presentation, derivativeContacts),
      (`Navier.Semantics.FreeSurfaceModalPresentation.Family.additive_errors, contacts),
      (`Navier.Semantics.FreeSurfaceModalPresentationSamples.finite_field_transport, contacts ++ [
        `Navier.Semantics.FreeSurfaceModalPresentationSamples.transport,
        `Navier.Semantics.FreeSurfaceModalPresentationSamples.cauchy,
        `Navier.Semantics.FreeSurfaceModalPresentationSamples.coverage,
        `Navier.Semantics.FreeSurfaceModalPresentationSamples.e1,
        `Navier.Semantics.FreeSurfaceModalPresentationSamples.e2]),
      (`Navier.Semantics.FreeSurfaceModalPresentationRegressions.actual_three_mode_presentation, constructedContacts)]
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let owned := (env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty modal presentation audit"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    for root in sourceRoots do
      unless owned.contains root do throwError "source root outside owned inventory {root}"
    let guards := owned.filter (fun constantName => !constantName.isInternal)
    let allOwned ← match reachable env owned with
      | .ok names => pure names
      | .error error => throwError error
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
      ("status", toJson "strict-free-surface-modal-presentation-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("guard_roots", toJson (guards.map Name.toString)), ("owned_modules", toJson modules),
      ("owned_declarations", Json.arr inventory), ("opaque_dependencies", Json.arr opaques),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (allOwned.toList.map Name.toString)),
      ("actual_import_modules", toJson (env.header.moduleNames.toList.map Name.toString |>.mergeSort (· ≤ ·))),
      ("composed_root_reachability", toJson (composed.map fun (root, required) => Json.mkObj [
        ("root", toJson root.toString), ("required_contacts", toJson (required.map Name.toString))]))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_MODAL_PRESENTATION_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "dependency report must be absolute"
      if ← liftIO file.pathExists then throwError "dependency report already exists"
      liftIO (IO.FS.writeFile file report.compress)

#audit_free_surface_modal_presentation

end Navier.Semantics.FreeSurfaceModalPresentationAudit


/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band.mk.congr_simp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band.mk.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCost.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalCandidatePrefix.jumpCost.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.actual_derivatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.actual_derivatives

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.additive_errors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.additive_errors

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateGradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateGradient

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.candidateHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.ctorIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.domain

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.heightRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.heightRadius

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.mk

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.inj

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.physical_presentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.physical_presentation

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.rec

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.recOn

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.referenceGradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.referenceGradient

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.referenceHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.referenceHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.slopeRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.slopeRadius

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.tracks

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Family.uniform_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Family.uniform_error

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.attempts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.attempts

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.budget

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.cells

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.comparison

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.complete

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.conclusions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.conclusions

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.ctorIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.debit

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.final

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.first

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.history

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.historyCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.historyCall

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.invariant

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.legal

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.mk

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.inj

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.nonempty

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.packets

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.point

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.producer

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.rec

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.recOn

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.receipts

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.remaining

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.shutter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.shutter

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.shutterCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.shutterCall

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.transcript

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.view

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Source.wrapper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Source.wrapper

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.U

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.candidateAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.candidateAmplitude

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.candidateAmplitude.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.candidateAmplitude.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.casesOn

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.cell

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.chartJumpCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.chartJumpCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.chartJumpCharge.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.chartJumpCharge.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.compatible

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.covers

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.energyCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.energyCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.energyCharge_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.energyCharge_split

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.external' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.external

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.externalLoadCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.externalLoadCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.height_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.height_error

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.initialCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.initialCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.kinematicCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.kinematicCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.kinematicCharge.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.kinematicCharge.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.linearCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.linearCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.linearCharge_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.linearCharge_split

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.mk

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.inj

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.noConfusion

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.radius

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.radius.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.radius.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.radius_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.radius_accounting

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.radius_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.radius_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.rec

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.recOn

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.reference

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.referenceAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.referenceAmplitude

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.samePoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.samePoint

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.slope_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.slope_error

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.source

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.sourceResidualCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.sourceResidualCharge

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.start

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.Track.state_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.Track.state_error

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.accumulated_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.accumulated_add

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.band

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.band.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.band.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.fieldGradient_derivative

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.fieldHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.fieldHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.fieldHeight_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.fieldHeight_sum

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.heightFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.heightFactor

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.heightFactor_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.heightFactor_pos

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.one_cell_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.one_cell_reference

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentation.physical_height_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentation.physical_height_error

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.accumulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.accumulation

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.history

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.history.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.history.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.record_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.record_actual

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.source

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_exists

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_length

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_producer

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_receipt

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.source_singleton

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryForce

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryForce.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryForce.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryHeight

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryHeight.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryHeight.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryInitial

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryInitial.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryInitial.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryOwner

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryOwner.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryOwner.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPacket

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPacket.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPacket.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPayload

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPayload.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryPayload.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryReconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryReconstruction

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryReconstruction.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationaryReconstruction.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_actual

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_admitted

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_amplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_amplitude

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_byte

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_end

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_invariant

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_legal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_legal

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.stationary_start

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationFixtures.wrapper_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationFixtures.wrapper_actual

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.accumulated_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.accumulated_one

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.actual_phases_and_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.actual_phases_and_point

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.actual_three_mode_presentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.actual_three_mode_presentation

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude_apply

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.amplitude_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.cancellationAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.cancellationAmplitude

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.cancellationAmplitude.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.cancellationAmplitude.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.cancellation_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.cancellation_control

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.cap_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.cap_retained

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.diagonal

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.diagonal_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.diagonal_defect

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.factors_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.factors_retained

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.family

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.family_height_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.family_height_allowance

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.family_slope_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.family_slope_allowance

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes_card

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.modes_distinct

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.parameters

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.point

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.point_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.point_fields

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.retained_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.retained_weight

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_gradient

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_height

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_slope_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.sample_slope_norm

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.scale

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.scale.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.scale.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.scale_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.scale_pos

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.source_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.source_point

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_cap

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_decode

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_height

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_kappa

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_kinematic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_kinematic

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_q

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_qCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_qCap

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_rate

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_track_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.stationary_track_exists

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.trace_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.trace_le_one

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.tracks

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.tracks_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.tracks_candidate

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationRegressions.tracks_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationRegressions.tracks_radius

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationSamples.cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationSamples.cauchy

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationSamples.coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationSamples.coverage

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationSamples.e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationSamples.e1

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationSamples.e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationSamples.e2

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationSamples.finite_field_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationSamples.finite_field_transport

/-- info: 'Navier.Semantics.FreeSurfaceModalPresentationSamples.transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FreeSurfaceModalPresentationSamples.transport
