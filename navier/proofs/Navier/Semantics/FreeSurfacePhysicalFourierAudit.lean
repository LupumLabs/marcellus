import Lean
import Navier.Semantics.FreeSurfacePhysicalFourierMeasure
import Navier.Semantics.FreeSurfacePhysicalFourierBasis
import Navier.Semantics.FreeSurfacePhysicalFourierSynthesis
import Navier.Semantics.FreeSurfacePhysicalFourierFinite
import Navier.Semantics.FreeSurfacePhysicalFourierWeakGradient
import Navier.Semantics.FreeSurfacePhysicalFourierRegressions

/-! Complete type, value, opaque and causal-kernel audit of physical Fourier semantics. -/

namespace Navier.Semantics.FreeSurfacePhysicalFourierAudit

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

syntax "#audit_free_surface_physical_fourier" : command

elab_rules : command
  | `(#audit_free_surface_physical_fourier) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfacePhysicalFourierMeasure",
      "Navier.Semantics.FreeSurfacePhysicalFourierBasis",
      "Navier.Semantics.FreeSurfacePhysicalFourierSynthesis",
      "Navier.Semantics.FreeSurfacePhysicalFourierFinite",
      "Navier.Semantics.FreeSurfacePhysicalFourierWeakGradient",
      "Navier.Semantics.FreeSurfacePhysicalFourierRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    let publicNames := owned.filter fun n => !n.isInternal
    unless !owned.isEmpty do throwError "empty physical Fourier qualification"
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
    unless env.mainModule.toString == "Navier.Semantics.FreeSurfacePhysicalFourierAudit" do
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
      ``Navier.Semantics.FreeSurfacePhysicalFourier.area_patchMean,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_finite,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_finite,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.height_head_converges,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slope_head_converges,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.surface_energy,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.surface_energy_le_state,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_energy_bound,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.mode_axis_integration_by_parts,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.mode_weakGradient,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_is_weakGradient,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.weak_gradient_integral,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_zero_mean,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.solution_height_continuous,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.solution_slope_continuous,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.ofFDeriv,
      ``Navier.Semantics.FreeSurfacePhysicalFourierRegressions.diagonal_normalization,
      ``Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infinite_height_realized,
      ``Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infinite_height_weak_evolution,
      ``Navier.Semantics.FreeSurfaceGlobalEvolution.solution_exists,
      ``Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight,
      ``Navier.Semantics.FreeSurfaceHorizontalRealization.height,
      ``Navier.Semantics.FreeSurfaceHorizontalRealization.slope,
      ``OrthogonalFamily.linearIsometry]
    for n in contacts do
      unless explicit.contains n do throwError "physical Fourier contact absent: {n}"
    let physicalRoot := ``Navier.Semantics.FreeSurfacePhysicalFourier.weak_gradient_integral
    let physicalContacts : List Name := [
      ``Navier.Semantics.FreeSurfacePhysicalFourier.mode_axis_integration_by_parts,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.mode_integration_by_parts,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.mode_weakGradient,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_hasSum,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_hasSum,
      ``Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_is_weakGradient,
      ``OrthogonalFamily.linearIsometry,
      ``Navier.Semantics.FreeSurfaceModeStateSpace.physicalHeight,
      ``Navier.Semantics.FreeSurfaceHorizontalRealization.height,
      ``Navier.Semantics.FreeSurfaceHorizontalRealization.slope]
    let physicalClosure ← match closure typeValue env [physicalRoot] with
      | .ok names => pure names
      | .error error => throwError error
    for n in physicalContacts do
      unless physicalClosure.contains n do throwError "physical weak-gradient contact absent: {n}"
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
      ("status", toJson "pass"), ("qualification", toJson "semantic-unweighted-physical-fourier-only"),
      ("modules", toJson modules), ("owned_count", toJson owned.length), ("owned", Json.arr ownedRows),
      ("public_count", toJson publicNames.length), ("public_names", toJson (publicNames.map Name.toString)),
      ("semantic_root_scope", toJson "all declarations in six physical Fourier semantic/regression modules; accepted global providers remain inherited"),
      ("auditor_implementation_scope", toJson "inventoried elaboration-time code; excluded explicitly from semantic logical qualification"),
      ("auditor_implementation", Json.arr auditorRows),
      ("required_contacts", toJson (contacts.map Name.toString)),
      ("physical_gradient_reachability", Json.mkObj [
        ("root", toJson physicalRoot.toString),
        ("required_contacts", toJson (physicalContacts.map Name.toString)),
        ("reachable_constant_count", toJson physicalClosure.size)]),
      ("explicit_count", toJson explicit.size), ("kernel_api_count", toJson broad.size),
      ("explicit_names", toJson (explicit.toList.map Name.toString)),
      ("kernel_api_names", toJson (broad.toList.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("dependency_edges", Json.arr edges),
      ("opaque_bodies", Json.arr opaques), ("causal_metadata_edges", Json.arr metadata),
      ("actual_import_modules", Json.arr imports)]
    if let some destination ← liftIO (IO.getEnv "NAVIER_PHYSICAL_FOURIER_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "audit report path must be absolute"
      if ← liftIO file.pathExists then throwError "audit report path already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band.mk.congr_simp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band.mk.congr_simp

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope.eq_1

/-- info: 'Navier.Semantics.FreeSurfaceModeIndex.finiteBand.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeIndex.finiteBand.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.HeightL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.HeightL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.IsPeriodicWeakGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.IsPeriodicWeakGradient

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.casesOn

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.continuous

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.coordinateDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.coordinateDerivative

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.ctorIdx

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.derivative

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.derivative_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.derivative_continuous

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.inj

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.injEq

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.noConfusion

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.mk.sizeOf_spec

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.noConfusion

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.noConfusionType

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.ofFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.ofFDeriv

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.periodic

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.rec

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.recOn

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.PeriodicTest.value

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.SlopeL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.SlopeL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.SlopeVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.SlopeVector

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.area

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.area_ae_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.area_ae_patch

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.area_patchMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.area_patchMean

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.axisMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.axisMeasure

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.axisMeasure.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.axisMeasure.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.axisMeasure_ae_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.axisMeasure_ae_patch

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.axisVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.axisVector

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.axisVector.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.axisVector.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.axisVector_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.axisVector_inner

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.constantOneL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.constantOneL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.constantOneL2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.constantOneL2.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.continuous_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.continuous_integrable

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.continuous_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.continuous_memLp

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient_continuous

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteGradient_eq_sum

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight_continuous

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.finiteHeight_eq_sum

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradient

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradient.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradientCoefficient_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradientCoefficient_norm_le

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2_add

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2_inner

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradientL2_smul

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradient_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradient_add

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradient_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradient_apply

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradient_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradient_continuous

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradient_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradient_inner

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gradient_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gradient_smul

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.gravity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.gravity_pos

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightCoefficients

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightCoefficients_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightCoefficients_apply

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightCoefficients_truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightCoefficients_truncate

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_finite

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_hasSum

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_norm_sq

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_truncate_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_truncate_sum

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_zero_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightL2_zero_mean

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightMode

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightMode_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightMode_inner

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightMode_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightMode_orthogonal

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightMode_zero_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightMode_zero_mean

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightSynthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightSynthesis

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.heightSynthesis_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.heightSynthesis_single

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.height_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.height_add

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.height_head_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.height_head_converges

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.height_line_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.height_line_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.height_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.height_smul

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.height_squared_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.height_squared_summable

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.instIsProbabilityMeasureHorizontalArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.instIsProbabilityMeasureHorizontalArea

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.instIsProbabilityMeasureRealAxisMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.instIsProbabilityMeasureRealAxisMeasure

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.integral_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.integral_axis

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.modeTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.modeTest

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.mode_axis_integration_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.mode_axis_integration_by_parts

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.mode_integration_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.mode_integration_by_parts

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.mode_weakGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.mode_weakGradient

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.patch

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.patchMean_height_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.patchMean_height_zero

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.physicalHeight_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.physicalHeight_norm_le

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.restoringWeight_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.restoringWeight_ge_one

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.rotate_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.rotate_inner

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeCoefficients

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeCoefficients_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeCoefficients_apply

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeCoefficients_truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeCoefficients_truncate

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_energy_bound

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_finite

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_hasSum

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_is_weakGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_is_weakGradient

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_norm_sq

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_truncate_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeL2_truncate_sum

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeMode

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeMode_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeMode_orthogonal

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeMode_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeMode_scaled

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeSynthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeSynthesis

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slopeSynthesis_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slopeSynthesis_single

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slope_head_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slope_head_converges

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.slope_squared_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.slope_squared_summable

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.solution_height_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.solution_height_continuous

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.solution_slope_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.solution_slope_continuous

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.surface_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.surface_energy

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.surface_energy_le_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.surface_energy_le_state

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.tension_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.tension_pos

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.testDerivativeL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.testDerivativeL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.testDerivativeL2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.testDerivativeL2.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.testVectorL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.testVectorL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.testVectorL2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.testVectorL2.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2.congr_simp

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2_add

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2_ae

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2_congr

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2_finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2_finsetSum

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2_inner

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2_norm_sq

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.toL2_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.toL2_smul

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourier.weak_gradient_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourier.weak_gradient_integral

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.diagonal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.diagonal

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.diagonal.eq_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.diagonal.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.diagonal_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.diagonal_normalization

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_coordinate_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_coordinate_norm

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_field_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_field_nonzero

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_nonzero_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_nonzero_heights

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_not_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_not_l1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_physical

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_slope_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infiniteHeight_slope_nonzero

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infinite_height_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infinite_height_realized

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infinite_height_weak_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.infinite_height_weak_evolution

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.pureHeight_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.pureHeight_norm

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.unitPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.unitPhase

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.unitPhase.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.unitPhase.eq_1

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.unitPhase_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.unitPhase_norm

/-- info: 'Navier.Semantics.FreeSurfacePhysicalFourierRegressions.zeroInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePhysicalFourierRegressions.zeroInput

#audit_free_surface_physical_fourier

end Navier.Semantics.FreeSurfacePhysicalFourierAudit
