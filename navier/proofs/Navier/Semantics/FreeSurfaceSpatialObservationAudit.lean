import Lean
import Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions
import Navier.Semantics.FreeSurfaceFiniteFootprintRegressions
import Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions

/-! Semantic-only qualification of all six spatial proof modules.
Types, available values, opaque bodies and causal kernel metadata are traversed.
This does not extend the frozen native producer qualification. -/

namespace Navier.Semantics.FreeSurfaceSpatialObservationAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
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

syntax "#audit_free_surface_spatial_observation" : command

elab_rules : command
  | `(#audit_free_surface_spatial_observation) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfaceHorizontalRealization",
      "Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions",
      "Navier.Semantics.FreeSurfaceFiniteFootprint",
      "Navier.Semantics.FreeSurfaceFiniteFootprintRegressions",
      "Navier.Semantics.FreeSurfaceSourceSpatialObservation",
      "Navier.Semantics.FreeSurfaceSourceSpatialObservationRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty spatial qualification"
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
    let contacts : List Name := [
      ``NavierFreeSurfaceSource.free_surface.commit.Producer.advance,
      ``Navier.Semantics.FreeSurfaceSourceHeightExposure.external_height_exposure_exists,
      ``Navier.Semantics.FreeSurfaceSourceHeightExposure.source_height_q44_endpoints,
      ``Navier.Semantics.FreeSurfaceModeFamily.restoringWeight]
    for n in contacts do
      unless explicit.contains n do throwError "source or physical contact absent: {n}"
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
      let statement ← liftTermElabM <| Meta.ppExpr c.type
      ownedRows := ownedRows.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("statement", toJson statement.pretty),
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
        let rendered ← liftTermElabM <| withOptions (fun options => options.setBool `pp.proofs true)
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
      ("status", toJson "pass"), ("qualification", toJson "semantic-spatial-observation-only"),
      ("modules", toJson modules), ("owned_count", toJson owned.length), ("owned", Json.arr ownedRows),
      ("required_contacts", toJson (contacts.map Name.toString)),
      ("explicit_count", toJson explicit.size), ("kernel_api_count", toJson broad.size),
      ("explicit_names", toJson (explicit.toList.map Name.toString)),
      ("kernel_api_names", toJson (broad.toList.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("dependency_edges", Json.arr edges),
      ("opaque_bodies", Json.arr opaques), ("causal_metadata_edges", Json.arr metadata),
      ("actual_import_modules", Json.arr imports)]
    if let some destination ← liftIO (IO.getEnv "NAVIER_SPATIAL_OBSERVATION_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "audit report path must be absolute"
      if ← liftIO file.pathExists then throwError "audit report path already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

#audit_free_surface_spatial_observation

end Navier.Semantics.FreeSurfaceSpatialObservationAudit
