import Lean
import Navier.Channel3.Certificate.SourceHost

/-! Independent inventory of the new prepared-owner source boundary.
The command checks declaration types, values and inductive constructors;
the elaboration-time auditor is outside the logical roots. -/

namespace Navier.Channel3.Certificate.SourceAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ (match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {})

private def kernelDeps (info : ConstantInfo) : NameSet :=
  typeValue info ++ (match info with
    | .inductInfo value => value.ctors.foldl (fun names ctor => names.insert ctor) {}
    | _ => {})

private partial def dependencyGraph (env : Environment) (pending : List Name)
    (seen : NameSet := {}) (graph : Std.HashMap Name (List Name) := {}) :
    Except String (NameSet × Std.HashMap Name (List Name)) :=
  match pending with
  | [] => .ok (seen, graph)
  | n :: rest =>
    if seen.contains n then dependencyGraph env rest seen graph
    else match env.checked.get.find? n with
      | none => .error s!"missing dependency {n}"
      | some info =>
        let direct := (kernelDeps info).toList
        dependencyGraph env (direct ++ rest) (seen.insert n) (graph.insert n direct)

private partial def reachable (graph : Std.HashMap Name (List Name)) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then reachable graph rest seen
    else match graph[n]? with
      | none => .error s!"missing cached dependency {n}"
      | some direct => reachable graph (direct ++ rest) (seen.insert n)

syntax "#audit_channel3_accuracy_source" : command

elab_rules : command
  | `(#audit_channel3_accuracy_source) => do
    let env ← getEnv
    let moduleNames := env.header.moduleNames
    let modules : List String := [
      "Navier.Channel3AccuracySource.TypesExternal", "Navier.Channel3AccuracySource.Types",
      "Navier.Channel3AccuracySource.FunsExternal", "Navier.Channel3AccuracySource.Funs",
      "Navier.Channel3.Certificate.SourceGeometry", "Navier.Channel3.Certificate.SourceTemporal",
      "Navier.Channel3.Certificate.SourceRows", "Navier.Channel3.Certificate.SourceAssembly",
      "Navier.Channel3.Certificate.SourceHost"]
    let owned := (env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains moduleNames[index.toNat]!.toString then some n else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty accuracy-source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent {moduleName}"
    let (all, graph) ← match dependencyGraph env owned with
      | .ok result => pure result
      | .error error => throwError error
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : Array String := #[]
    let mut opaqueBodies : Array String := #[]
    for n in all.toList do
      let some info := env.checked.get.find? n | throwError "missing reached declaration {n}"
      unless !info.isUnsafe && !info.isPartial do throwError "unsafe or partial logical dependency {n}"
      match info with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "nonstandard axiom {n}"
        axioms := axioms.push n.toString
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable {n}"
        opaqueBodies := opaqueBodies.push n.toString
      | _ => pure ()
    let roots : List (Name × List Name) := [
      (`Navier.Channel3.Certificate.SourceGeometry.layoutEquiv,
        [`Navier.Channel3.Certificate.SourceGeometry.layout_back,
          `Navier.Channel3.Certificate.SourceGeometry.layout_forward]),
      (`Navier.Channel3.Certificate.SourceGeometry.centered_boundary_call_back,
        [`NavierChannel3AccuracySource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary,
          `NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary]),
      (`Navier.Channel3.Certificate.SourceRows.finite_decode,
        [`Navier.Semantics.BinaryEncoding.decode, `Navier.SourceProofs.Word.magnitude]),
      (`Navier.Channel3.Certificate.SourceTemporal.numerator_contact,
        [`Navier.Channel3.Certificate.SourceTemporal.descriptor,
          `Navier.Channel3.Certificate.StageResidual.numerator]),
      (`Navier.Channel3.Certificate.SourceAssembly.terms_source,
        [`NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows.RowWords3.terms]),
      (`Navier.Channel3.Certificate.SourceAssembly.returned_slot,
        [`Navier.Channel3.Certificate.SourceAssembly.terms_source]),
      (`Navier.Channel3.Certificate.SourceAssembly.returned_padding,
        [`Navier.Channel3.Certificate.SourceAssembly.terms_source]),
      (`Navier.Channel3.Certificate.SourceAssembly.successful_denotation,
        [`Navier.Channel3.Certificate.SourceAssembly.sourceTable_denotes,
          `Navier.Channel3.Certificate.SourceRows.polynomialQ]),
      (`Navier.Channel3.Certificate.SourceHost.invalid_stage,
        [`NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row]),
      (`Navier.Channel3.Certificate.SourceHost.invalid_face,
        [`NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row]),
      (`Navier.Channel3.Certificate.SourceHost.missing_intermediate,
        [`NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row]),
      (`Navier.Channel3.Certificate.SourceHost.capture_source,
        [`Navier.Channel3.Certificate.SourceGeometry.face_call_back,
          `Navier.Channel3.Certificate.SourceHost.capture_loop,
          `Navier.Channel3.Certificate.SourceHost.flux_capture,
          `Navier.Channel3.Certificate.SourceHost.neighbor_call,
          `Navier.Channel3.Certificate.SourceHost.walls_capture]),
      (`Navier.Channel3.Certificate.SourceHost.successful_polynomial,
        [`Navier.Channel3.Certificate.SourceHost.successful_trace,
          `Navier.Channel3.Certificate.SourceHost.capture_source,
          `Navier.Channel3.Certificate.SourceAssembly.successful_denotation]),
      (`Navier.Channel3.Certificate.SourceHost.ordinary_success,
        [`Navier.Channel3.Certificate.SourceHost.call_selection,
          `Navier.Channel3.Certificate.SourceHost.capture_source,
          `Navier.Channel3.Certificate.SourceAssembly.terms_source]),
      (`Navier.Channel3.Certificate.SourceHost.successful_metadata,
        [`Navier.Channel3.Certificate.SourceHost.successful_trace]),
      (`Navier.Channel3.Certificate.SourceHost.successful_selected_time,
        [`Navier.Channel3.Certificate.SourceHost.successful_trace]),
      (`Navier.Channel3.Certificate.SourceHost.successful_recorded_time,
        [`Navier.Channel3.Certificate.SourceHost.successful_trace]),
      (`Navier.Channel3.Certificate.SourceHost.viscous_denotes,
        [`Navier.Channel3.NeighborGeometry.wall_missing,
          `Navier.Channel3.Certificate.SourceRows.viscousQ,
          `Navier.Channel3.Certificate.WallOperators.viscousMap]),
      (`Navier.Channel3.Certificate.SourceHost.selected_scaledResidual,
        [`Navier.Channel3.Certificate.SourceHost.selection_contacts,
          `Navier.Channel3.Certificate.SourceHost.polynomial_contact,
          `Navier.Channel3.Certificate.SourceHost.convection_denotes,
          `Navier.Channel3.Certificate.SourceHost.viscous_denotes,
          `Navier.Channel3.Certificate.SourceHost.pressure_denotes,
          `Navier.Channel3.Certificate.SourceTemporal.numerator_contact,
          `Navier.Channel3.Certificate.StageResidual.scaledResidual]),
      (`Navier.Channel3.Certificate.SourceHost.successful_scaledResidual,
        [`Navier.Channel3.Certificate.SourceHost.successful_trace,
          `Navier.Channel3.Certificate.SourceHost.capture_source,
          `Navier.Channel3.Certificate.SourceAssembly.successful_denotation,
          `Navier.Channel3.Certificate.SourceHost.selected_scaledResidual,
          `NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.PreparedChannelTransport3.accuracy_row])]
    let mut rootRows : Array Json := #[]
    for (root, contacts) in roots do
      unless owned.contains root do throwError "missing owned root {root}"
      let closure ← match reachable graph [root] with
        | .ok names => pure names
        | .error error => throwError error
      for contact in contacts do
        unless closure.contains contact do throwError "missing contact {contact} from {root}"
      rootRows := rootRows.push (Json.mkObj [
        ("name", toJson root.toString), ("contacts", toJson (contacts.map Name.toString)),
        ("axioms", toJson ((allowed.filter closure.contains).map Name.toString))])
    let report := Json.mkObj [
      ("modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned", toJson (owned.map Name.toString)), ("dependency_count", toJson all.size),
      ("axioms", toJson axioms), ("opaque_bodies_available", toJson opaqueBodies),
      ("roots", toJson rootRows)]
    match ← liftIO (IO.getEnv "NAVIER_CHANNEL3_SOURCE_AUDIT") with
    | some output => liftIO (IO.FS.writeFile output report.compress)
    | none => pure ()
    logInfo m!"Channel3 accuracy source audit: {owned.length} owned declarations; {all.size} checked dependencies; {roots.length} named roots"

#audit_channel3_accuracy_source

end Navier.Channel3.Certificate.SourceAudit
