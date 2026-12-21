import Lean
import Navier.Semantics.FreeSurfaceResidualRegressions

/-! Complete type/value dependency audit for the full-space coercivity and completion lemmas. -/

namespace Navier.Semantics.FreeSurfaceResidualAudit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 12000000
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
      | none => .error s!"missing residual dependency: {n}"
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

syntax "#audit_free_surface_residual" : command

elab_rules : command
  | `(#audit_free_surface_residual) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfaceResidualCoercivity",
      "Navier.Semantics.FreeSurfaceResidualCompletion",
      "Navier.Semantics.FreeSurfaceResidualRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty full-space residual inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "residual module absent: {moduleName}"
    let dependencies ← match closure env owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueNames : List String := []
    for n in dependencies.toList do
      let some c := env.find? n | throwError "residual dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial residual dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved residual axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable opaque residual body: {n}"
        opaqueNames := n.toString :: opaqueNames
      | _ => pure ()
    let contacts : List Name := [
      ``FreeSurfaceResidualCoercivity.rational_square_completion,
      ``FreeSurfaceResidualCoercivity.curvature_coercive,
      ``FreeSurfaceResidualCoercivity.curvatureOperator_pairing,
      ``FreeSurfaceResidualCoercivity.physical_form_coercive,
      ``FreeSurfaceResidualCompletion.completion_identity,
      ``FreeSurfaceResidualCompletion.phase_defect_action,
      ``FreeSurfaceResidualCompletion.phase_completion_bounds,
      ``FreeSurfaceResidualCompletion.phase_completion_of_action,
      ``FreeSurfaceResidualRegressions.q5_nonzero_physical_coercivity,
      ``FreeSurfaceResidualRegressions.q5_both_phase_full_space_completion,
      ``FreeSurfaceResidualRegressions.poor_auxiliary_lower_clips,
      ``FreeSurfaceResidualRegressions.zero_residual_zero_auxiliary,
      ``FreeSurfacePrimitive.primitive_inner_balance,
      ``FreeSurfacePrimitive.Kstar_adjoint,
      ``FreeSurfaceModeFamily.strainMap_inner,
      ``FreeSurfaceModeFamily.strainCoordinates,
      ``InnerProductSpace.toDual_symm_apply]
    for n in contacts do
      unless dependencies.contains n do throwError "missing actual residual contact: {n}"
    let terminal := ``FreeSurfaceResidualCompletion.phase_completion_of_action
    let terminalClosure ← match closure env [terminal] with
      | .ok names => pure names
      | .error error => throwError error
    for n in [``FreeSurfaceResidualCoercivity.rational_square_completion,
      ``FreeSurfacePrimitive.primitive_inner_balance, ``FreeSurfaceModeFamily.strainMap_inner,
      ``InnerProductSpace.toDual_symm_apply] do
      unless terminalClosure.contains n do throwError "terminal residual theorem bypasses: {n}"
    -- Acceptance uses the generalized positive-parameter carrier, not a unit-box snapshot.
    let positive := `Navier.Semantics.FreeSurfacePhysical.Positive
    unless terminalClosure.contains positive do
      throwError "terminal residual theorem does not use the positive physical carrier"
    let mut rows : Array Json := #[]
    for n in owned do
      let some c := env.find? n | throwError "owned residual declaration absent: {n}"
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
      ("qualification", toJson "full-space-rational-coercivity-and-physical-riesz-completion"),
      ("modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned", Json.arr rows), ("axioms", toJson axioms),
      ("opaque_bodies", toJson opaqueNames),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("terminal", toJson terminal.toString),
      ("terminal_dependencies", toJson (terminalClosure.toList.map Name.toString)),
      ("contacts", toJson (contacts.map Name.toString)),
      ("boundary", toJson "A concrete polynomial source still must prove RepresentsPhaseResidual on every physical form test.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "residual audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_free_surface_residual

end Navier.Semantics.FreeSurfaceResidualAudit
