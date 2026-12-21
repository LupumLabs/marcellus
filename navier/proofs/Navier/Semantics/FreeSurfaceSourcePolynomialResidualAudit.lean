import Lean
import Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions

/-! Full type/body/opaque dependency audit of the new source polynomial semantics.
This does not qualify finite Rust arithmetic or an extraction recipe. -/

namespace Navier.Semantics.FreeSurfaceSourcePolynomialResidualAudit

open Lean Elab Command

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
      | none => .error s!"missing source polynomial dependency: {n}"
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

syntax "#audit_free_surface_source_polynomial" : command

elab_rules : command
  | `(#audit_free_surface_source_polynomial) => do
    let env ← getEnv
    let modules := [
      "Navier.Semantics.FreeSurfacePolynomialDenotation",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidual",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty source polynomial inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "source polynomial module absent: {moduleName}"
    let dependencies ← match closure env owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueNames : List String := []
    for n in dependencies.toList do
      let some c := env.find? n | throwError "source polynomial dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial source polynomial dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved source polynomial axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable opaque source polynomial body: {n}"
        opaqueNames := n.toString :: opaqueNames
      | _ => pure ()
    let contacts : List Name := [
      ``FreeSurfacePolynomialDenotation.K_toL2,
      ``FreeSurfacePolynomialDenotation.Kstar_toL2,
      ``FreeSurfacePolynomialDenotation.rational_inner,
      ``FreeSurfaceSourcePolynomialResidual.scalar_mass_pairing,
      ``FreeSurfaceSourcePolynomialResidual.represents_density,
      ``FreeSurfaceSourcePolynomialResidual.actual_receipt_represents_density,
      ``FreeSurfaceSourcePolynomialResidual.source_completion_bounds,
      ``FreeSurfaceSourcePolynomialResidualSlab.chartRat_source_success,
      ``FreeSurfaceSourcePolynomialResidualSlab.density_exact_affine_words,
      ``FreeSurfaceSourcePolynomialResidualSlab.source_rational_completion_bounds,
      ``FreeSurfaceSourcePolynomialResidualTime.source_affine_completion_integral,
      ``FreeSurfaceSourcePolynomialResidualTime.source_kinematic_square_integral,
      ``FreeSurfaceSourcePolynomialResidualSlab.transverse_annihilation,
      ``FreeSurfaceSourcePolynomialResidualRegressions.actual_stationary_unit_vs_q5,
      ``FreeSurfaceSourcePolynomialResidualRegressions.stationary_improved_full_dual,
      ``FreeSurfaceSourcePolynomialResidualRegressions.stationary_unit_poor_auxiliary_clips,
      ``FreeSurfaceSourcePolynomialResidualRegressions.stationary_unit_poor_auxiliary_full_dual,
      ``FreeSurfaceSourcePolynomialResidualRegressions.quintic_ramp_actual,
      ``FreeSurfaceSourcePolynomialResidualRegressions.quintic_ramp_top_degree_control,
      ``FreeSurfaceSourcePolynomialResidualRegressions.quintic_ramp_both_phases_change,
      ``FreeSurfaceSourcePolynomialResidualRegressions.omitted_top_degree_cannot_match,
      ``FreeSurfacePrimitive.Kstar_adjoint,
      ``FreeSurfaceModeFamily.massMap_inner,
      ``FreeSurfaceModeFamily.strainMap_inner,
      ``FreeSurfaceResidualCompletion.phase_completion_of_action,
      ``Navier.FreeSurface.Meaning.coefficients_success,
      ``Navier.FreeSurface.Success.step_total]
    for n in contacts do
      unless dependencies.contains n do throwError "missing actual source polynomial contact: {n}"
    let terminals := [
      ``FreeSurfaceSourcePolynomialResidualSlab.source_rational_completion_bounds,
      ``FreeSurfaceSourcePolynomialResidualTime.source_affine_completion_integral]
    let mut terminalRows : Array Json := #[]
    for terminal in terminals do
      let terminalClosure ← match closure env [terminal] with
        | .ok names => pure names
        | .error error => throwError error
      for n in [``FreeSurfaceSourcePolynomialResidual.represents_density,
        ``FreeSurfaceModeFamily.massMap_inner, ``FreeSurfaceModeFamily.strainMap_inner,
        ``FreeSurfacePrimitive.Kstar_adjoint,
        ``FreeSurfaceResidualCoercivity.rational_square_completion,
        ``FreeSurfacePhysical.Positive,
        ``FreeSurfaceModalCandidateResidual.targetQ, ``FreeSurfaceSourceCell.q] do
        unless terminalClosure.contains n do throwError "source polynomial terminal bypasses: {terminal}, {n}"
      terminalRows := terminalRows.push (Json.mkObj [
        ("name", toJson terminal.toString),
        ("dependencies", toJson (terminalClosure.toList.map Name.toString))])
    let mut rows : Array Json := #[]
    for n in owned do
      let some c := env.find? n | throwError "owned source polynomial declaration absent: {n}"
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
      ("qualification", toJson "actual-source-all-test-polynomial-residual-and-complete-space-completion"),
      ("modules", toJson modules), ("owned_count", toJson owned.length),
      ("owned", Json.arr rows), ("axioms", toJson axioms),
      ("opaque_bodies", toJson opaqueNames),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("terminals", Json.arr terminalRows),
      ("contacts", toJson (contacts.map Name.toString)),
      ("boundary", toJson "Source-connected semantics only. Native finite arithmetic and extraction qualification remain separate; kinematic defect, chart jumps and external traction mismatch are not momentum density.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_SOURCE_POLYNOMIAL_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "source polynomial audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_free_surface_source_polynomial

end Navier.Semantics.FreeSurfaceSourcePolynomialResidualAudit
