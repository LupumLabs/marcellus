import Lean
import Navier.FreeSurface.ResidualDensityRegressions

/-! Type and value closure of the source polynomial helper contracts. -/

namespace Navier.FreeSurface.ResidualDensityAudit

open Lean Elab Command

set_option maxHeartbeats 10000000

private def references (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private def closure (env : Environment) (fuel : Nat) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    match fuel with
    | 0 => .error "density dependency audit exhausted its finite traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing density dependency: {n}"
        | some c => closure env fuel ((references c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_density" : command

elab_rules : command
  | `(#audit_residual_density) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualContext",
      "Navier.FreeSurface.ResidualDensity", "Navier.FreeSurface.ResidualDensityRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty density source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing density source module: {moduleName}"
    let dependencies ← match closure env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueBodies : List String := []
    let mut rows : Array Json := #[]
    for n in dependencies.toList do
      let some c := env.find? n | throwError "density dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial density dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved density axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable density dependency body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
      | _ => pure ()
    for n in owned do
      let some c := env.find? n | throwError "density declaration disappeared: {n}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      rows := rows.push (Json.mkObj [
        ("name", toJson n.toString), ("statement", toJson statement.pretty),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match c.value? (allowOpaque := true) with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let contacts := ([
      "Navier.FreeSurface.ResidualContext.product2_spec",
      "Navier.FreeSurface.ResidualContext.product3_spec",
      "Navier.FreeSurface.ResidualContext.product4_spec",
      "Navier.FreeSurface.ResidualContext.square_spec",
      "Navier.FreeSurface.ResidualContext.mode_square_spec",
      "Navier.FreeSurface.ResidualContext.mode_square_bound",
      "Navier.FreeSurface.ResidualContext.chart_source_success",
      "Navier.FreeSurface.ResidualContext.mass_data_spec",
      "Navier.FreeSurface.ResidualContext.context_new_spec",
      "Navier.FreeSurface.ResidualContext.context_new_meaning",
      "Navier.FreeSurface.ResidualContext.context_new_admission_refusal",
      "Navier.FreeSurface.ResidualContext.endpoint_source_success",
      "Navier.FreeSurface.ResidualContext.endpoint_target_source_success",
      "Navier.FreeSurface.ResidualDensity.curvature_spec",
      "Navier.FreeSurface.ResidualDensity.curvature_success",
      "Navier.FreeSurface.ResidualDensity.density_coefficients_spec",
      "Navier.FreeSurface.ResidualDensity.density_coefficients_rational",
      "Navier.FreeSurface.ResidualDensity.density_coefficients_no_failure_success",
      "Navier.FreeSurface.ResidualDensity.density_coefficients_failure_refusal",
      "Navier.FreeSurface.ResidualDensity.density_spec",
      "Navier.FreeSurface.ResidualDensity.density_success",
      "Navier.FreeSurface.ResidualDensity.curvature_normalized_success",
      "Navier.FreeSurface.ResidualDensity.auxiliary_curvature_source_success",
      "Navier.FreeSurface.ResidualDensity.native_rate_source_success",
      "Navier.FreeSurface.ResidualDensity.density_source_success",
      "Navier.FreeSurface.ResidualDensity.source_density_represents",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidual.represents_density",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab.densityRat_map",
      "Navier.FreeSurface.ResidualDensityRegressions.zero_scales_preserve_coefficients_source",
      "Navier.FreeSurface.ResidualDensityRegressions.zero_density_coefficients_source",
      "Navier.FreeSurface.ResidualDensityRegressions.degree_seven_to_eleven_density_source",
      "Navier.FreeSurface.ResidualDensityRegressions.zero_mode_refusal_source",
      "Navier.FreeSurface.ResidualDensityRegressions.i32_minimum_mode_source",
      "Navier.FreeSurface.ResidualDensityRegressions.altered_cache_refusal_source",
      "Navier.FreeSurface.ResidualDensityRegressions.cancelling_products_refuse_source",
      "Navier.FreeSurface.ResidualDensityRegressions.last_coefficient_capacity_refusal_source",
      "Navier.FreeSurface.ResidualDensityRegressions.omitted_top_degree_source_control",
      "Navier.FreeSurface.ResidualDensityRegressions.stationary_native_target_springs",
      "Navier.FreeSurface.ResidualDensityRegressions.quintic_fixture_receipt_source",
      "Navier.FreeSurface.ResidualDensityRegressions.quintic_actual_density_top",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.new",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.curvature",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.density",
      "NavierFreeSurfaceResidualSource.free_surface.residual.density_coefficients_loop.body",
      "NavierFreeSurfaceResidualSource.free_surface.residual.density_coefficients_loop",
      "NavierFreeSurfaceResidualSource.free_surface.residual.density_coefficients"
      ] : List String).map String.toName
    for n in contacts do
      unless dependencies.contains n do throwError "missing density source contact: {n}"
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned", Json.arr rows),
      ("closure_count", toJson dependencies.size),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueBodies),
      ("contacts", toJson (contacts.map Name.toString)),
      ("scope", toJson "Actual checked Context/curvature/density source calls and complete12 coefficient loops; constructor-derived physical scaling and same-receipt all-test density representation. Whole-evaluator/closed-native authority remain open.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_DENSITY_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "density audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_density

end Navier.FreeSurface.ResidualDensityAudit
