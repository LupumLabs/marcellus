import Lean
import Navier.FreeSurface.ResidualMomentRegressions

/-! Type and value closure of checked source moments and integral bridges. -/

namespace Navier.FreeSurface.ResidualMomentAudit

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
    | 0 => .error "moment dependency audit exhausted its finite traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing moment dependency: {n}"
        | some c => closure env fuel ((references c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_moment" : command

elab_rules : command
  | `(#audit_residual_moment) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualMoment",
      "Navier.FreeSurface.ResidualMomentIntegral", "Navier.FreeSurface.ResidualMomentRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty moment source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing moment source module: {moduleName}"
    let dependencies ← match closure env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueBodies : List String := []
    let mut rows : Array Json := #[]
    for n in dependencies.toList do
      let some c := env.find? n | throwError "moment dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial moment dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved moment axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable moment dependency body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
      | _ => pure ()
    for n in owned do
      let some c := env.find? n | throwError "moment declaration disappeared: {n}"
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
      "Navier.FreeSurface.ResidualMoment.moment_lcm_divisible",
      "Navier.FreeSurface.ResidualMoment.moment_row_body_spec",
      "Navier.FreeSurface.ResidualMoment.moment_row_loop_spec",
      "Navier.FreeSurface.ResidualMoment.moment_row_spec",
      "Navier.FreeSurface.ResidualMoment.moment_pair_body_spec",
      "Navier.FreeSurface.ResidualMoment.moment_pair_loop_spec",
      "Navier.FreeSurface.ResidualMoment.moment_pair_spec",
      "Navier.FreeSurface.ResidualMoment.accumulate_time_pairs_body_spec",
      "Navier.FreeSurface.ResidualMoment.accumulate_time_pairs_loop_spec",
      "Navier.FreeSurface.ResidualMoment.accumulate_time_pairs_spec",
      "Navier.FreeSurface.ResidualMoment.time_pair_body_spec",
      "Navier.FreeSurface.ResidualMoment.time_pair_loop_spec",
      "Navier.FreeSurface.ResidualMoment.time_pair_spec",
      "Navier.FreeSurface.ResidualMoment.time_pair_refusal_stage",
      "Navier.FreeSurface.ResidualMoment.moment_row_body_total",
      "Navier.FreeSurface.ResidualMoment.moment_row_loop_total",
      "Navier.FreeSurface.ResidualMoment.moment_pair_body_total",
      "Navier.FreeSurface.ResidualMoment.moment_pair_loop_total",
      "Navier.FreeSurface.ResidualMoment.accumulate_time_pairs_body_total",
      "Navier.FreeSurface.ResidualMoment.accumulate_time_pairs_loop_total",
      "Navier.FreeSurface.ResidualMoment.time_pair_body_total",
      "Navier.FreeSurface.ResidualMoment.time_pair_loop_total",
      "Navier.FreeSurface.ResidualMomentIntegral.moment_pair_rational_success",
      "Navier.FreeSurface.ResidualMomentIntegral.moment_pair_inner_success",
      "Navier.FreeSurface.ResidualMomentIntegral.time_pair_rational_success",
      "Navier.FreeSurface.ResidualMomentIntegral.time_pair_integral_success",
      "Navier.FreeSurface.ResidualMomentRegressions.denominator_twenty_three_source",
      "Navier.FreeSurface.ResidualMomentRegressions.exact_moment_divisors",
      "Navier.FreeSurface.ResidualMomentRegressions.signed_cancellation_source",
      "Navier.FreeSurface.ResidualMomentRegressions.all_four_weights_source",
      "Navier.FreeSurface.ResidualMomentRegressions.terminal_noncanonical_source",
      "Navier.FreeSurface.ResidualMomentRegressions.product_refusal_and_propagation_source",
      "Navier.FreeSurface.ResidualMomentRegressions.scale_refusal_source",
      "Navier.FreeSurface.ResidualMomentRegressions.accumulator_refusal_source",
      "Navier.FreeSurface.ResidualMomentRegressions.weighted_scale_refusal_source",
      "Navier.FreeSurface.ResidualMomentRegressions.weighted_accumulator_refusal_source",
      "Navier.FreeSurface.ResidualMomentRegressions.both_phases_affine_source",
      "Navier.FreeSurface.ResidualMomentRegressions.time_integral_stage_propagation_source",
      "NavierFreeSurfaceResidualSource.free_surface.residual.moment_row",
      "NavierFreeSurfaceResidualSource.free_surface.residual.moment_row_loop",
      "NavierFreeSurfaceResidualSource.free_surface.residual.moment_row_loop.body",
      "NavierFreeSurfaceResidualSource.free_surface.residual.moment_pair",
      "NavierFreeSurfaceResidualSource.free_surface.residual.moment_pair_loop",
      "NavierFreeSurfaceResidualSource.free_surface.residual.moment_pair_loop.body",
      "NavierFreeSurfaceResidualSource.free_surface.residual.accumulate_time_pairs",
      "NavierFreeSurfaceResidualSource.free_surface.residual.accumulate_time_pairs_loop",
      "NavierFreeSurfaceResidualSource.free_surface.residual.accumulate_time_pairs_loop.body",
      "NavierFreeSurfaceResidualSource.free_surface.residual.time_pair",
      "NavierFreeSurfaceResidualSource.free_surface.residual.time_pair_loop",
      "NavierFreeSurfaceResidualSource.free_surface.residual.time_pair_loop.body",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.multiply",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale_word",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.add"
      ] : List String).map String.toName
    for n in contacts do
      unless dependencies.contains n do throwError "missing moment source contact: {n}"
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned", Json.arr rows),
      ("closure_count", toJson dependencies.size),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueBodies),
      ("contacts", toJson (contacts.map Name.toString)),
      ("scope", toJson "Four emitted moment/time helpers, generated bodies and loops, successful rational/L2/affine-time bridges, and named source-call controls. Native authority and whole-evaluator soundness remain open.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_MOMENT_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "moment audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_moment

end Navier.FreeSurface.ResidualMomentAudit
