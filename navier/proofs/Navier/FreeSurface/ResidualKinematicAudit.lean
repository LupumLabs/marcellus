import Lean
import Navier.FreeSurface.ResidualKinematicRegressions

/-! Type and value closure of guarded rationals and source kinematic squares. -/

namespace Navier.FreeSurface.ResidualKinematicAudit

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
    | 0 => .error "kinematic dependency audit exhausted its finite traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing kinematic dependency: {n}"
        | some c => closure env fuel ((references c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_kinematic" : command

elab_rules : command
  | `(#audit_residual_kinematic) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualRational", "Navier.FreeSurface.ResidualKinematic",
      "Navier.FreeSurface.ResidualKinematicIntegral", "Navier.FreeSurface.ResidualKinematicRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty kinematic source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing kinematic source module: {moduleName}"
    let dependencies ← match closure env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueBodies : List String := []
    let mut rows : Array Json := #[]
    for n in dependencies.toList do
      let some c := env.find? n | throwError "kinematic dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial kinematic dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved kinematic axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable kinematic dependency body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
      | _ => pure ()
    for n in owned do
      let some c := env.find? n | throwError "kinematic declaration disappeared: {n}"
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
      "Navier.FreeSurface.ResidualRational.positive_spec",
      "Navier.FreeSurface.ResidualRational.new_spec",
      "Navier.FreeSurface.ResidualRational.new_success_iff",
      "Navier.FreeSurface.ResidualRational.new_refusal_iff",
      "Navier.FreeSurface.ResidualRational.numerator_accessor",
      "Navier.FreeSurface.ResidualRational.denominator_accessor",
      "Navier.FreeSurface.ResidualKinematic.kinematic_numerator_body_spec",
      "Navier.FreeSurface.ResidualKinematic.kinematic_numerator_loop_spec",
      "Navier.FreeSurface.ResidualKinematic.kinematic_numerator_spec",
      "Navier.FreeSurface.ResidualKinematic.kinematic_numerator_raw_spec",
      "Navier.FreeSurface.ResidualKinematic.kinematic_numerator_terminal",
      "Navier.FreeSurface.ResidualKinematic.kinematic_numerator_body_total",
      "Navier.FreeSurface.ResidualKinematic.kinematic_numerator_loop_total",
      "Navier.FreeSurface.ResidualKinematic.kinematic_spec",
      "Navier.FreeSurface.ResidualKinematic.kinematic_total",
      "Navier.FreeSurface.ResidualKinematic.kinematic_success",
      "Navier.FreeSurface.ResidualKinematic.kinematic_refusal_stage",
      "Navier.FreeSurface.ResidualKinematicIntegral.kinematic_square_success",
      "Navier.FreeSurface.ResidualKinematicIntegral.kinematic_affine_integral_success",
      "Navier.FreeSurface.ResidualKinematicIntegral.source_integral_of_endpoint_facts",
      "Navier.FreeSurface.ResidualKinematicIntegral.source_kinematic_integral_success",
      "Navier.FreeSurface.ResidualKinematicIntegral.vectors_of_endpoint_facts",
      "Navier.FreeSurface.ResidualContext.context_new_meaning",
      "Navier.FreeSurface.ResidualContext.context_new_kinematic_facts",
      "Navier.FreeSurface.ResidualContext.endpoint_source_success",
      "Navier.FreeSurface.ResidualKinematicRegressions.zero_denominator_zero_numerator_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.negative_zero_refusal_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.canonical_zero_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.positive_unreduced_ratio_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.terminal_noncanonical_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.exact_quadratic_time_weights",
      "Navier.FreeSurface.ResidualKinematicRegressions.both_phases_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.earlier_rate_capacity_before_zero_denominator_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.minimum_signed_endpoint_decode_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.product_refusal_and_loop_propagation_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.scale_refusal_with_cancellation_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.accumulator_refusal_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.minimum_signed_endpoints_kinematic_source",
      "Navier.FreeSurface.ResidualKinematicRegressions.zero_kinematic_wrapper_source",
      "NavierFreeSurfaceResidualSource.free_surface.residual.positive",
      "NavierFreeSurfaceResidualSource.free_surface.residual.NonnegativeRational.new",
      "NavierFreeSurfaceResidualSource.free_surface.residual.NonnegativeRational.impl.numerator",
      "NavierFreeSurfaceResidualSource.free_surface.residual.NonnegativeRational.impl.denominator",
      "NavierFreeSurfaceResidualSource.free_surface.residual.kinematic_numerator_loop.body",
      "NavierFreeSurfaceResidualSource.free_surface.residual.kinematic_numerator_loop",
      "NavierFreeSurfaceResidualSource.free_surface.residual.kinematic_numerator",
      "NavierFreeSurfaceResidualSource.free_surface.residual.kinematic",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.new",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Context.endpoint",
      "NavierFreeSurfaceResidualSource.free_surface.residual.product2",
      "NavierFreeSurfaceResidualSource.free_surface.residual.square",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Q48",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.from_word",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.add",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.subtract",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale_word",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.multiply",
      "Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.source_kinematic_square_integral"
      ] : List String).map String.toName
    for n in contacts do
      unless dependencies.contains n do throwError "missing kinematic source contact: {n}"
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned", Json.arr rows),
      ("closure_count", toJson dependencies.size),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueBodies),
      ("contacts", toJson (contacts.map Name.toString)),
      ("scope", toJson "Guarded source rationals and actual kinematic body/loop/wrappers with exact checked arithmetic and affine-square algebra. The physical receipt square follows from actual Context.new and both native endpoint calls; whole evaluator and native terminal authority remain separate.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_KINEMATIC_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "kinematic audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_kinematic

end Navier.FreeSurface.ResidualKinematicAudit
