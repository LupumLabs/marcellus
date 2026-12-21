import Lean
import Navier.FreeSurface.ResidualFinishRegressions

/-! Owned declaration, type/value/kernel, axiom, opaque-body and source-contact audit of raw completion. Auditor implementation has no semantic authority. -/

namespace Navier.FreeSurface.ResidualFinishAudit

open Lean Elab Command

set_option maxHeartbeats 10000000

private def references (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private def closure (edges : ConstantInfo → NameSet) (env : Environment) (fuel : Nat) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    match fuel with
    | 0 => .error "finish dependency audit exhausted its finite traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure edges env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing finish dependency: {n}"
        | some c => closure edges env fuel ((edges c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_finish" : command

elab_rules : command
  | `(#audit_residual_finish) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualFinish", "Navier.FreeSurface.ResidualFinishRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty finish source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing finish source module: {moduleName}"
    let dependencies ← match closure references env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let kernel ← match closure ConstantInfo.getUsedConstantsAsSet env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    for n in dependencies.toList do
      unless kernel.contains n do throwError "kernel inventory omitted explicit type/value dependency: {n}"
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for n in kernel.toList do
      let some c := env.find? n | throwError "missing kernel dependency: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial kernel dependency: {n}"
      if let .axiomInfo _ := c then
        unless allowed.contains n do throwError "unapproved kernel axiom: {n}"
    let mut axioms : List String := []
    let mut opaqueBodies : List String := []
    let mut rows : Array Json := #[]
    for n in dependencies.toList do
      let some c := env.find? n | throwError "finish dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial finish dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved finish axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable finish dependency body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
      | _ => pure ()
    for n in owned do
      let some c := env.find? n | throwError "finish declaration disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial owned semantic declaration: {n}"
      if let .axiomInfo _ := c then throwError "owned semantic axiom: {n}"
      match c with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {n}"
      | _ => pure ()
      let actualAxioms ← collectAxioms n
      for axiomName in actualAxioms do
        unless allowed.contains axiomName do throwError "unapproved collected kernel axiom in {n}: {axiomName}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      rows := rows.push (Json.mkObj [
        ("name", toJson n.toString), ("statement", toJson statement.pretty),
        ("kernel_axioms", toJson (actualAxioms.toList.map Name.toString)),
        ("value_available", toJson (c.value? (allowOpaque := true)).isSome),
        ("kernel_constants", toJson (c.getUsedConstantsAsSet.toList.map Name.toString)),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match c.value? (allowOpaque := true) with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let contacts := ([
      "Navier.FreeSurface.ResidualFinish.auxiliary_clone",
      "Navier.FreeSurface.ResidualFinish.receipt_accessor",
      "Navier.FreeSurface.ResidualFinish.mode_accessor",
      "Navier.FreeSurface.ResidualFinish.auxiliary_accessor",
      "Navier.FreeSurface.ResidualFinish.lower_accessor",
      "Navier.FreeSurface.ResidualFinish.upper_accessor",
      "Navier.FreeSurface.ResidualFinish.kinematic_accessor",
      "Navier.FreeSurface.ResidualFinish.checked_signed_spec",
      "Navier.FreeSurface.ResidualFinish.constants_exist",
      "Navier.FreeSurface.ResidualFinish.success_path_iff",
      "Navier.FreeSurface.ResidualFinish.refusal_path_iff",
      "Navier.FreeSurface.ResidualFinish.finish_total",
      "Navier.FreeSurface.ResidualFinish.finish_success",
      "Navier.FreeSurface.ResidualFinish.finish_refusal",
      "Navier.FreeSurface.ResidualFinish.finish_spec",
      "Navier.FreeSurface.ResidualFinish.time_ratio_192",
      "Navier.FreeSurface.ResidualFinish.integrated_center_normalized",
      "Navier.FreeSurface.ResidualFinish.correction_normalized",
      "Navier.FreeSurface.ResidualFinishRegressions.zero_completion_source",
      "Navier.FreeSurface.ResidualFinishRegressions.negative_center_source",
      "Navier.FreeSurface.ResidualFinishRegressions.both_phase_time_factor_source",
      "Navier.FreeSurface.ResidualFinishRegressions.moment_refusal_source",
      "Navier.FreeSurface.ResidualFinishRegressions.time_integral_refusal_preserved",
      "Navier.FreeSurface.ResidualFinishRegressions.arbitrary_seed_time_integral_control",
      "Navier.FreeSurface.ResidualFinishRegressions.negative_zero_guard_source",
      "Navier.FreeSurface.ResidualFinishRegressions.zero_denominator_guard_source",
      "Navier.FreeSurface.ResidualFinishRegressions.alpha_zero_never_succeeds",
      "Navier.FreeSurface.ResidualFinishRegressions.kinematic_refusal_source",
      "Navier.FreeSurface.ResidualFinishRegressions.zero_density_guard_precedes_defect",
      "Navier.FreeSurface.ResidualFinishRegressions.overflow_before_cancellation_source",
      "Navier.FreeSurface.ResidualFinishRegressions.doubled_refusal_preserved",
      "Navier.FreeSurface.ResidualFinishRegressions.source_accessor_preservation",
      "NavierFreeSurfaceResidualSource.free_surface.residual.finish_completion",
      "NavierFreeSurfaceResidualSource.free_surface.residual.product2",
      "NavierFreeSurfaceResidualSource.free_surface.residual.product3",
      "NavierFreeSurfaceResidualSource.free_surface.residual.product4",
      "NavierFreeSurfaceResidualSource.free_surface.residual.checked",
      "NavierFreeSurfaceResidualSource.free_surface.residual.time_pair",
      "NavierFreeSurfaceResidualSource.free_surface.residual.kinematic",
      "NavierFreeSurfaceResidualSource.free_surface.residual.NonnegativeRational.new",
      "NavierFreeSurfaceResidualSource.free_surface.residual.AuxiliaryQ48.Insts.CoreCloneClone.clone",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Completion.impl.receipt",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Completion.impl.mode",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Completion.impl.auxiliary",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Completion.impl.momentum_lower",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Completion.impl.momentum_upper",
      "NavierFreeSurfaceResidualSource.free_surface.residual.Completion.impl.kinematic_square",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale_word",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.subtract",
      "NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.add"
      ] : List String).map String.toName
    for n in contacts do
      unless dependencies.contains n do throwError "missing finish source contact: {n}"
    let terminals : List (String × List String) := [
      ("Navier.FreeSurface.ResidualFinish.finish_total", [
        "Navier.FreeSurface.ResidualMoment.time_pair_spec",
        "Navier.FreeSurface.ResidualContext.product4_spec",
        "Navier.FreeSurface.ResidualRational.new_spec",
        "Navier.FreeSurface.ResidualKinematic.kinematic_spec"]),
      ("Navier.FreeSurface.ResidualFinish.finish_success", [
        "Navier.FreeSurface.ResidualMoment.time_pair_success",
        "Navier.FreeSurface.ResidualArithmetic.signed_subtract_spec",
        "Navier.FreeSurface.ResidualArithmetic.signed_scale_spec",
        "Navier.FreeSurface.ResidualRational.new_success",
        "Navier.FreeSurface.ResidualKinematic.kinematic_spec"]),
      ("Navier.FreeSurface.ResidualFinish.finish_refusal", [
        "Navier.FreeSurface.ResidualFinish.FailurePath",
        "Navier.FreeSurface.ResidualFinish.refusal_path_iff"]),
      ("Navier.FreeSurface.ResidualFinishRegressions.negative_center_source", [
        "Navier.FreeSurface.ResidualFinish.finish_success",
        "Navier.FreeSurface.ResidualKinematicRegressions.zero_kinematic_wrapper_source"])]
    let mut terminalRows : Array Json := #[]
    for (terminal, needed) in terminals do
      let terminalClosure ← match closure references env 6000000 [terminal.toName] with
        | .ok names => pure names
        | .error error => throwError error
      for target in needed do
        unless terminalClosure.contains target.toName do throwError "missing terminal proof contact: {terminal} -> {target}"
      terminalRows := terminalRows.push (Json.mkObj [
        ("terminal", toJson terminal), ("closure_count", toJson terminalClosure.size),
        ("required_proof_contacts", toJson needed)])
    let mut graph : Array Json := #[]
    for n in kernel.toList do
      let some c := env.find? n | throwError "graph node disappeared: {n}"
      graph := graph.push (Json.mkObj [
        ("name", toJson n.toString),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match c.value? (allowOpaque := true) with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => [])),
        ("kernel_constants", toJson (c.getUsedConstantsAsSet.toList.map Name.toString))])
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned", Json.arr rows),
      ("closure_count", toJson dependencies.size),
      ("kernel_closure_count", toJson kernel.size),
      ("kernel_dependencies", toJson (kernel.toList.map Name.toString)),
      ("complete_graph", Json.arr graph), ("terminals", Json.arr terminalRows),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueBodies),
      ("contacts", toJson (contacts.map Name.toString)),
      ("scope", toJson "Raw finish_completion and exact copied/accessor fields, unconditional outer totality, ordered checked refusal, successful signed integrated center and full defect correction, separate kinematic wrapper, normalized time scaling and bound ordering. Named controls distinguish arbitrary helper seeds/conditional prefixes from public reachability. No physical residual meaning, evaluator terminal, native or runtime authority. Elaboration auditor is outside semantic roots; independent provider qualification is separate.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_FINISH_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "moment audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_finish

end Navier.FreeSurface.ResidualFinishAudit
