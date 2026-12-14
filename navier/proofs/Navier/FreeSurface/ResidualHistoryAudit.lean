import Lean
import Navier.FreeSurface.ResidualHistoryRegressions

/-! Focused new-module and terminal proof audit. This reporting command carries
no semantic authority and does not recertify the inherited provider family. -/

namespace Navier.FreeSurface.ResidualHistoryAudit

open Lean Elab Command

set_option maxHeartbeats 10000000

private def references (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private def closure (edges : ConstantInfo → NameSet) (env : Environment) (fuel : Nat)
    (pending : List Name) (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    match fuel with
    | 0 => .error "finite history dependency audit exhausted its traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure edges env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing finite history dependency: {n}"
        | some c => closure edges env fuel ((edges c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_history" : command

elab_rules : command
  | `(#audit_residual_history) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualHistory", "Navier.FreeSurface.ResidualHistoryRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing finite history source module: {moduleName}"
    let explicit ← match closure references env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let kernel ← match closure ConstantInfo.getUsedConstantsAsSet env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    for n in explicit.toList do
      unless kernel.contains n do throwError "kernel inventory omitted finite history type/value dependency: {n}"
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueBodies : List String := []
    for n in kernel.toList do
      let some c := env.find? n | throwError "finite history kernel dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial finite history kernel dependency: {n}"
      if let .axiomInfo _ := c then
        unless allowed.contains n do throwError "unapproved finite history kernel axiom: {n}"
        axioms := n.toString :: axioms
    for n in explicit.toList do
      let some c := env.find? n | throwError "finite history explicit dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial finite history explicit dependency: {n}"
      if let .opaqueInfo _ := c then
        unless (c.value? (allowOpaque := true)).isSome do throwError "unavailable finite history opaque body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
    let mut rows : Array Json := #[]
    for n in owned do
      let some c := env.find? n | throwError "finite history declaration disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial finite history declaration: {n}"
      if let .axiomInfo _ := c then throwError "owned finite history axiom: {n}"
      match c with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do throwError "owned finite history body unavailable: {n}"
      | _ => pure ()
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      rows := rows.push (Json.mkObj [
        ("name", toJson n.toString), ("statement", toJson statement.pretty),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match c.value? (allowOpaque := true) with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let terminals : List (String × List String) := [
      ("Navier.FreeSurface.ResidualHistory.HistoryCalls.completionMomentum_returned", [
        "Navier.FreeSurface.ResidualHistory.SuccessfulStep.frequency_eq",
        "Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate",
        "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.ReceiptHistory.completionMomentum",
        "NavierFreeSurfaceResidualSource.free_surface.residual.check_completion",
        "NavierFreeSurfaceResidualSource.free_surface.residual.mode_square",
        "NavierFreeSurfaceResidualSource.free_surface.residual.Context.new",
        "NavierFreeSurfaceResidualSource.free_surface.residual.Context.curvature",
        "NavierFreeSurfaceResidualSource.free_surface.residual.phase_data",
        "NavierFreeSurfaceResidualSource.free_surface.residual.finish_completion"]),
      ("Navier.FreeSurface.ResidualHistory.HistoryCalls.completionKinematic_returned", [
        "Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate",
        "Navier.FreeSurface.ResidualCompletionIntegral.source_kinematic_integral_success",
        "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.ReceiptHistory.completionKinematic",
        "Navier.Semantics.FreeSurfaceWeightedCandidateComparison.kinematicSquareUpper",
        "Navier.Semantics.FreeSurfaceCellCertificate.step",
        "Navier.Semantics.FreeSurfaceModeStateSpace.heightScale",
        "NavierFreeSurfaceResidualSource.free_surface.residual.kinematic"]),
      ("Navier.FreeSurface.ResidualHistory.HistoryCalls.modal_bound", [
        "Navier.FreeSurface.ResidualHistory.HistoryCalls.completionMomentum_eq",
        "Navier.FreeSurface.ResidualHistory.HistoryCalls.completionKinematic_eq",
        "Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate",
        "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.receipt_modal_bound",
        "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.ReceiptHistory.mismatch",
        "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.ReceiptHistory.before",
        "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.ReceiptHistory.jumps"]),
      ("Navier.FreeSurface.ResidualHistory.finite_weighted_error_sq", [
        "Navier.FreeSurface.ResidualHistory.HistoryCalls.modal_bound",
        "Navier.Semantics.FreeSurfaceWeightedStateSpace.weight",
        "Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate"]),
      ("Navier.FreeSurface.ResidualHistoryRegressions.public_zero_mode_refuses", [
        "Navier.FreeSurface.ResidualCompletion.zero_mode_refusal",
        "NavierFreeSurfaceResidualSource.free_surface.residual.check_completion"]),
      ("Navier.FreeSurface.ResidualHistoryRegressions.public_minimum_mode_eligible", [
        "Navier.FreeSurface.ResidualContext.mode_square_spec",
        "NavierFreeSurfaceResidualSource.free_surface.residual.mode_square"]),
      ("Navier.FreeSurface.ResidualHistoryRegressions.returned_zero_kinematic", [
        "Navier.FreeSurface.ResidualCompletionIntegral.check_source_certificate",
        "Navier.FreeSurface.ResidualRational.ZeroNormalized"])]
    let forbidden : List Name := ([
      "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.CompletionSummability",
      "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.ReceiptSummability",
      "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.Accounting",
      "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.completionAccounting",
      "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.completionState",
      "Navier.Semantics.FreeSurfaceWeightedCandidateHistory.assembled_error_tail"] : List String).map String.toName
    let mut terminalRows : Array Json := #[]
    for (terminal, needed) in terminals do
      let terminalClosure ← match closure references env 6000000 [terminal.toName] with
        | .ok names => pure names
        | .error error => throwError error
      for target in needed do
        unless terminalClosure.contains target.toName do throwError "missing finite history terminal contact: {terminal} -> {target}"
      for target in forbidden do
        if terminalClosure.contains target then throwError "finite history terminal reached countable accounting or tail API: {terminal} -> {target}"
      terminalRows := terminalRows.push (Json.mkObj [
        ("terminal", toJson terminal), ("closure_count", toJson terminalClosure.size),
        ("required_contacts", toJson needed), ("forbidden_countable_accounting_contacts_absent", toJson true)])
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned", Json.arr rows),
      ("explicit_closure_count", toJson explicit.size), ("kernel_closure_count", toJson kernel.size),
      ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueBodies),
      ("terminals", Json.arr terminalRows),
      ("scope", toJson "Focused new finite source-history adapter closure and terminal contacts. Original receipts, exact signed coordinates, actual successful returns, internally derived completion certificates, exact returned momentum and scaled kinematic sums, and finite weighted physical error bounds. No countable accounting/tail construction; no new public success fixture, private-helper reachability, runtime replay, or independent provider qualification.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_HISTORY_AUDIT") then
      unless path.startsWith "/private/tmp/navier-residual-history-" do
        throwError "finite history audit output must remain in its private internal-disk tree"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_history

end Navier.FreeSurface.ResidualHistoryAudit
