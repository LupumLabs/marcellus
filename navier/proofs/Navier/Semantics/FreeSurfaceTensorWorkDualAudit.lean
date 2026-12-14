import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceTensorWorkDualHistory

/-! Exact declaration and standard-axiom inventory for the full compatible
weak-test tensor dual and actual old-triad history. No provider path, external
state or source-code text is consulted by this portable kernel-side audit. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

run_cmd do
  let env ← getEnv
  let modules : List String := [
    "Navier.Semantics.FreeSurfaceTensorWorkDual",
    "Navier.Semantics.FreeSurfaceTensorWorkDualHistory"]
  let actual := (env.header.moduleNames.toList.map Name.toString).filter
    (·.startsWith "Navier.Semantics.FreeSurfaceTensorWorkDual")
  unless actual.mergeSort (· ≤ ·)==modules.mergeSort (· ≤ ·) do
    throwError "tensor dual imported-module mismatch: {actual}"
  let selected := env.header.moduleNames.map fun name => modules.contains name.toString
  let owned := (env.constants.toList.filterMap fun (name,info) => do
    let index ← env.getModuleIdxFor? name
    if selected[index.toNat]! then some (name,info) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless owned.length==60 do throwError "tensor dual declaration census mismatch: {owned.length} != 60"
  let standard : List Name := [``Classical.choice,``Quot.sound,``propext]
  for (name,info) in owned do
    if info.isUnsafe || info.isPartial then throwError "unsafe/partial tensor dual declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "axiom in tensor dual source: {name}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque:=true)).isSome do throwError "tensor dual declaration lacks value: {name}"
    | _ => pure ()
    let axioms := (←Lean.collectAxioms name).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all standard.contains do throwError "unexpected tensor dual axiom: {name}: {axioms}"
    logInfo m!"tensor dual owned declaration: {name}; axioms={axioms}"
  let frontiers : List Name := [
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.normalization_nonneg,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualScale_nonneg,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualScale_sq,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.tensorSquared_eq,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.tensorAction_sub,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.tensorAction_zero_of_dissipation_zero,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.tensorAction_abs_le,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.tensorAction_sub_abs_le,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.quotientValues_nonempty,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.quotient_le_tensorSquared,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.quotientValues_bddAbove,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualSquared_nonneg,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualSquared_le_tensorSquared,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.admitted_quotient_le,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_nonneg,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_sq,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.tensorAction_sq_le_dualSquared,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.tensorAction_abs_le_dualNorm,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_le_of_action_bound,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_le_tensorNorm,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_le_add,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_abs_sub_le,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_lipschitz,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualNorm_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualSquared_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualSquared_history_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualSquared_history_measurable,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualSquared_history_integrable,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.dualSquared_history_aestronglyMeasurable,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.signedTensor_quotientValues,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.signedTensor_dualSquared,
    ``Navier.Semantics.FreeSurfaceTensorWorkDual.original_dualIntegrand_aestronglyMeasurable,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.timeCoefficient_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.completeTensor_time_expansion,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.completeTensorL2_time_expansion,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.completeTensorL2_affine_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.completeTensorL2_history_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.signedTensor_history_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.original_dualIntegrand_continuous,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.original_dualIntegrand_measurable,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.original_dualIntegrand_aestronglyMeasurable,
    ``Navier.Semantics.FreeSurfaceTensorWorkDualHistory.original_dualIntegrand_integrable]
  unless frontiers.length==42 do throwError "tensor dual public theorem census mismatch: {frontiers.length} != 42"
  for name in frontiers do
    let axioms := (←Lean.collectAxioms name).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms==standard do throwError "public theorem exact axiom mismatch: {name}: {axioms}"
  logInfo m!"tensor dual audit PASS: {modules.length} exact modules, {owned.length} safe declarations, {frontiers.length} public theorems with exact standard-three axioms"
