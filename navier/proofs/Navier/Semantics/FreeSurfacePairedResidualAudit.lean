import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfacePairedResidualRegressions

/-! Portable exhaustive safety/body/axiom audit for the weak-linear and paired
residual slice. No private output path or environment variable is required.
Frozen providers and any future Rust source correspondence have separate scope. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

run_cmd do
  let env ← getEnv
  let modules : List String := [
    "Navier.Semantics.FreeSurfaceWeakLinear",
    "Navier.Semantics.FreeSurfacePairedResidual",
    "Navier.Semantics.FreeSurfacePairedResidualRegressions"]
  unless modules.length==3 do throwError "paired-residual module census mismatch"
  let imported := (env.header.moduleNames.toList.map Name.toString).filter fun name =>
    name.startsWith "Navier.Semantics.FreeSurfaceWeakLinear" ||
      name.startsWith "Navier.Semantics.FreeSurfacePairedResidual"
  unless imported.mergeSort (· ≤ ·)==modules.mergeSort (· ≤ ·) do
    throwError "paired-residual imported-module census mismatch: {imported}"
  let selected := env.header.moduleNames.map fun name => modules.contains name.toString
  let owned := (env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if selected[index.toNat]! then some (name,info) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless !owned.isEmpty do throwError "empty paired-residual declaration inventory"
  unless owned.length==90 do
    throwError "paired-residual declaration census mismatch: {owned.length} != 90"
  let standard : List Name := [``Classical.choice,``Quot.sound,``propext]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial paired-residual declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in paired-residual slice: {name}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do
        throwError "missing paired-residual body: {name}"
    | _ => throwError "unexpected paired-residual declaration kind: {name}"
    let collected ← Lean.collectAxioms name
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all standard.contains do
      throwError "unapproved paired-residual axiom closure: {name}: {axioms}"
  let frontiers : List Name := [
    ``Navier.Semantics.FreeSurfaceWeakLinear.combine_compatible,
    ``Navier.Semantics.FreeSurfaceWeakLinear.action_combine,
    ``Navier.Semantics.FreeSurfacePairedResidual.dualSquared_le_residual,
    ``Navier.Semantics.FreeSurfacePairedResidual.paired_bounds,
    ``Navier.Semantics.FreeSurfacePairedResidual.zero_residual_exact,
    ``Navier.Semantics.FreeSurfacePairedResidual.young_paired_bounds,
    ``Navier.Semantics.FreeSurfacePairedResidual.tensor_residual_bound,
    ``Navier.Semantics.FreeSurfacePairedResidualRegressions.exact_representer_endpoint,
    ``Navier.Semantics.FreeSurfacePairedResidualRegressions.overshoot_paired_interval,
    ``Navier.Semantics.FreeSurfacePairedResidualRegressions.overshoot_nonzero_residual,
    ``Navier.Semantics.FreeSurfacePairedResidualRegressions.overshoot_rejects_zero_radius,
    ``Navier.Semantics.FreeSurfacePairedResidualRegressions.overshoot_strict_triangle_improvement,
    ``Navier.Semantics.FreeSurfacePairedResidualRegressions.overshoot_young_interval]
  unless frontiers.length==13 do throwError "paired-residual frontier census mismatch"
  for name in frontiers do
    let collected ← Lean.collectAxioms name
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms==standard do
      throwError "paired-residual exact frontier axiom mismatch: {name}: {axioms}"
  logInfo m!"portable paired-residual audit PASS: {modules.length} modules, {owned.length} safe body-backed declarations; {frontiers.length} exact standard-axiom frontiers"
