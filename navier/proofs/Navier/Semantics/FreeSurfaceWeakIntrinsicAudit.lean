import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceWeakIntrinsicRegressions

/-! Exact guards for intrinsic projection traces and weak-field admission.
The accepted scalar FTC, physical/C1, and horizontal separation providers
retain their independent custody and guard receipts.
-/
namespace Navier.Semantics.FreeSurfaceWeakIntrinsicAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeakIntrinsicTrace",
    "Navier.Semantics.FreeSurfaceWeakIntrinsicRegressions"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty intrinsic weak-trace inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial intrinsic weak-trace declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in intrinsic weak trace: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
  logInfo m!"private intrinsic weak-trace guard PASS: {owned.length} declarations; ordinary projection traces admit arbitrary periodic weak fields"

end Navier.Semantics.FreeSurfaceWeakIntrinsicAudit
