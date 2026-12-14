import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceWeakTimeRegressions

/-! Exhaustive declaration guards for the natural energy-time adapter and
its scalar/edge regressions. Accepted spatial and exact-budget providers are
separately frozen; this checks every newly owned mathematical declaration.
-/
namespace Navier.Semantics.FreeSurfaceWeakTimeAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeakTimeCauchy",
    "Navier.Semantics.FreeSurfaceWeakTimeWork",
    "Navier.Semantics.FreeSurfaceWeakTimeRegressions"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty natural weak-time inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial natural weak-time declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in natural weak time: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
    logInfo m!"natural weak-time guarded declaration: {name}"
  logInfo m!"private natural weak-time guard PASS: {owned.length} declarations; no Jet continuity premise"

end Navier.Semantics.FreeSurfaceWeakTimeAudit
