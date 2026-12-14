import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceWeakHorizontalRegressions

/-! Fresh transitive axiom and declaration-safety guard for the horizontal prerequisites. -/
namespace Navier.Semantics.FreeSurfaceWeakHorizontalAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeakHorizontalPeriodization",
    "Navier.Semantics.FreeSurfaceWeakHorizontalSeparation",
    "Navier.Semantics.FreeSurfaceWeakHorizontalRegressions"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty horizontal prerequisite inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial horizontal prerequisite declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in horizontal prerequisites: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
  for (name, _) in owned do logInfo m!"horizontal owned declaration: {name}"
  logInfo m!"private horizontal guard PASS: {owned.length} declarations; only propext/Classical.choice/Quot.sound allowed"

end Navier.Semantics.FreeSurfaceWeakHorizontalAudit
