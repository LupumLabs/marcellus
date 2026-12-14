import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfacePairedWorkLowerTest

/-! Exhaustive standard-axiom guards for this paired-work mathematical slice.
The frozen weak-work and exact-moment providers retain their own audit scope. -/
namespace Navier.Semantics.FreeSurfacePairedWorkAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfacePairedWork",
    "Navier.Semantics.FreeSurfacePairedWorkDual",
    "Navier.Semantics.FreeSurfacePairedWorkTime",
    "Navier.Semantics.FreeSurfacePairedWorkRegressions",
    "Navier.Semantics.FreeSurfacePairedWorkLowerTest"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty paired-work inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial paired-work declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in paired work: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
    logInfo m!"paired-work guarded declaration: {name}"
  logInfo m!"paired-work guard PASS: {owned.length} declarations; actual weak action and half-budget adapter"

end Navier.Semantics.FreeSurfacePairedWorkAudit
