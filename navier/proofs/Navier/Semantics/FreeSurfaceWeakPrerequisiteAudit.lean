import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceWeakIntervalRegressions
import Navier.Semantics.FreeSurfaceTriadTestClosure

/-! Private prerequisite guards only. The frozen triad core is imported as a
custody contact, but this module asserts no bridge from weak H1 to its work
bound, no smooth-density equivalence, and no native qualification.
-/
namespace Navier.Semantics.FreeSurfaceWeakPrerequisiteAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeakInterval",
    "Navier.Semantics.FreeSurfaceWeakTrace",
    "Navier.Semantics.FreeSurfaceWeakIntervalRegressions"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty weak prerequisite inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial weak prerequisite: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in weak prerequisite: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
  logInfo m!"private weak prerequisite guard PASS: {owned.length} declarations; no weak-slab admission or native qualification claimed"

end Navier.Semantics.FreeSurfaceWeakPrerequisiteAudit
