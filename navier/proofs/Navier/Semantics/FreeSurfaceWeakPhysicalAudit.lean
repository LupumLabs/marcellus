import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceWeakSmoothEmbedding

/-! Guards for actual stress Green, physical work, and the concrete original
C1 embedding. General ordinary-trace separation is outside this checkpoint.
-/
namespace Navier.Semantics.FreeSurfaceWeakPhysicalAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeakStressGreen",
    "Navier.Semantics.FreeSurfaceWeakPhysicalWork",
    "Navier.Semantics.FreeSurfaceWeakSmoothEmbedding"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty weak physical-work inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial weak physical-work declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in weak physical work: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
  logInfo m!"private weak physical-work guard PASS: {owned.length} declarations; general ordinary-trace separation remains unproved"

end Navier.Semantics.FreeSurfaceWeakPhysicalAudit
