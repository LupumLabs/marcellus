import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceWeakSlabGreen

/-! Guards for the concrete L2 moment and independent projected weak-derivative
prerequisites. No completed physical-work admission or ordinary-trace separation
is asserted by this checkpoint.
-/
namespace Navier.Semantics.FreeSurfaceWeakSlabAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeakDepthGreen",
    "Navier.Semantics.FreeSurfaceWeakSlabLift",
    "Navier.Semantics.FreeSurfaceWeakSlabMoments",
    "Navier.Semantics.FreeSurfaceWeakPeriodic",
    "Navier.Semantics.FreeSurfaceWeakSlabGreen"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty projected weak-slab inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial projected weak-slab declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in projected weak-slab prerequisites: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
  logInfo m!"private projected weak-slab guard PASS: {owned.length} declarations; ordinary trace separation and physical-work admission remain unproved"

end Navier.Semantics.FreeSurfaceWeakSlabAudit
