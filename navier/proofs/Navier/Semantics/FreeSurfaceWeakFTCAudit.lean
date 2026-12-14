import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceWeakFTCRegressions
import Navier.Semantics.FreeSurfaceTriadTestClosure

/-! Guards for the scalar converse FTC prerequisites. The frozen triad core
is a custody contact only: these scalar results assert no periodic-slab
admission, density identification, or native qualification.
-/
namespace Navier.Semantics.FreeSurfaceWeakFTCAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

run_cmd do
  let env ← getEnv
  let modules := [
    "Navier.Semantics.FreeSurfaceWeakTestPrimitive",
    "Navier.Semantics.FreeSurfaceWeakConstant",
    "Navier.Semantics.FreeSurfaceWeakPrimitive",
    "Navier.Semantics.FreeSurfaceWeakFTC",
    "Navier.Semantics.FreeSurfaceWeakFTCRegressions"]
  let owned := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if modules.contains env.header.moduleNames[index.toNat]!.toString then
      some (name, info)
    else none
  unless !owned.isEmpty do throwError "empty scalar weak FTC inventory"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial scalar weak FTC declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in scalar weak FTC: {name}"
    | _ => pure ()
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {name}"
  logInfo m!"private scalar weak FTC guard PASS: {owned.length} declarations; no weak-slab admission or native qualification claimed"

end Navier.Semantics.FreeSurfaceWeakFTCAudit
