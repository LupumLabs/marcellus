import Lean.Util.CollectAxioms
import Navier.IntegratedFirstEventSource.Principal
import Navier.Tunnel.FirstEvent.IntRegressions

/-! Axiom audit from the emitted integrated checker through the first-finish theorem. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := [`Navier.Tunnel.FirstEvent.Integrated, `Navier.Tunnel.FirstEvent.ReferenceTransfer,
    `Navier.Tunnel.FirstEvent.IntRegressions, `Navier.IntegratedFirstEventSource.Soundness,
    `Navier.IntegratedFirstEventSource.Principal]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for moduleName in modules do
    let some index := env.getModuleIdx? moduleName |
      throwError "Missing integrated first-event module {moduleName}"
    let declarations := env.header.moduleData[index.toNat]!.constants
    if declarations.isEmpty then
      throwError "No declarations in integrated first-event module {moduleName}"
    for info in declarations do
      let declName := info.name
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial integrated first-event declaration {declName}"
      if let .axiomInfo _ := info then
        throwError "New axiom in integrated first-event formalization {declName}"
      for dependency in ← Lean.collectAxioms declName do
        unless allowed.contains dependency do
          throwError "Unexpected axiom {dependency} in {declName}"
    count := count + declarations.size
  logInfo m!"Integrated first-event axiom audit passed for {count} declarations"
