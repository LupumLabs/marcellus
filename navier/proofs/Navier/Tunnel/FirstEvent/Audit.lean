import Lean.Util.CollectAxioms
import Navier.FirstEventSource.Checks
import Navier.FirstEventSource.Principal
import Navier.Tunnel.FirstEvent.Regressions

/-! Axiom audit from the emitted first-event checker through its physical fixture. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := [`Navier.Tunnel.FirstEvent.Certificate, `Navier.Tunnel.FirstEvent.Path,
    `Navier.Tunnel.FirstEvent.Theorem, `Navier.Tunnel.FirstEvent.EmptyCorridor,
    `Navier.Tunnel.FirstEvent.Regressions, `Navier.FirstEventSource.Soundness,
    `Navier.FirstEventSource.Checks, `Navier.FirstEventSource.Principal]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for moduleName in modules do
    let some index := env.getModuleIdx? moduleName |
      throwError "Missing first-event module {moduleName}"
    let declarations := env.header.moduleData[index.toNat]!.constants
    if declarations.isEmpty then
      throwError "No declarations in first-event module {moduleName}"
    for info in declarations do
      let declName := info.name
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial first-event declaration {declName}"
      if let .axiomInfo _ := info then
        throwError "New axiom in first-event formalization {declName}"
      for dependency in ← Lean.collectAxioms declName do
        unless allowed.contains dependency do
          throwError "Unexpected axiom {dependency} in {declName}"
    count := count + declarations.size
  logInfo m!"First-event axiom audit passed for {count} declarations"
