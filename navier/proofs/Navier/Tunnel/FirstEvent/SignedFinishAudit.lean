import Lean.Util.CollectAxioms
import Navier.Tunnel.FirstEvent.SignedFinishRegressions

/-! Axiom audit for the signed finish transfer and its exact controls. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := [`Navier.Tunnel.FirstEvent.SignedFinish, `Navier.Tunnel.FirstEvent.SignedTransfer,
    `Navier.Tunnel.FirstEvent.SignedFinishRegressions]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for moduleName in modules do
    let some index := env.getModuleIdx? moduleName |
      throwError "Missing signed finish module {moduleName}"
    let declarations := env.header.moduleData[index.toNat]!.constants
    if declarations.isEmpty then
      throwError "No declarations in signed finish module {moduleName}"
    for info in declarations do
      let declName := info.name
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial signed finish declaration {declName}"
      if let .axiomInfo _ := info then
        throwError "New axiom in signed finish formalization {declName}"
      for dependency in ← Lean.collectAxioms declName do
        unless allowed.contains dependency do
          throwError "Unexpected axiom {dependency} in {declName}"
    count := count + declarations.size
  logInfo m!"Signed finish axiom audit passed for {count} declarations"
