import Lean.Util.CollectAxioms
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.Budget
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.EmptyLayoutControl
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.PhysicalTarget
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.QuotientControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.SchurControl

/-! Axiom audit for the frozen-repair certificates and adversarial controls. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := [
    `Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.Budget,
    `Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.EmptyLayoutControl,
    `Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.PhysicalTarget,
    `Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.Quotient,
    `Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.QuotientControls,
    `Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.SchurControl,
    `Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.TraceCertificate]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for moduleName in modules do
    let some index := env.getModuleIdx? moduleName |
      throwError "Missing frozen-repair module {moduleName}"
    let declarations := env.header.moduleData[index.toNat]!.constants
    if declarations.isEmpty then
      throwError "No declarations in frozen-repair module {moduleName}"
    for info in declarations do
      let declName := info.name
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial declaration {declName}"
      if let .axiomInfo _ := info then
        throwError "New axiom {declName}"
      for dependency in ← Lean.collectAxioms declName do
        unless allowed.contains dependency do
          throwError "Unexpected axiom {dependency} in {declName}"
    count := count + declarations.size
  logInfo m!"Frozen-repair axiom audit passed for {count} declarations"
