import Lean.Util.CollectAxioms
import Navier.ObservationCertificates.GuardedVariance

/-! Audit the declarations of the guarded variance contract. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns := `Navier.ObservationCertificates.GuardedVariance
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for moduleName in env.header.moduleNames do
    unless ns.isPrefixOf moduleName do continue
    let some index := env.getModuleIdx? moduleName |
      throwError "Missing guarded variance module {moduleName}"
    for decl in env.header.moduleData[index.toNat]!.constants do
      if decl.isUnsafe || decl.isPartial then
        throwError "Unsafe or partial guarded variance declaration {decl.name}"
      if let .axiomInfo _ := decl then
        throwError "New axiom in guarded variance formalization {decl.name}"
      for dep in ← Lean.collectAxioms decl.name do
        unless allowed.contains dep do
          throwError "Unexpected axiom {dep} in {decl.name}"
      count := count + 1
  unless 0 < count do throwError "No guarded variance declarations audited"
  logInfo m!"Guarded variance axiom audit passed for {count} declarations"
