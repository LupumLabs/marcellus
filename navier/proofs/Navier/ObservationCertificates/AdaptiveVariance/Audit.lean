import Lean.Util.CollectAxioms
import Navier.ObservationCertificates.AdaptiveVariance.CompactLift
import Navier.ObservationCertificates.AdaptiveVariance.CertificateControl
import Navier.ObservationCertificates.AdaptiveVariance.Regression
import Navier.ObservationCertificates.AdaptiveVariance.ZeroGuard

/-! Audit the declarations of the finite adaptive variance contract. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns := `Navier.ObservationCertificates.AdaptiveVariance
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for moduleName in env.header.moduleNames do
    unless ns.isPrefixOf moduleName do continue
    let some index := env.getModuleIdx? moduleName |
      throwError "Missing adaptive variance module {moduleName}"
    for decl in env.header.moduleData[index.toNat]!.constants do
      if decl.isUnsafe || decl.isPartial then
        throwError "Unsafe or partial adaptive variance declaration {decl.name}"
      if let .axiomInfo _ := decl then
        throwError "New axiom in adaptive variance formalization {decl.name}"
      for dep in ← Lean.collectAxioms decl.name do
        unless allowed.contains dep do
          throwError "Unexpected axiom {dep} in {decl.name}"
      count := count + 1
  unless 0 < count do throwError "No adaptive variance declarations audited"
  logInfo m!"Adaptive variance axiom audit passed for {count} declarations"
