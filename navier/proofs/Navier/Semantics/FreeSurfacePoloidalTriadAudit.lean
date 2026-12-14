import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfacePoloidalTriadHistory
import Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator

/-! Portable owned-module safety and exact standard-axiom audit. No external
path, environment variable, generated source or physical admission is read. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

run_cmd do
  let env ← getEnv
  let modules : List String := [
    "Navier.Semantics.FreeSurfacePoloidalTriadAlgebra",
    "Navier.Semantics.FreeSurfacePoloidalTriadConvection",
    "Navier.Semantics.FreeSurfacePoloidalTriadMoments",
    "Navier.Semantics.FreeSurfacePoloidalTriadWeak",
    "Navier.Semantics.FreeSurfacePoloidalTriadHistory",
    "Navier.Semantics.FreeSurfacePoloidalTriadTest",
    "Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator"]
  let actual := (env.header.moduleNames.toList.map Name.toString).filter
    (·.startsWith "Navier.Semantics.FreeSurfacePoloidalTriad")
  unless actual.mergeSort (· ≤ ·)==modules.mergeSort (· ≤ ·) do
    throwError "candidate imported-module mismatch: {actual}"
  let selected := env.header.moduleNames.map fun name => modules.contains name.toString
  let owned := (env.constants.toList.filterMap fun (name,info) => do
    let index ← env.getModuleIdxFor? name
    if selected[index.toNat]! then some (name,info) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless !owned.isEmpty do throwError "empty candidate inventory"
  unless owned.length==303 do throwError "candidate declaration census mismatch: {owned.length} != 303"
  let standard : List Name := [``Classical.choice,``Quot.sound,``propext]
  for (name,info) in owned do
    if info.isUnsafe || info.isPartial then throwError "unsafe/partial candidate declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "axiom in candidate source: {name}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque:=true)).isSome do throwError "candidate declaration lacks value: {name}"
    | _ => pure ()
    let axioms := (←Lean.collectAxioms name).toList
    unless axioms.all standard.contains do throwError "unexpected candidate axiom: {name}: {axioms}"
  let frontiers : List Name := [
    ``Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.divergence_zero,
    ``Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.interior_vertical_transport,
    ``Navier.Semantics.FreeSurfacePoloidalTriadConvection.full_convection_eq,
    ``Navier.Semantics.FreeSurfacePoloidalTriadMoments.physical_mass,
    ``Navier.Semantics.FreeSurfacePoloidalTriadMoments.physical_stiffness,
    ``Navier.Semantics.FreeSurfacePoloidalTriadMoments.physical_projected_convection,
    ``Navier.Semantics.FreeSurfacePoloidalTriadWeak.action_embed,
    ``Navier.Semantics.FreeSurfacePoloidalTriadWeak.raw_mean_action_zero,
    ``Navier.Semantics.FreeSurfacePoloidalTriadHistory.exact_euler_energy_identity,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTest.compatible,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTest.exact_dissipation,
    ``Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator.exact_action,
    ``Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator.lower_for_every_work_majorant,
    ``Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator.fixture_positive_raw_lower]
  unless frontiers.length==14 do throwError "candidate frontier census mismatch: {frontiers.length} != 14"
  for name in frontiers do
    let axioms := (←Lean.collectAxioms name).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms==standard do throwError "frontier exact axiom mismatch: {name}: {axioms}"
  logInfo m!"candidate audit PASS: {modules.length} exact modules, {owned.length} safe declarations, {frontiers.length} exact standard-three frontiers"
