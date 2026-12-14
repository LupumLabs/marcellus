import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture
import Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity

/-! Portable safety and exact public-frontier axiom audit of the new
constructive certificate modules. No external path or runtime evidence. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

run_cmd do
  let env ← getEnv
  let ownedModules : List String := [
    "Navier.Semantics.FreeSurfacePoloidalTriadStress",
    "Navier.Semantics.FreeSurfacePoloidalTriadUpper",
    "Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture",
    "Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity"]
  let previous : List String := [
    "Navier.Semantics.FreeSurfacePoloidalTriadAlgebra",
    "Navier.Semantics.FreeSurfacePoloidalTriadConvection",
    "Navier.Semantics.FreeSurfacePoloidalTriadMoments",
    "Navier.Semantics.FreeSurfacePoloidalTriadWeak",
    "Navier.Semantics.FreeSurfacePoloidalTriadHistory",
    "Navier.Semantics.FreeSurfacePoloidalTriadTest",
    "Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator"]
  let actual := (env.header.moduleNames.toList.map Name.toString).filter
    (·.startsWith "Navier.Semantics.FreeSurfacePoloidalTriad")
  unless actual.mergeSort (· ≤ ·)==(previous++ownedModules).mergeSort (· ≤ ·) do
    throwError "certificate imported-module mismatch: {actual}"
  let selected := env.header.moduleNames.map fun name => ownedModules.contains name.toString
  let owned := (env.constants.toList.filterMap fun (name,info) => do
    let index ← env.getModuleIdxFor? name
    if selected[index.toNat]! then some (name,info) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless owned.length==236 do
    throwError "certificate declaration census mismatch: {owned.length} != 236"
  let standard : List Name := [``Classical.choice,``Quot.sound,``propext]
  for (name,info) in owned do
    if info.isUnsafe || info.isPartial then throwError "unsafe/partial certificate declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "axiom in certificate source: {name}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque:=true)).isSome do throwError "certificate declaration lacks value: {name}"
    | _ => pure ()
    let axioms := (←Lean.collectAxioms name).toList
    unless axioms.all standard.contains do throwError "unexpected certificate axiom: {name}: {axioms}"
  let frontiers : List Name := [
    ``Navier.Semantics.FreeSurfacePoloidalTriadStress.stress_dx,
    ``Navier.Semantics.FreeSurfacePoloidalTriadStress.stress_dr,
    ``Navier.Semantics.FreeSurfacePoloidalTriadStress.stress_symmetric,
    ``Navier.Semantics.FreeSurfacePoloidalTriadStress.stress_top_zero,
    ``Navier.Semantics.FreeSurfacePoloidalTriadStress.stress_divergence,
    ``Navier.Semantics.FreeSurfacePoloidalTriadStress.profile_depth_polynomial,
    ``Navier.Semantics.FreeSurfacePoloidalTriadStress.stress_affine_quadratic,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpper.action_representation,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpper.all_test_work_bound,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpper.squaredWorkMajorant_physical,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpper.completeTensor_top_normal,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture.pure_exact_majorant,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture.retained_mean_norm_contribution,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture.fixture_upper_integral,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture.fixture_lower_le_upper,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture.fixture_pointwise_lower,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.completeTensorL2_affine_quadratic,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.action_difference_unit,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.actualQuotients_eq,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.fullDualSquared_le_upper,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.fullDualSquared_discriminator_lower,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.fullDualSquared_history_continuous,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.fullDualNorm_history_continuous,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.fullDualSquared_history_integrable,
    ``Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity.fullDualSquared_history_aestronglyMeasurable]
  unless frontiers.length==25 do throwError "certificate frontier census mismatch: {frontiers.length} != 25"
  let observed ← frontiers.mapM fun name => do
    let axioms := (←Lean.collectAxioms name).toList.mergeSort (·.toString ≤ ·.toString)
    pure (name,axioms)
  for (name,axioms) in observed do
    unless axioms==standard do throwError "certificate frontier exact axiom mismatch: {name}: {axioms}"
  logInfo m!"certificate audit PASS: {ownedModules.length} exact owned modules, {owned.length} safe declarations, {frontiers.length} exact standard-three frontiers"
