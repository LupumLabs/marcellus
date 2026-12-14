import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout

/-! Portable module-ownership census and exact public-frontier axiom audit. -/
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

run_cmd do
  let env ← getEnv
  let ownedModules : List String := [
    "Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial",
    "Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients",
    "Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments",
    "Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout"]
  let previous : List String := [
    "Navier.Semantics.FreeSurfacePoloidalTriadAlgebra",
    "Navier.Semantics.FreeSurfacePoloidalTriadConvection",
    "Navier.Semantics.FreeSurfacePoloidalTriadMoments",
    "Navier.Semantics.FreeSurfacePoloidalTriadWeak",
    "Navier.Semantics.FreeSurfacePoloidalTriadHistory",
    "Navier.Semantics.FreeSurfacePoloidalTriadTest",
    "Navier.Semantics.FreeSurfacePoloidalTriadDiscriminator",
    "Navier.Semantics.FreeSurfacePoloidalTriadStress",
    "Navier.Semantics.FreeSurfacePoloidalTriadUpper",
    "Navier.Semantics.FreeSurfacePoloidalTriadUpperFixture"]
  let actual := (env.header.moduleNames.toList.map Name.toString).filter
    (·.startsWith "Navier.Semantics.FreeSurfacePoloidalTriad")
  unless actual.mergeSort (· ≤ ·)==(previous++ownedModules).mergeSort (· ≤ ·) do
    throwError "tensor moment imported-module mismatch: {actual}"
  let selected := env.header.moduleNames.map fun name => ownedModules.contains name.toString
  let owned := (env.constants.toList.filterMap fun (name,info) => do
    let index ← env.getModuleIdxFor? name
    if selected[index.toNat]! then some (name,info) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless owned.length==236 do
    throwError "tensor moment declaration census mismatch: {owned.length} != 236"
  let standard : List Name := [``Classical.choice,``Quot.sound,``propext]
  for (name,info) in owned do
    if info.isUnsafe || info.isPartial then throwError "unsafe/partial tensor moment declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "axiom in tensor moment source: {name}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque:=true)).isSome do throwError "tensor moment declaration lacks value: {name}"
    | _ => pure ()
    let axioms := (←Lean.collectAxioms name).toList
    unless axioms.all standard.contains do throwError "unexpected tensor moment axiom: {name}: {axioms}"
  let frontiers : List Name := [
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.evaluate_primitive,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.evaluate_doublePrimitive,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.spacetime_square_integral,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.momentDivisor_dvd,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.momentWeight_exact,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.scaledSquareMoment_eq,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.flatIndex_coordinates,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.ordered_square_product_count,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients.accelerationProfile_meaning,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients.viscousPolynomial_meaning,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients.auxiliaryPolynomial_meaning,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients.tensorComponent_meaning,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients.meanComponent_meaning,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.actual_tensor_coefficients,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.actual_absolute_history,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.tensor_horizontal_square,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.general_unit_moment,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.general_affine_integral,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.actual_projected_history_integral,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.raw_ratio_budget,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.all_compatible_work_bound,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.pure_fixture_match,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.completeMoment_nonnegative,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.retained_mean_highest,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout.scaledSquareMoment_flat,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout.primitive_divisors,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout.primitive_integer_row,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout.doublePrimitive_integer_row,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout.producerAffine_eq_history,
    ``Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout.producer_layout_budget]
  unless frontiers.length==30 do
    throwError "tensor moment frontier census mismatch: {frontiers.length} != 30"
  for name in frontiers do
    let axioms := (←Lean.collectAxioms name).toList.mergeSort (·.toString ≤ ·.toString)
    let expected := if name==``Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial.momentDivisor_dvd
      then [``Quot.sound,``propext] else standard
    unless axioms==expected do
      throwError "tensor moment frontier exact axiom mismatch: {name}: {axioms} != {expected}"
  logInfo m!"tensor moment audit PASS: {ownedModules.length} exact owned modules, {owned.length} safe declarations, {frontiers.length} exact public frontiers (29 standard-three, 1 Quot.sound/propext)"
