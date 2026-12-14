import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfacePerspectiveRadialSweepRegressions

/-! Portable inventory and exact principal-axiom audit for the fixed radial
sweep. Current providers, runtime checking and acquisition consumers retain
their own boundaries. No external output path or environment variable is used. -/

open Lean Elab Command
open Set Navier.Semantics.TractionCapBoundary
  Navier.Semantics.FreeSurfacePerspectivePullback
  Navier.Semantics.FreeSurfacePerspectiveRadialSweep
open scoped NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

example {η : Horizontal → ℝ} {gradient : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    {u : Horizontal} (hu : u ∈ s.region) :
    HasFDerivWithinAt (hit g s) (hitDerivative g s u) s.region u :=
  hit_hasFDerivWithinAt g s hu

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) : InjOn (sweep g₀ g₁ s τ) s.region :=
  sweep_injOn g₀ g₁ s hτ

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) {u : Horizontal} (hu : u ∈ s.region) :
    0 < (sweepDerivative g₀ g₁ s τ u).det ∧
      1 ≤ jPlus P upper D s.a0 * (sweepDerivative g₀ g₁ s τ u).det :=
  sweep_det_bound g₀ g₁ s hτ hu

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) (q : Horizontal → ℝ≥0∞) :
    (∫⁻ u in s.region, q (sweep g₀ g₁ s τ u)) ≤
      ENNReal.ofReal (jPlus P upper D s.a0) *
        ∫⁻ X in sweep g₀ g₁ s τ '' s.region, q X :=
  lintegral_sweep_le g₀ g₁ s hτ q

run_cmd do
  let env ← getEnv
  let modules : List String := [
    "Navier.Semantics.FreeSurfacePerspectiveRadialSweepAlgebra",
    "Navier.Semantics.FreeSurfacePerspectiveRadialSweep",
    "Navier.Semantics.FreeSurfacePerspectiveRadialSweepRegressions"]
  unless modules.length == 3 do throwError "radial-sweep module census mismatch"
  let imported := (env.header.moduleNames.toList.map Name.toString).filter fun name =>
    name.startsWith "Navier.Semantics.FreeSurfacePerspectiveRadialSweep"
  unless imported.mergeSort (· ≤ ·) == modules.mergeSort (· ≤ ·) do
    throwError "radial-sweep imported-module census mismatch: {imported}"
  let selected := env.header.moduleNames.map fun name => modules.contains name.toString
  let owned := (env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if selected[index.toNat]! then some (name, info) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless !owned.isEmpty do throwError "empty radial-sweep declaration inventory"
  unless owned.length == 159 do
    throwError "radial-sweep declaration census mismatch: {owned.length} != 159"
  let standard : List Name := [``Classical.choice, ``Quot.sound, ``propext]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial radial-sweep declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in radial-sweep slice: {name}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do
        throwError "missing radial-sweep body: {name}"
    | _ => throwError "unexpected radial-sweep declaration kind: {name}"
    let collected ← Lean.collectAxioms name
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all standard.contains do
      throwError "unapproved radial-sweep axiom closure: {name}: {axioms}"
  let frontiers : List Name := [
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweepAlgebra.weightedRadialDerivative_det_bounds,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweep.hit_distance_bound,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweep.hit_hasFDerivWithinAt,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweep.radial_order,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweep.sweep_injOn,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweep.sweep_det_bound,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweep.lintegral_sweep_identity,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweep.lintegral_sweep_le,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweepRegressions.closed_boundary_no_full_derivative,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialSweepRegressions.disconnected_radial_order]
  unless frontiers.length == 10 do throwError "radial-sweep frontier census mismatch"
  for name in frontiers do
    let collected ← Lean.collectAxioms name
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms == standard do
      throwError "radial-sweep exact frontier axiom mismatch: {name}: {axioms}"
  logInfo m!"portable radial-sweep audit PASS: {modules.length} modules, {owned.length} safe body-backed declarations; {frontiers.length} exact standard-axiom frontiers"
