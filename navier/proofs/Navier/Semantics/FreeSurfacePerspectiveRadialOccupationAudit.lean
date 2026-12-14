import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions

/-! Portable exhaustive body/safety/axiom audit for actual radial occupation.
The earlier radial geometry and external providers retain their own scope. -/

open Lean Elab Command
open Set MeasureTheory Navier.Semantics.TractionCapBoundary
  Navier.Semantics.FreeSurfacePerspectivePullback
  Navier.Semantics.FreeSurfacePerspectiveRadialSweep
  Navier.Semantics.FreeSurfacePerspectiveRadialOccupation
open scoped NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D) :
    Measurable (fun z : ℝ × Horizontal => sweep g₀ g₁ s z.1 z.2) :=
  jointSweep_measurable g₀ g₁ s

example {η₀ : Horizontal → ℝ} {gradient₀ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) (H : ℝ≥0) (density : ν ≤ H • volume.restrict s.region) :
    IsFiniteMeasure ν := sensor_measure_finite g₀ s ν H density

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) (ν : Measure Horizontal) (H : ℝ≥0)
    (density : ν ≤ H • volume.restrict s.region) :
    Measure.map (sweep g₀ g₁ s τ) ν ≤
      ((H:ℝ≥0∞)*ENNReal.ofReal (jPlus P upper D s.a0)) •
        volume.restrict (sweep g₀ g₁ s τ '' s.region) :=
  sweep_map_le g₀ g₁ s hτ ν H density

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [SFinite ν] (q : Horizontal → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ X, q X ∂occupation g₀ g₁ s ν) =
      ∫⁻ τ in Icc (0:ℝ) 1, ∫⁻ u, q (sweep g₀ g₁ s τ u) ∂ν :=
  occupation_lintegral g₀ g₁ s ν q hq

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) (H : ℝ≥0) (density : ν ≤ H • volume.restrict s.region) :
    occupation g₀ g₁ s ν ≤
      ((H:ℝ≥0∞)*ENNReal.ofReal (jPlus P upper D s.a0)) • volume :=
  occupation_le g₀ g₁ s ν H density

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [SFinite ν] : occupation g₀ g₁ s ν univ = ν univ :=
  occupation_mass g₀ g₁ s ν

example {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ}
    (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν₀ ν : Measure Horizontal) [IsFiniteMeasure ν₀]
    (positive : 0 < ν₀.real univ) (retained : ν ≤ ν₀) :
    (occupation g₀ g₁ s ν).real univ / ν₀.real univ = ν.real univ / ν₀.real univ ∧
      (occupation g₀ g₁ s ν).real univ / ν₀.real univ ≤ 1 :=
  occupation_original_mass_fraction g₀ g₁ s ν₀ ν positive retained

run_cmd do
  let env ← getEnv
  let modules : List String := [
    "Navier.Semantics.FreeSurfacePerspectiveRadialOccupation",
    "Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions"]
  unless modules.length == 2 do throwError "radial-occupation module census mismatch"
  let imported := (env.header.moduleNames.toList.map Name.toString).filter fun name =>
    name.startsWith "Navier.Semantics.FreeSurfacePerspectiveRadialOccupation"
  unless imported.mergeSort (· ≤ ·) == modules.mergeSort (· ≤ ·) do
    throwError "radial-occupation imported-module census mismatch: {imported}"
  let selected := env.header.moduleNames.map fun name => modules.contains name.toString
  let owned := (env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    if selected[index.toNat]! then some (name, info) else none).mergeSort
      (fun a b => a.1.toString ≤ b.1.toString)
  unless !owned.isEmpty do throwError "empty radial-occupation declaration inventory"
  unless owned.length == 62 do
    throwError "radial-occupation declaration census mismatch: {owned.length} != 62"
  let standard : List Name := [``Classical.choice, ``Quot.sound, ``propext]
  for (name, info) in owned do
    if info.isUnsafe || info.isPartial then
      throwError "unsafe or partial radial-occupation declaration: {name}"
    match info with
    | .axiomInfo _ => throwError "new axiom in radial-occupation slice: {name}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do
        throwError "missing radial-occupation body: {name}"
    | _ => throwError "unexpected radial-occupation declaration kind: {name}"
    let collected ← Lean.collectAxioms name
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all standard.contains do
      throwError "unapproved radial-occupation axiom closure: {name}: {axioms}"
  let frontiers : List Name := [
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.jointSweep_measurable,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.sensor_measure_finite,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.sweep_volume_map_le,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.sweep_map_le,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.parameterProduct_mass,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.parameterProduct_mono,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.parameterProduct_omission,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.occupation_lintegral,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.occupation_mass,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.occupation_le,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupation.occupation_original_mass_fraction,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions.physical_mass_scaling,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions.half_retention_original_denominator,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions.identical_endpoint_occupation,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions.boundary_atom_mass_represented,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions.boundary_atom_no_finite_area_domination,
    ``Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions.boundary_atom_occupation_no_finite_area_domination]
  unless frontiers.length == 17 do throwError "radial-occupation frontier census mismatch"
  for name in frontiers do
    let collected ← Lean.collectAxioms name
    let axioms := collected.toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms == standard do
      throwError "radial-occupation exact frontier axiom mismatch: {name}: {axioms}"
  logInfo m!"portable radial-occupation audit PASS: {modules.length} modules, {owned.length} safe body-backed declarations; {frontiers.length} exact standard-axiom frontiers; 7 principal type checks"
