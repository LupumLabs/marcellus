import Navier.Spatial.Quadrature
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Cell projection preserves finite amount and approximates Lipschitz readouts. -/

namespace Navier.Spatial

open MeasureTheory
open scoped NNReal

noncomputable section

variable {domain : Domain}

def Grid.project (grid : Grid domain) (measure : FiniteMeasure (Position domain)) : Fin grid.cells → ℝ≥0 :=
  fun i => measure (grid.cell i)

theorem Grid.project_mass (grid : Grid domain) (measure : FiniteMeasure (Position domain)) :
    ∑ i, (grid.project measure i : ℝ) = (measure Set.univ : ℝ) := by
  have mass := measureReal_iUnion_fintype (μ := (measure : Measure (Position domain)))
    (fun _ _ different => grid.cells_disjoint different) grid.measurable_cell
  simpa only [grid.cells_cover, FiniteMeasure.measureReal_eq_coe_coeFn, project] using mass.symm

theorem Grid.project_reconstruct_mass (grid : Grid domain) (measure : FiniteMeasure (Position domain)) :
    (∫ point, grid.reconstruct (fun i => (grid.project measure i : ℝ)) point) =
      (measure Set.univ : ℝ) := by
  rw [grid.reconstruct_mass, grid.project_mass]

private theorem cellwise_eq_sum (grid : Grid domain) (values : Fin grid.cells → ℝ) :
    (fun point => values (grid.owner point)) = ∑ i, (grid.cell i).indicator (fun _ => values i) := by
  funext point
  simp [Grid.cell, Set.indicator_apply, eq_comm]

private theorem cellwise_integrable (grid : Grid domain) (measure : FiniteMeasure (Position domain))
    (values : Fin grid.cells → ℝ) :
    Integrable (fun point => values (grid.owner point)) (measure : Measure (Position domain)) := by
  rw [cellwise_eq_sum]
  exact integrable_finsetSum' _ (fun i _ =>
    (integrable_const (μ := (measure : Measure (Position domain))) (values i)).indicator
      (grid.measurable_cell i))

theorem Grid.project_readout (grid : Grid domain) (measure : FiniteMeasure (Position domain))
    (probe : Position domain → ℝ) (integrable : Integrable probe) :
    (∫ point, probe point * grid.reconstruct (fun i => (grid.project measure i : ℝ)) point) =
      ∫ point, grid.average probe (grid.owner point) ∂(measure : Measure (Position domain)) := by
  rw [grid.reconstruct_readout _ probe integrable, cellwise_eq_sum]
  change _ = ∫ point, (∑ i, (grid.cell i).indicator (fun _ => grid.average probe i)) point
    ∂(measure : Measure (Position domain))
  simp only [Finset.sum_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (grid.measurable_cell i), setIntegral_const]
    simp only [FiniteMeasure.measureReal_eq_coe_coeFn, project, smul_eq_mul, mul_comm]
  · intro i _
    exact (integrable_const _).indicator (grid.measurable_cell i)

theorem Grid.project_error (grid : Grid domain) (measure : FiniteMeasure (Position domain))
    (probe : Position domain → ℝ) (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) :
    |(∫ point, probe point * grid.reconstruct (fun i => (grid.project measure i : ℝ)) point) -
      ∫ point, probe point ∂(measure : Measure (Position domain))| ≤
      (constant : ℝ) * grid.spacing / 2 * (measure Set.univ : ℝ) := by
  have haarIntegrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have measureIntegrable : Integrable probe (measure : Measure (Position domain)) :=
    lipschitz.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [grid.project_readout measure probe haarIntegrable,
    ← integral_sub (cellwise_integrable grid measure _) measureIntegrable]
  simpa only [Real.norm_eq_abs, FiniteMeasure.measureReal_eq_coe_coeFn] using
    norm_integral_le_of_norm_le_const (μ := (measure : Measure (Position domain)))
      (f := fun point => grid.average probe (grid.owner point) - probe point)
      (C := (constant : ℝ) * grid.spacing / 2)
      (Filter.Eventually.of_forall (fun point => by
        simpa only [Real.norm_eq_abs] using grid.average_owner_error probe constant lipschitz point))

theorem Grid.project_dirac (grid : Grid domain) (point : Position domain) (cell : Fin grid.cells) :
    grid.project ⟨Measure.dirac point, inferInstance⟩ cell =
      if grid.owner point = cell then 1 else 0 := by
  change ((Measure.dirac point) (grid.cell cell)).toNNReal = _
  rw [Measure.dirac_apply' _ (grid.measurable_cell cell)]
  by_cases owned : grid.owner point = cell <;> simp [Grid.cell, owned]

theorem Grid.project_error_bounded (grid : Grid domain) (measure : FiniteMeasure (Position domain))
    (probe : Position domain → ℝ) (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) :
    |(∫ point, probe point * grid.reconstruct (fun i => (grid.project measure i : ℝ)) point) -
      ∫ point, probe point ∂(measure : Measure (Position domain))| ≤
      min (2 * (bound : ℝ)) ((constant : ℝ) * grid.spacing / 2) * (measure Set.univ : ℝ) := by
  have distribute : min (2 * (bound : ℝ)) ((constant : ℝ) * grid.spacing / 2) *
      (measure Set.univ : ℝ) = min (2 * (bound : ℝ) * (measure Set.univ : ℝ))
        ((constant : ℝ) * grid.spacing / 2 * (measure Set.univ : ℝ)) :=
    min_mul_of_nonneg _ _ (measure Set.univ).property
  rw [distribute]
  apply le_min _ (grid.project_error measure probe constant lipschitz)
  have haarIntegrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have measureIntegrable : Integrable probe (measure : Measure (Position domain)) :=
    lipschitz.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [grid.project_readout measure probe haarIntegrable,
    ← integral_sub (cellwise_integrable grid measure _) measureIntegrable]
  have pointwise (point : Position domain) :
      ‖grid.average probe (grid.owner point) - probe point‖ ≤ 2 * (bound : ℝ) := by
    rw [Real.norm_eq_abs]
    have triangle := abs_sub_le (grid.average probe (grid.owner point)) 0 (probe point)
    have average := grid.average_bound probe bound bounded (grid.owner point)
    simp only [sub_zero, zero_sub, abs_neg] at triangle
    linarith [bounded point]
  simpa only [Real.norm_eq_abs, FiniteMeasure.measureReal_eq_coe_coeFn] using
    norm_integral_le_of_norm_le_const (μ := (measure : Measure (Position domain)))
      (Filter.Eventually.of_forall pointwise)

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.project

/-- info: 'Navier.Spatial.Grid.project_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.project_mass

/-- info: 'Navier.Spatial.Grid.project_reconstruct_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.project_reconstruct_mass

/-- info: 'Navier.Spatial.Grid.project_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.project_readout

/-- info: 'Navier.Spatial.Grid.project_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.project_error

/-- info: 'Navier.Spatial.Grid.project_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.project_dirac

/-- info: 'Navier.Spatial.Grid.project_error_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.project_error_bounded
