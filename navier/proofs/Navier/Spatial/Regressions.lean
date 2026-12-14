import Navier.Spatial.Projection

namespace Navier.Spatial.Regressions

open MeasureTheory
open scoped NNReal

noncomputable section

private def domain : Domain := ⟨6, by norm_num⟩
private def grid : Grid domain := ⟨3, by decide⟩

theorem spacing : grid.spacing = 2 := by norm_num [grid, domain, Grid.spacing]

theorem boundary_belongs_right : grid.owner ((1 : ℝ) : Position domain) = (1 : Fin 3) := by
  convert grid.lower_owner (1 : Fin 3) using 1
  norm_num [Grid.lower, Grid.center, grid, domain, Grid.spacing]

theorem center_wraps : grid.owner ((6 : ℝ) : Position domain) = (0 : Fin 3) := by
  have periodic := grid.owner_periodic 0
  have center := grid.center_owner (0 : Fin 3)
  norm_num [domain, Grid.center] at periodic center
  exact periodic.trans center

theorem seam_belongs_zero : grid.owner ((5 : ℝ) : Position domain) = (0 : Fin 3) := by
  have periodic := grid.owner_periodic (-1)
  have lower := grid.lower_owner (0 : Fin 3)
  norm_num [domain] at periodic
  have edge : grid.lower (0 : Fin 3) = -1 := by
    norm_num [Grid.lower, Grid.center, grid, domain, Grid.spacing]
  rw [edge] at lower
  exact periodic.trans lower

theorem boundary_excludes_left : ((1 : ℝ) : Position domain) ∉ grid.cell (0 : Fin 3) := by
  simp [Grid.cell, boundary_belongs_right]

theorem amount_is_not_density : grid.reconstruct ![1, 0, 0] (0 : Position domain) = 1 / 2 := by
  have center := grid.center_owner (0 : Fin 3)
  norm_num [Grid.center] at center
  norm_num [Grid.reconstruct, center, spacing]

theorem signed_mass : (∫ point, grid.reconstruct ![2, -4, 6] point) = 4 := by
  rw [grid.reconstruct_mass]
  change (∑ i : Fin 3, (![2, -4, 6] : Fin 3 → ℝ) i) = 4
  norm_num [Fin.sum_univ_succ]

theorem amount_isometry :
    (∫ point, |grid.reconstruct ![2, -4, 6] point - grid.reconstruct ![0, 0, 0] point|) = 12 := by
  rw [grid.reconstruct_isometry]
  change (∑ i : Fin 3, |(![2, -4, 6] : Fin 3 → ℝ) i - ![0, 0, 0] i|) = 12
  norm_num [Fin.sum_univ_succ]

theorem unit_readout (amounts : Fin grid.cells → ℝ) :
    (∫ point, (1 : ℝ) * grid.reconstruct amounts point) = ∑ i, amounts i := by
  rw [grid.reconstruct_readout amounts (fun _ => 1) (integrable_const 1)]
  simp [Grid.average_const]

theorem center_quadrature (probe : Position domain → ℝ) (lipschitz : LipschitzWith 3 probe)
    (cell : Fin grid.cells) :
    |grid.average probe cell - probe (grid.center cell : Position domain)| ≤ 3 / 2 := by
  have bound := grid.average_center_error probe 3 lipschitz cell
  norm_num [spacing] at bound ⊢
  exact bound

theorem boundary_quadrature (probe : Position domain → ℝ) (lipschitz : LipschitzWith 3 probe) :
    |grid.average probe (1 : Fin 3) - probe ((1 : ℝ) : Position domain)| ≤ 3 := by
  simpa [spacing, boundary_belongs_right] using
    grid.average_owner_error probe 3 lipschitz ((1 : ℝ) : Position domain)

theorem zero_lipschitz_quadrature (probe : Position domain → ℝ) (lipschitz : LipschitzWith 0 probe)
    (cell : Fin grid.cells) : grid.average probe cell = probe (grid.center cell : Position domain) := by
  have bound := grid.average_center_error probe 0 lipschitz cell
  simpa [sub_eq_zero] using bound

theorem centered_distance_average : (∫ x in (-1 : ℝ)..1, |x|) / 2 = 1 / 2 := by
  have integral := interval_abs_sub (-1) 0 1 (by norm_num) (by norm_num)
  norm_num at integral
  rw [integral]

theorem boundary_distance_average : (∫ x in (1 : ℝ)..3, |x - 1|) / 2 = 1 := by
  rw [interval_abs_sub 1 1 3 le_rfl (by norm_num)]
  norm_num

private def atom (point : Position domain) : FiniteMeasure (Position domain) :=
  ⟨Measure.dirac point, inferInstance⟩

theorem boundary_atom_projection : grid.project (atom ((1 : ℝ) : Position domain)) = ![0, 1, 0] := by
  funext cell
  change Fin 3 at cell
  rw [atom, grid.project_dirac, boundary_belongs_right]
  change (if (1 : Fin 3) = cell then (1 : ℝ≥0) else 0) = (![0, 1, 0] : Fin 3 → ℝ≥0) cell
  fin_cases cell <;> norm_num

theorem seam_atom_projection : grid.project (atom ((5 : ℝ) : Position domain)) = ![1, 0, 0] := by
  funext cell
  change Fin 3 at cell
  rw [atom, grid.project_dirac, seam_belongs_zero]
  change (if (0 : Fin 3) = cell then (1 : ℝ≥0) else 0) = (![1, 0, 0] : Fin 3 → ℝ≥0) cell
  fin_cases cell <;> norm_num

theorem empty_projection : grid.project (0 : FiniteMeasure (Position domain)) = 0 := by
  funext cell
  simp [Grid.project]

theorem boundary_atom_readout (probe : Position domain → ℝ) (lipschitz : LipschitzWith 3 probe)
    (bounded : ∀ point, |probe point| ≤ 1) :
    |(∫ point, probe point * grid.reconstruct
        (fun i => (grid.project (atom ((1 : ℝ) : Position domain)) i : ℝ)) point) -
      probe ((1 : ℝ) : Position domain)| ≤ 2 := by
  have bound := grid.project_error_bounded (atom ((1 : ℝ) : Position domain)) probe 3 lipschitz 1 bounded
  norm_num [atom, spacing] at bound
  exact bound

end
end Navier.Spatial.Regressions

/-- info: 'Navier.Spatial.Regressions.spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.spacing

/-- info: 'Navier.Spatial.Regressions.boundary_belongs_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.boundary_belongs_right

/-- info: 'Navier.Spatial.Regressions.center_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.center_wraps

/-- info: 'Navier.Spatial.Regressions.seam_belongs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.seam_belongs_zero

/-- info: 'Navier.Spatial.Regressions.boundary_excludes_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.boundary_excludes_left

/-- info: 'Navier.Spatial.Regressions.amount_is_not_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.amount_is_not_density

/-- info: 'Navier.Spatial.Regressions.signed_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.signed_mass

/-- info: 'Navier.Spatial.Regressions.amount_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.amount_isometry

/-- info: 'Navier.Spatial.Regressions.unit_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.unit_readout

/-- info: 'Navier.Spatial.Regressions.center_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.center_quadrature

/-- info: 'Navier.Spatial.Regressions.boundary_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.boundary_quadrature

/-- info: 'Navier.Spatial.Regressions.zero_lipschitz_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.zero_lipschitz_quadrature

/-- info: 'Navier.Spatial.Regressions.centered_distance_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.centered_distance_average

/-- info: 'Navier.Spatial.Regressions.boundary_distance_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.boundary_distance_average

/-- info: 'Navier.Spatial.Regressions.boundary_atom_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.boundary_atom_projection

/-- info: 'Navier.Spatial.Regressions.seam_atom_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.seam_atom_projection

/-- info: 'Navier.Spatial.Regressions.empty_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.empty_projection

/-- info: 'Navier.Spatial.Regressions.boundary_atom_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Regressions.boundary_atom_readout
