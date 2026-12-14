import Navier.Spatial.Reconstruction

/-! Cell averages are the coefficients of the reconstructed-field readout. -/

namespace Navier.Spatial

open MeasureTheory

noncomputable section

variable {domain : Domain}

def Grid.average (grid : Grid domain) (probe : Position domain → ℝ) (cell : Fin grid.cells) : ℝ :=
  (∫ point in grid.cell cell, probe point) / grid.spacing

theorem Grid.average_const (grid : Grid domain) (value : ℝ) (cell : Fin grid.cells) :
    grid.average (fun _ => value) cell = value := by
  simp only [average, setIntegral_const, Measure.real, grid.cell_volume,
    ENNReal.toReal_ofReal grid.spacing_positive.le, smul_eq_mul]
  exact mul_div_cancel_left₀ _ grid.spacing_positive.ne'

theorem Grid.average_bound (grid : Grid domain) (probe : Position domain → ℝ) (bound : ℝ)
    (bounded : ∀ point, |probe point| ≤ bound) (cell : Fin grid.cells) :
    |grid.average probe cell| ≤ bound := by
  have integral := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := probe)
    (measure_lt_top volume (grid.cell cell)) (fun point _ => bounded point)
  simp only [Real.norm_eq_abs, Measure.real, grid.cell_volume,
    ENNReal.toReal_ofReal grid.spacing_positive.le] at integral
  rw [average, abs_div, abs_of_pos grid.spacing_positive, div_le_iff₀ grid.spacing_positive]
  exact integral

theorem Grid.reconstruct_readout (grid : Grid domain) (amounts : Fin grid.cells → ℝ)
    (probe : Position domain → ℝ) (integrable : Integrable probe) :
    (∫ point, probe point * grid.reconstruct amounts point) =
      ∑ i, grid.average probe i * amounts i := by
  have decomposition (point : Position domain) : probe point * grid.reconstruct amounts point =
      ∑ i, (grid.cell i).indicator (fun point => probe point * (amounts i / grid.spacing)) point := by
    simp [reconstruct, cell, Set.indicator_apply, eq_comm]
  simp_rw [decomposition]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (grid.measurable_cell i), integral_mul_const]
    dsimp [average]
    ring
  · intro i _
    exact (integrable.mul_const _).indicator (grid.measurable_cell i)

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average

/-- info: 'Navier.Spatial.Grid.average_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_const

/-- info: 'Navier.Spatial.Grid.average_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_bound

/-- info: 'Navier.Spatial.Grid.reconstruct_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_readout
