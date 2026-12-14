import Navier.Spatial.Geometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Amount-preserving piecewise-constant reconstruction on the physical circle. -/

namespace Navier.Spatial

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {domain : Domain}

theorem Grid.measurable_lift (grid : Grid domain) : Measurable grid.lift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco domain.length (-grid.spacing / 2)).measurable

theorem Grid.measurable_cell (grid : Grid domain) (cell : Fin grid.cells) : MeasurableSet (grid.cell cell) := by
  have same : grid.cell cell = {point | grid.lower cell ≤ grid.lift point ∧ grid.lift point < grid.upper cell} := by
    ext point
    exact grid.owner_iff point cell
  rw [same]
  exact (measurableSet_le measurable_const grid.measurable_lift).inter
    (measurableSet_lt grid.measurable_lift measurable_const)

theorem Grid.measurePreserving_projection (grid : Grid domain) :
    MeasurePreserving (fun x : ℝ => (x : Position domain))
      (volume.restrict (Set.Ico (-grid.spacing / 2) (-grid.spacing / 2 + domain.length))) volume := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact AddCircle.measurePreserving_mk domain.length (-grid.spacing / 2)

theorem Grid.cell_preimage (grid : Grid domain) (cell : Fin grid.cells) :
    (fun x : ℝ => (x : Position domain)) ⁻¹' grid.cell cell ∩
      Set.Ico (-grid.spacing / 2) (-grid.spacing / 2 + domain.length) =
        Set.Ico (grid.lower cell) (grid.upper cell) := by
  ext x
  constructor
  · rintro ⟨owned, within⟩
    exact (grid.owner_coe_iff cell x within).mp owned
  · intro within
    have period := grid.cell_subset cell within
    exact ⟨(grid.owner_coe_iff cell x period).mpr within, period⟩

theorem Grid.cell_volume (grid : Grid domain) (cell : Fin grid.cells) :
    volume (grid.cell cell) = ENNReal.ofReal grid.spacing := by
  rw [← grid.measurePreserving_projection.map_eq,
    Measure.map_apply AddCircle.measurable_mk' (grid.measurable_cell cell),
    Measure.restrict_apply ((grid.measurable_cell cell).preimage AddCircle.measurable_mk'),
    grid.cell_preimage, Real.volume_Ico, grid.cell_width]

def Grid.reconstruct (grid : Grid domain) (amounts : Fin grid.cells → ℝ) (point : Position domain) : ℝ :=
  amounts (grid.owner point) / grid.spacing

theorem Grid.reconstruct_eq_sum (grid : Grid domain) (amounts : Fin grid.cells → ℝ) :
    grid.reconstruct amounts = ∑ i, (grid.cell i).indicator (fun _ => amounts i / grid.spacing) := by
  funext point
  simp [reconstruct, cell, Set.indicator_apply, eq_comm]

theorem Grid.reconstruct_integrable (grid : Grid domain) (amounts : Fin grid.cells → ℝ) :
    Integrable (grid.reconstruct amounts) := by
  rw [grid.reconstruct_eq_sum]
  exact integrable_finsetSum' _ (fun i _ => (integrable_const (μ := volume) (amounts i / grid.spacing)).indicator
    (grid.measurable_cell i))

theorem Grid.reconstruct_nonnegative (grid : Grid domain) (amounts : Fin grid.cells → ℝ)
    (nonnegative : ∀ i, 0 ≤ amounts i) : ∀ point, 0 ≤ grid.reconstruct amounts point :=
  fun _ => div_nonneg (nonnegative _) grid.spacing_positive.le

theorem Grid.reconstruct_mass (grid : Grid domain) (amounts : Fin grid.cells → ℝ) :
    ∫ point, grid.reconstruct amounts point = ∑ i, amounts i := by
  rw [grid.reconstruct_eq_sum]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (grid.measurable_cell i), setIntegral_const]
    simp only [Measure.real, grid.cell_volume, ENNReal.toReal_ofReal grid.spacing_positive.le, smul_eq_mul]
    exact mul_div_cancel₀ _ grid.spacing_positive.ne'
  · intro i _
    exact (integrable_const _).indicator (grid.measurable_cell i)

theorem Grid.reconstruct_sub (grid : Grid domain) (left right : Fin grid.cells → ℝ) :
    grid.reconstruct (left - right) = grid.reconstruct left - grid.reconstruct right := by
  funext point
  exact sub_div _ _ _

theorem Grid.reconstruct_abs (grid : Grid domain) (amounts : Fin grid.cells → ℝ) :
    grid.reconstruct (fun i => |amounts i|) = fun point => |grid.reconstruct amounts point| := by
  funext point
  simp [reconstruct, abs_div, abs_of_pos grid.spacing_positive]

theorem Grid.reconstruct_isometry (grid : Grid domain) (left right : Fin grid.cells → ℝ) :
    ∫ point, |grid.reconstruct left point - grid.reconstruct right point| =
      ∑ i, |left i - right i| := by
  have mass := grid.reconstruct_mass (fun i => |(left - right) i|)
  rw [grid.reconstruct_abs, grid.reconstruct_sub] at mass
  exact mass

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.measurable_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.measurable_lift

/-- info: 'Navier.Spatial.Grid.measurable_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.measurable_cell

/-- info: 'Navier.Spatial.Grid.measurePreserving_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.measurePreserving_projection

/-- info: 'Navier.Spatial.Grid.cell_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cell_preimage

/-- info: 'Navier.Spatial.Grid.cell_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cell_volume

/-- info: 'Navier.Spatial.Grid.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct

/-- info: 'Navier.Spatial.Grid.reconstruct_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_eq_sum

/-- info: 'Navier.Spatial.Grid.reconstruct_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_integrable

/-- info: 'Navier.Spatial.Grid.reconstruct_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_nonnegative

/-- info: 'Navier.Spatial.Grid.reconstruct_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_mass

/-- info: 'Navier.Spatial.Grid.reconstruct_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_sub

/-- info: 'Navier.Spatial.Grid.reconstruct_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_abs

/-- info: 'Navier.Spatial.Grid.reconstruct_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.reconstruct_isometry
