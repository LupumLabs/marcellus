import Navier.Spatial.Readout
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Sharp Lipschitz bounds for centered-cell observation coefficients. -/

namespace Navier.Spatial

open MeasureTheory
open scoped NNReal

noncomputable section

variable {domain : Domain}

theorem Grid.cell_integral (grid : Grid domain) (probe : Position domain → ℝ)
    (integrable : Integrable probe) (cell : Fin grid.cells) :
    (∫ point in grid.cell cell, probe point) =
      ∫ x in grid.lower cell..grid.upper cell, probe (x : Position domain) := by
  have measurable : AEStronglyMeasurable probe
      (Measure.map (fun x : ℝ => (x : Position domain))
        (volume.restrict (Set.Ico (-grid.spacing / 2) (-grid.spacing / 2 + domain.length)))) := by
    rw [grid.measurePreserving_projection.map_eq]
    exact integrable.aestronglyMeasurable
  rw [← grid.measurePreserving_projection.map_eq,
    setIntegral_map (grid.measurable_cell cell) measurable AddCircle.measurable_mk'.aemeasurable,
    Measure.restrict_restrict ((grid.measurable_cell cell).preimage AddCircle.measurable_mk'),
    grid.cell_preimage, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le]
  have := grid.cell_width cell
  linarith [grid.spacing_positive]

theorem interval_abs_sub (lower point upper : ℝ) (left : lower ≤ point) (right : point ≤ upper) :
    (∫ x in lower..upper, |x - point|) = ((point - lower)^2 + (upper - point)^2) / 2 := by
  have lowerPart := integral_pow_abs_sub_uIoc (a := point) (b := lower) (n := 1)
  have upperPart := integral_pow_abs_sub_uIoc (a := point) (b := upper) (n := 1)
  simp only [pow_one, Nat.reduceAdd, Set.uIoc_of_ge left,
    ← intervalIntegral.integral_of_le left, abs_sub_comm lower point, abs_of_nonneg (sub_nonneg.mpr left)] at lowerPart
  simp only [pow_one, Nat.reduceAdd, Set.uIoc_of_le right,
    ← intervalIntegral.integral_of_le right, abs_of_nonneg (sub_nonneg.mpr right)] at upperPart
  have continuous : Continuous (fun x : ℝ => |x - point|) := (continuous_id.sub continuous_const).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous.intervalIntegrable lower point) (continuous.intervalIntegrable point upper), lowerPart, upperPart]
  ring

theorem Grid.average_sample_error (grid : Grid domain) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) (cell : Fin grid.cells)
    (sample : ℝ) (within : grid.lower cell ≤ sample ∧ sample ≤ grid.upper cell) :
    |grid.average probe cell - probe (sample : Position domain)| ≤
      (constant : ℝ) * (((sample - grid.lower cell)^2 + (grid.upper cell - sample)^2) /
        (2 * grid.spacing)) := by
  have integrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have continuous : Continuous (fun x : ℝ => probe (x : Position domain)) :=
    lipschitz.continuous.comp (AddCircle.continuous_mk' domain.length)
  have width := grid.cell_width cell
  have ordered : grid.lower cell ≤ grid.upper cell := by linarith [grid.spacing_positive]
  have identity : grid.average probe cell - probe (sample : Position domain) =
      (∫ x in grid.lower cell..grid.upper cell,
        probe (x : Position domain) - probe (sample : Position domain)) / grid.spacing := by
    rw [average, grid.cell_integral probe integrable cell,
      intervalIntegral.integral_sub (continuous.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, width, sub_div,
      mul_div_cancel_left₀ _ grid.spacing_positive.ne']
  have pointwise (x : ℝ) :
      ‖probe (x : Position domain) - probe (sample : Position domain)‖ ≤
        (constant : ℝ) * |x - sample| := by
    have bound := (lipschitz.dist_le_mul (x : Position domain) (sample : Position domain)).trans
      (mul_le_mul_of_nonneg_left (domain.dist_coe_le x sample) constant.property)
    simpa only [Real.dist_eq, Real.norm_eq_abs] using bound
  have bound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ordered
    (Filter.Eventually.of_forall (fun x _ => pointwise x))
    ((continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable
      (grid.lower cell) (grid.upper cell))
  rw [intervalIntegral.integral_const_mul, interval_abs_sub _ _ _ within.1 within.2] at bound
  rw [identity, abs_div, abs_of_pos grid.spacing_positive]
  calc
    _ ≤ ((constant : ℝ) * (((sample - grid.lower cell)^2 + (grid.upper cell - sample)^2) / 2)) /
        grid.spacing := div_le_div_of_nonneg_right bound grid.spacing_positive.le
    _ = _ := by ring

theorem Grid.average_center_error (grid : Grid domain) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) (cell : Fin grid.cells) :
    |grid.average probe cell - probe (grid.center cell : Position domain)| ≤
      (constant : ℝ) * grid.spacing / 4 := by
  have within : grid.lower cell ≤ grid.center cell ∧ grid.center cell ≤ grid.upper cell := by
    dsimp [lower, upper]
    constructor <;> linarith [grid.spacing_positive]
  have bound := grid.average_sample_error probe constant lipschitz cell (grid.center cell) within
  convert bound using 1
  dsimp [lower, upper]
  field_simp [grid.spacing_positive.ne']
  ring

theorem Grid.average_owner_error (grid : Grid domain) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) (point : Position domain) :
    |grid.average probe (grid.owner point) - probe point| ≤ (constant : ℝ) * grid.spacing / 2 := by
  have within := (grid.owner_iff point (grid.owner point)).mp rfl
  have bound := grid.average_sample_error probe constant lipschitz (grid.owner point)
    (grid.lift point) ⟨within.1, within.2.le⟩
  rw [grid.coe_lift] at bound
  apply bound.trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ constant.property
  rw [div_le_iff₀ (mul_pos (by norm_num) grid.spacing_positive)]
  have product := mul_nonneg (sub_nonneg.mpr within.1) (sub_nonneg.mpr within.2.le)
  have width := grid.cell_width (grid.owner point)
  nlinarith

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.cell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cell_integral

/-- info: 'Navier.Spatial.interval_abs_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.interval_abs_sub

/-- info: 'Navier.Spatial.Grid.average_sample_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_sample_error

/-- info: 'Navier.Spatial.Grid.average_center_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_center_error

/-- info: 'Navier.Spatial.Grid.average_owner_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_owner_error
