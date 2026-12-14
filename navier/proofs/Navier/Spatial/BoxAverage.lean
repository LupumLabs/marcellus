import Navier.Spatial.Quadrature

/-! The same centered box at every circular position, including the seam. -/

namespace Navier.Spatial

open MeasureTheory
open scoped NNReal

noncomputable section

variable {domain : Domain}

def Grid.boxAverage (grid : Grid domain) (probe : Position domain → ℝ) (center : Position domain) : ℝ :=
  (∫ offset in -grid.spacing / 2..grid.spacing / 2, probe (center + (offset : Position domain))) / grid.spacing

theorem Grid.average_eq_box (grid : Grid domain) (probe : Position domain → ℝ)
    (integrable : Integrable probe) (cell : Fin grid.cells) :
    grid.average probe cell = grid.boxAverage probe (grid.center cell : Position domain) := by
  rw [average, grid.cell_integral probe integrable cell, boxAverage]
  congr 1
  simpa only [lower, upper, sub_eq_add_neg, AddCircle.coe_add, add_comm, neg_div] using
    (intervalIntegral.integral_comp_add_left (a := -grid.spacing / 2) (b := grid.spacing / 2)
      (fun x : ℝ => probe (x : Position domain)) (grid.center cell)).symm

theorem Grid.boxAverage_sub_const (grid : Grid domain) (probe : Position domain → ℝ)
    (continuous : Continuous probe) (center : Position domain) (value : ℝ) :
    grid.boxAverage probe center - value =
      (∫ offset in -grid.spacing / 2..grid.spacing / 2,
        probe (center + (offset : Position domain)) - value) / grid.spacing := by
  have translated : Continuous (fun offset : ℝ => probe (center + (offset : Position domain))) := continuous.comp (continuous_const.add (AddCircle.continuous_mk' domain.length))
  rw [intervalIntegral.integral_sub (translated.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, boxAverage]
  field_simp [grid.spacing_positive.ne']
  ring

theorem Grid.boxAverage_error (grid : Grid domain) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) (center offset : ℝ) :
    |grid.boxAverage probe (center : Position domain) - probe ((center + offset : ℝ) : Position domain)| ≤
      (constant : ℝ) * (∫ u in -grid.spacing / 2..grid.spacing / 2, |u - offset|) / grid.spacing := by
  have pointwise (u : ℝ) :
      ‖probe ((center : Position domain) + (u : Position domain)) -
        probe ((center + offset : ℝ) : Position domain)‖ ≤ (constant : ℝ) * |u - offset| := by
    have bound := (lipschitz.dist_le_mul ((center + u : ℝ) : Position domain)
      ((center + offset : ℝ) : Position domain)).trans
      (mul_le_mul_of_nonneg_left (domain.dist_coe_le (center + u) (center + offset)) constant.property)
    simpa only [Real.dist_eq, Real.norm_eq_abs, AddCircle.coe_add, add_sub_add_left_eq_sub] using bound
  have bound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (by linarith [grid.spacing_positive] : -grid.spacing / 2 ≤ grid.spacing / 2)
    (Filter.Eventually.of_forall (fun u _ => pointwise u))
    ((continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable
      (-grid.spacing / 2) (grid.spacing / 2))
  rw [intervalIntegral.integral_const_mul] at bound
  rw [grid.boxAverage_sub_const probe lipschitz.continuous, abs_div, abs_of_pos grid.spacing_positive]
  exact div_le_div_of_nonneg_right bound grid.spacing_positive.le

theorem Grid.boxAverage_lipschitz (grid : Grid domain) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) :
    LipschitzWith constant (grid.boxAverage probe) := by
  apply LipschitzWith.of_dist_le_mul
  intro left right
  have leftContinuous : Continuous (fun u : ℝ => probe (left + (u : Position domain))) :=
    lipschitz.continuous.comp (continuous_const.add (AddCircle.continuous_mk' domain.length))
  have rightContinuous : Continuous (fun u : ℝ => probe (right + (u : Position domain))) :=
    lipschitz.continuous.comp (continuous_const.add (AddCircle.continuous_mk' domain.length))
  have identity : grid.boxAverage probe left - grid.boxAverage probe right =
      (∫ u in -grid.spacing / 2..grid.spacing / 2,
        probe (left + (u : Position domain)) - probe (right + (u : Position domain))) / grid.spacing := by
    rw [boxAverage, boxAverage, intervalIntegral.integral_sub
      (leftContinuous.intervalIntegrable _ _) (rightContinuous.intervalIntegrable _ _)]
    ring
  have pointwise (u : ℝ) :
      ‖probe (left + (u : Position domain)) - probe (right + (u : Position domain))‖ ≤
        (constant : ℝ) * dist left right := by
    simpa only [Real.dist_eq, Real.norm_eq_abs, dist_add_right] using
      lipschitz.dist_le_mul (left + (u : Position domain)) (right + (u : Position domain))
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -grid.spacing / 2) (b := grid.spacing / 2) (fun u _ => pointwise u)
  have width : grid.spacing / 2 - -grid.spacing / 2 = grid.spacing := by ring
  rw [width, abs_of_pos grid.spacing_positive] at bound
  rw [Real.dist_eq, identity, abs_div, abs_of_pos grid.spacing_positive]
  exact (div_le_div_of_nonneg_right bound grid.spacing_positive.le).trans_eq
    (mul_div_cancel_right₀ _ grid.spacing_positive.ne')

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.boxAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.boxAverage

/-- info: 'Navier.Spatial.Grid.average_eq_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_eq_box

/-- info: 'Navier.Spatial.Grid.boxAverage_sub_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.boxAverage_sub_const

/-- info: 'Navier.Spatial.Grid.boxAverage_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.boxAverage_error

/-- info: 'Navier.Spatial.Grid.boxAverage_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.boxAverage_lipschitz
