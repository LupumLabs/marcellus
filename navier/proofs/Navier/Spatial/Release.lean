import Navier.Spatial.Barycentric
import Navier.Spatial.BoxAverage

/-! Weak readout bounds for the barycentric atomic release. -/

namespace Navier.Spatial

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

private theorem interval_abs_below (lower upper sample : ℝ) (ordered : lower ≤ upper)
    (below : sample ≤ lower) :
    (∫ x in lower..upper, |x - sample|) = (upper^2 - lower^2) / 2 - (upper - lower) * sample := by
  have equal : Set.EqOn (fun x : ℝ => |x - sample|) (fun x => x - sample) (Set.uIcc lower upper) := by
    intro x within
    rw [Set.uIcc_of_le ordered] at within
    exact abs_of_nonneg (by linarith [within.1])
  rw [intervalIntegral.integral_congr equal,
    intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => sample)
      (a := lower) (b := upper) (μ := volume)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

private theorem interval_abs_above (lower upper sample : ℝ) (ordered : lower ≤ upper)
    (above : upper ≤ sample) :
    (∫ x in lower..upper, |x - sample|) = (upper - lower) * sample - (upper^2 - lower^2) / 2 := by
  have equal : Set.EqOn (fun x : ℝ => |x - sample|) (fun x => sample - x) (Set.uIcc lower upper) := by
    intro x within
    rw [Set.uIcc_of_le ordered] at within
    change |x - sample| = sample - x
    rw [abs_of_nonpos (by linarith [within.2])]
    ring
  rw [intervalIntegral.integral_congr equal,
    intervalIntegral.integral_sub (f := fun _ : ℝ => sample) (g := fun x : ℝ => x)
      (a := lower) (b := upper) (μ := volume)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

theorem barycentric_box_distance (spacing fraction : ℝ) (positive : 0 < spacing)
    (within : fraction ∈ Set.Icc (0 : ℝ) 1) :
    (1 - fraction) * (∫ u in -spacing / 2..spacing / 2, |u - fraction * spacing|) / spacing +
      fraction * (∫ u in -spacing / 2..spacing / 2, |u - (fraction - 1) * spacing|) / spacing ≤
        spacing / 2 := by
  have ordered : -spacing / 2 ≤ spacing / 2 := by linarith
  have lower : 0 ≤ fraction * spacing := mul_nonneg within.1 positive.le
  have upper : fraction * spacing ≤ spacing := by nlinarith [within.2]
  by_cases half : fraction ≤ 1 / 2
  · have inside : fraction * spacing ≤ spacing / 2 := by nlinarith
    have outside : (fraction - 1) * spacing ≤ -spacing / 2 := by nlinarith
    rw [interval_abs_sub _ _ _ (by linarith) inside, interval_abs_below _ _ _ ordered outside]
    have factor := mul_nonneg (sq_nonneg (fraction - 1 / 2)) (by linarith [within.1] : 0 ≤ fraction + 1)
    field_simp [positive.ne']
    nlinarith [mul_nonneg factor positive.le]
  · have outside : spacing / 2 ≤ fraction * spacing := by nlinarith
    have inside : -spacing / 2 ≤ (fraction - 1) * spacing := by nlinarith
    rw [interval_abs_above _ _ _ ordered outside,
      interval_abs_sub _ _ _ inside (by nlinarith)]
    have factor := mul_nonneg (sq_nonneg (fraction - 1 / 2)) (by linarith [within.2] : 0 ≤ 2 - fraction)
    field_simp [positive.ne']
    nlinarith [mul_nonneg factor positive.le]

variable {domain : Domain} {grid : Grid domain} {point : Position domain}

def Barycentric.observe (release : Barycentric grid point) (probe : Position domain → ℝ) : ℝ :=
  (1 - release.fraction.val) * grid.average probe release.left +
    release.fraction.val * grid.average probe release.right

theorem Barycentric.reconstruct_readout (release : Barycentric grid point) (stock : ℝ≥0)
    (probe : Position domain → ℝ) (integrable : Integrable probe) :
    (∫ point, probe point * grid.reconstruct (fun i => (release.amounts stock i : ℝ)) point) =
      (stock : ℝ) * release.observe probe := by
  rw [grid.reconstruct_readout _ probe integrable]
  calc
    _ = (stock : ℝ) * ∑ i, (release.weights i : ℝ) * grid.average probe i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [amounts, NNReal.coe_mul]
      ring
    _ = _ := by rw [release.weights_readout]; rfl

theorem Barycentric.observe_bound (release : Barycentric grid point) (probe : Position domain → ℝ)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) : |release.observe probe| ≤ bound := by
  have leftNonnegative := sub_nonneg.mpr release.fraction.property.2.le
  have rightNonnegative := release.fraction.property.1
  calc
    |release.observe probe| ≤ |(1 - release.fraction.val) * grid.average probe release.left| +
        |release.fraction.val * grid.average probe release.right| := abs_add_le _ _
    _ = (1 - release.fraction.val) * |grid.average probe release.left| +
        release.fraction.val * |grid.average probe release.right| := by
      rw [abs_mul, abs_mul, abs_of_nonneg leftNonnegative, abs_of_nonneg rightNonnegative]
    _ ≤ (1 - release.fraction.val) * (bound : ℝ) + release.fraction.val * (bound : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (grid.average_bound probe bound bounded _) leftNonnegative)
        (mul_le_mul_of_nonneg_left (grid.average_bound probe bound bounded _) rightNonnegative)
    _ = bound := by ring

theorem Barycentric.observe_error (release : Barycentric grid point) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe) :
    |release.observe probe - probe point| ≤ (constant : ℝ) * grid.spacing / 2 := by
  have integrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have left := grid.boxAverage_error probe constant lipschitz (grid.center release.left)
    (release.fraction.val * grid.spacing)
  rw [← grid.average_eq_box probe integrable release.left, release.locates] at left
  have right := grid.boxAverage_error probe constant lipschitz (grid.center release.left + grid.spacing)
    ((release.fraction.val - 1) * grid.spacing)
  have shifted : grid.center release.left + grid.spacing + (release.fraction.val - 1) * grid.spacing =
      grid.center release.left + release.fraction.val * grid.spacing := by ring
  rw [shifted, release.locates, ← grid.center_next,
    ← grid.average_eq_box probe integrable (grid.next release.left)] at right
  have leftNonnegative := sub_nonneg.mpr release.fraction.property.2.le
  have rightNonnegative := release.fraction.property.1
  have identity : release.observe probe - probe point =
      (1 - release.fraction.val) * (grid.average probe release.left - probe point) +
        release.fraction.val * (grid.average probe release.right - probe point) := by
    dsimp [observe]
    ring
  rw [identity]
  calc
    _ ≤ |(1 - release.fraction.val) * (grid.average probe release.left - probe point)| +
        |release.fraction.val * (grid.average probe release.right - probe point)| := abs_add_le _ _
    _ = (1 - release.fraction.val) * |grid.average probe release.left - probe point| +
        release.fraction.val * |grid.average probe release.right - probe point| := by
      rw [abs_mul, abs_mul, abs_of_nonneg leftNonnegative, abs_of_nonneg rightNonnegative]
    _ ≤ (1 - release.fraction.val) * ((constant : ℝ) *
          (∫ u in -grid.spacing / 2..grid.spacing / 2, |u - release.fraction.val * grid.spacing|) / grid.spacing) +
        release.fraction.val * ((constant : ℝ) *
          (∫ u in -grid.spacing / 2..grid.spacing / 2, |u - (release.fraction.val - 1) * grid.spacing|) /
            grid.spacing) := add_le_add (mul_le_mul_of_nonneg_left left leftNonnegative)
              (mul_le_mul_of_nonneg_left right rightNonnegative)
    _ = (constant : ℝ) * ((1 - release.fraction.val) *
          (∫ u in -grid.spacing / 2..grid.spacing / 2, |u - release.fraction.val * grid.spacing|) / grid.spacing +
        release.fraction.val *
          (∫ u in -grid.spacing / 2..grid.spacing / 2, |u - (release.fraction.val - 1) * grid.spacing|) /
            grid.spacing) := by ring
    _ ≤ (constant : ℝ) * (grid.spacing / 2) := mul_le_mul_of_nonneg_left
      (barycentric_box_distance grid.spacing release.fraction.val grid.spacing_positive
        ⟨release.fraction.property.1, release.fraction.property.2.le⟩) constant.property
    _ = _ := by ring

theorem Barycentric.observe_error_bounded (release : Barycentric grid point) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) :
    |release.observe probe - probe point| ≤ min (2 * (bound : ℝ)) ((constant : ℝ) * grid.spacing / 2) := by
  apply le_min _ (release.observe_error probe constant lipschitz)
  have triangle := abs_sub_le (release.observe probe) 0 (probe point)
  have average := release.observe_bound probe bound bounded
  simp only [sub_zero, zero_sub, abs_neg] at triangle
  linarith [bounded point]

theorem Barycentric.reset_readout (release : Barycentric grid point) (stock : ℝ≥0)
    (field : Fin grid.cells → ℝ) (probe : Position domain → ℝ) (integrable : Integrable probe) :
    (∫ point, probe point * grid.reconstruct (release.reset stock field) point) =
      (∫ point, probe point * grid.reconstruct field point) + (stock : ℝ) * release.observe probe := by
  have deposited := release.reconstruct_readout stock probe integrable
  rw [grid.reconstruct_readout _ probe integrable] at deposited
  rw [grid.reconstruct_readout _ probe integrable, grid.reconstruct_readout _ probe integrable]
  simp_rw [reset, mul_add, Finset.sum_add_distrib]
  rw [deposited]

theorem Barycentric.reset_error (release : Barycentric grid point) (stock : ℝ≥0)
    (field : Fin grid.cells → ℝ) (probe : Position domain → ℝ)
    (constant : ℝ≥0) (lipschitz : LipschitzWith constant probe)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) :
    |(∫ x, probe x * grid.reconstruct (release.reset stock field) x) -
      ((∫ x, probe x * grid.reconstruct field x) +
        ∫ x, probe x ∂((stock : ℝ≥0∞) • Measure.dirac point))| ≤
      (stock : ℝ) * min (2 * (bound : ℝ)) ((constant : ℝ) * grid.spacing / 2) := by
  have integrable : Integrable probe := lipschitz.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [release.reset_readout stock field probe integrable, integral_smul_measure, integral_dirac]
  simp only [ENNReal.coe_toReal, smul_eq_mul, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    NNReal.abs_eq]
  exact mul_le_mul_of_nonneg_left (release.observe_error_bounded probe constant lipschitz bound bounded)
    stock.property

theorem Barycentric.stock_error (release : Barycentric grid point) (stock other : ℝ≥0)
    (probe : Position domain → ℝ) (integrable : Integrable probe)
    (bound : ℝ≥0) (bounded : ∀ point, |probe point| ≤ bound) :
    |(∫ x, probe x * grid.reconstruct (fun i => (release.amounts stock i : ℝ)) x) -
      (∫ x, probe x * grid.reconstruct (fun i => (release.amounts other i : ℝ)) x)| ≤
        |(stock : ℝ) - (other : ℝ)| * (bound : ℝ) := by
  rw [release.reconstruct_readout stock probe integrable, release.reconstruct_readout other probe integrable,
    ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (release.observe_bound probe bound bounded) (abs_nonneg _)

end
end Navier.Spatial

/-- info: 'Navier.Spatial.barycentric_box_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.barycentric_box_distance

/-- info: 'Navier.Spatial.Barycentric.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.observe

/-- info: 'Navier.Spatial.Barycentric.reconstruct_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.reconstruct_readout

/-- info: 'Navier.Spatial.Barycentric.observe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.observe_bound

/-- info: 'Navier.Spatial.Barycentric.observe_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.observe_error

/-- info: 'Navier.Spatial.Barycentric.observe_error_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.observe_error_bounded

/-- info: 'Navier.Spatial.Barycentric.reset_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.reset_readout

/-- info: 'Navier.Spatial.Barycentric.reset_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.reset_error

/-- info: 'Navier.Spatial.Barycentric.stock_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.stock_error
