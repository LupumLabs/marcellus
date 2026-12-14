import Navier.Spatial.BoxAverage
import Navier.Arithmetic.TentCoefficient

/-! The physical seam tent and its exact centered-cell integrals on the circle. -/

namespace Navier.Spatial

open MeasureTheory
open Navier.SourceProofs.Arithmetic
open scoped NNReal

noncomputable section

/-- The fixed physical probe, in amount units without another cell-width factor. -/
def seamTent (domain : Domain) (point : Position domain) : ℝ :=
  max (1 - (4 / domain.length) * dist point 0) 0

theorem seamTent_formula (domain : Domain) (point : Position domain) :
    seamTent domain point = max (1 - 4 * dist point 0 / domain.length) 0 := by
  unfold seamTent
  congr 1
  ring

def seamTentConstant (domain : Domain) : ℝ≥0 :=
  ⟨4 / domain.length, div_nonneg (by norm_num) domain.positive.le⟩

theorem seamTent_range (domain : Domain) (point : Position domain) :
    0 ≤ seamTent domain point ∧ seamTent domain point ≤ 1 := by
  have length_positive := domain.positive
  constructor
  · exact le_max_right _ _
  · apply max_le
    · have : 0 ≤ (4 / domain.length) * dist point 0 := by positivity
      linarith
    · norm_num

theorem seamTent_lipschitz (domain : Domain) :
    LipschitzWith (seamTentConstant domain) (seamTent domain) := by
  have length_positive := domain.positive
  have linear : LipschitzWith (seamTentConstant domain)
      (fun point : Position domain => 1 - (4 / domain.length) * dist point 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro left right
    rw [Real.dist_eq, show 1 - (4 / domain.length) * dist left 0 -
      (1 - (4 / domain.length) * dist right 0) =
        -(4 / domain.length) * (dist left 0 - dist right 0) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / domain.length)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le left right 0) (by positivity)
  exact linear.max_const 0

theorem seamTent_continuous (domain : Domain) : Continuous (seamTent domain) :=
  (seamTent_lipschitz domain).continuous

theorem seamTent_integrable (domain : Domain) : Integrable (seamTent domain) :=
  (seamTent_continuous domain).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem seamTent_neg (domain : Domain) (point : Position domain) :
    seamTent domain (-point) = seamTent domain point := by
  simp [seamTent, dist_zero_right]

theorem seamTent_reflect (domain : Domain) (x : ℝ) :
    seamTent domain ((domain.length - x : ℝ) : Position domain) =
      seamTent domain (x : Position domain) := by
  rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, seamTent_neg]

private theorem dist_coe_eq_abs (domain : Domain) (x : ℝ)
    (within : -domain.length / 2 ≤ x ∧ x ≤ domain.length / 2) :
    dist (x : Position domain) 0 = |x| := by
  rw [dist_zero_right]
  apply (AddCircle.norm_coe_eq_abs_iff domain.length domain.positive.ne').mpr
  rw [abs_of_pos domain.positive]
  exact abs_le.mpr ⟨by linarith [within.1], within.2⟩

/-- On the folded cell interval, circular distance gives the ordinary truncated tent.
Past half a period both sides vanish, so the antipodal cell needs no exceptional formula. -/
theorem seamTent_coe (domain : Domain) (x : ℝ)
    (within : -domain.length / 4 ≤ x ∧ x ≤ 3 * domain.length / 4) :
    seamTent domain (x : Position domain) = max (1 - (4 / domain.length) * |x|) 0 := by
  have length_positive := domain.positive
  by_cases half : x ≤ domain.length / 2
  · rw [seamTent, dist_coe_eq_abs domain x ⟨by linarith [domain.positive], half⟩]
  · have positive : 0 < x := by linarith [domain.positive]
    have shifted : (x : Position domain) = ((x - domain.length : ℝ) : Position domain) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have shifted_distance : dist ((x - domain.length : ℝ) : Position domain) 0 =
        domain.length - x := by
      rw [dist_coe_eq_abs domain (x - domain.length) ⟨by linarith, by linarith [domain.positive]⟩,
        abs_of_nonpos (by linarith [domain.positive])]
      ring
    have slope : 0 ≤ 4 / domain.length := by positivity
    have calibrated : (4 / domain.length) * domain.length = 4 :=
      div_mul_cancel₀ _ domain.positive.ne'
    have ordinary : 1 - (4 / domain.length) * x ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (by linarith : domain.length / 4 ≤ x) slope
      nlinarith
    have circular : 1 - (4 / domain.length) * (domain.length - x) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left
        (by linarith : domain.length / 4 ≤ domain.length - x) slope
      nlinarith
    rw [seamTent, shifted, shifted_distance, max_eq_right circular, abs_of_pos positive,
      max_eq_right ordinary]

private theorem integral_linear (slope lower upper : ℝ) :
    (∫ x in lower..upper, 1 - slope * x) =
      upper - lower - slope * (upper ^ 2 - lower ^ 2) / 2 := by
  have multiplied : IntervalIntegrable (fun x : ℝ => slope * x) volume lower upper :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
    (g := fun x : ℝ => slope * x) intervalIntegrable_const multiplied,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, smul_eq_mul]
  ring

private theorem ramp_eq_linear (domain : Domain) (x : ℝ) (inside : x ≤ domain.length / 4) :
    max (1 - (4 / domain.length) * x) 0 = 1 - (4 / domain.length) * x := by
  have length_positive := domain.positive
  apply max_eq_left
  have bounded := mul_le_mul_of_nonneg_left inside
    (by positivity : (0 : ℝ) ≤ 4 / domain.length)
  have calibrated : (4 / domain.length) * domain.length = 4 :=
    div_mul_cancel₀ _ domain.positive.ne'
  nlinarith

private theorem ramp_eq_zero (domain : Domain) (x : ℝ) (outside : domain.length / 4 ≤ x) :
    max (1 - (4 / domain.length) * x) 0 = 0 := by
  have length_positive := domain.positive
  apply max_eq_right
  have bounded := mul_le_mul_of_nonneg_left outside
    (by positivity : (0 : ℝ) ≤ 4 / domain.length)
  have calibrated : (4 / domain.length) * domain.length = 4 :=
    div_mul_cancel₀ _ domain.positive.ne'
  nlinarith

private theorem integral_ramp_full (domain : Domain) (lower upper : ℝ)
    (ordered : lower ≤ upper) (inside : upper ≤ domain.length / 4) :
    (∫ x in lower..upper, max (1 - (4 / domain.length) * x) 0) =
      upper - lower - (4 / domain.length) * (upper ^ 2 - lower ^ 2) / 2 := by
  have same : (∫ x in lower..upper, max (1 - (4 / domain.length) * x) 0) =
      ∫ x in lower..upper, 1 - (4 / domain.length) * x := by
    apply intervalIntegral.integral_congr
    intro x within
    rw [Set.uIcc_of_le ordered] at within
    exact ramp_eq_linear domain x (within.2.trans inside)
  rw [same, integral_linear]

private theorem integral_ramp_zero (domain : Domain) (lower upper : ℝ)
    (ordered : lower ≤ upper) (outside : domain.length / 4 ≤ lower) :
    (∫ x in lower..upper, max (1 - (4 / domain.length) * x) 0) = 0 := by
  have same : (∫ x in lower..upper, max (1 - (4 / domain.length) * x) 0) =
      ∫ _ in lower..upper, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x within
    rw [Set.uIcc_of_le ordered] at within
    exact ramp_eq_zero domain x (outside.trans within.1)
  simp [same]

private theorem integral_ramp_corner (domain : Domain) (lower upper : ℝ)
    (left : lower ≤ domain.length / 4) (right : domain.length / 4 ≤ upper) :
    (∫ x in lower..upper, max (1 - (4 / domain.length) * x) 0) =
      (2 / domain.length) * (domain.length / 4 - lower) ^ 2 := by
  have continuous : Continuous (fun x : ℝ => max (1 - (4 / domain.length) * x) 0) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous.intervalIntegrable lower (domain.length / 4))
    (continuous.intervalIntegrable (domain.length / 4) upper),
    integral_ramp_full domain lower (domain.length / 4) left le_rfl,
    integral_ramp_zero domain (domain.length / 4) upper right le_rfl, add_zero]
  field_simp [domain.positive.ne']
  ring

private theorem integral_symmetric_abs (width : ℝ) (positive : 0 ≤ width) :
    (∫ x in -(width / 2)..width / 2, |x|) = width ^ 2 / 4 := by
  have integrated := interval_abs_sub (-(width / 2)) 0 (width / 2)
    (by linarith) (by linarith)
  simp only [sub_zero] at integrated
  rw [integrated]
  ring

private theorem folded_average {domain : Domain} (grid : Grid domain) (distance : Nat)
    (folded : 2 * distance ≤ grid.cells) :
    (∫ x in (distance : ℝ) * grid.spacing - grid.spacing / 2..
      (distance : ℝ) * grid.spacing + grid.spacing / 2,
        seamTent domain (x : Position domain)) / grid.spacing =
      (TentCoefficient.numerator grid.cells distance : ℝ) / (8 * grid.cells : Nat) := by
  have length_positive := domain.positive
  let lower : ℝ := (distance : ℝ) * grid.spacing - grid.spacing / 2
  let upper : ℝ := (distance : ℝ) * grid.spacing + grid.spacing / 2
  change (∫ x in lower..upper, seamTent domain (x : Position domain)) / grid.spacing = _
  have slope : 0 ≤ 4 / domain.length := by positivity
  have calibrated : (4 / domain.length) * domain.length = 4 :=
    div_mul_cancel₀ _ domain.positive.ne'
  have cells_ne : (grid.cells : ℝ) ≠ 0 := by exact_mod_cast grid.cells_positive.ne'
  have third : 3 * grid.spacing ≤ domain.length := by
    have minimum : (3 : ℝ) ≤ grid.cells := by exact_mod_cast grid.atLeastThree
    have scaled := mul_le_mul_of_nonneg_right minimum grid.spacing_positive.le
    rw [grid.cover_length] at scaled
    exact scaled
  have half : 2 * (distance : ℝ) * grid.spacing ≤ domain.length := by
    have cast : 2 * (distance : ℝ) ≤ grid.cells := by exact_mod_cast folded
    have scaled := mul_le_mul_of_nonneg_right cast grid.spacing_positive.le
    rw [grid.cover_length] at scaled
    exact scaled
  have ordered : lower ≤ upper := by dsimp [lower, upper]; linarith [grid.spacing_positive]
  have lift_interval (x : ℝ) (within : x ∈ Set.Icc lower upper) :
      -domain.length / 4 ≤ x ∧ x ≤ 3 * domain.length / 4 := by
    have product : 0 ≤ (distance : ℝ) * grid.spacing :=
      mul_nonneg (Nat.cast_nonneg _) grid.spacing_positive.le
    dsimp [lower, upper] at within
    constructor <;> nlinarith [within.1, within.2]
  by_cases zero : distance = 0
  · subst distance
    have same : (∫ x in lower..upper, seamTent domain (x : Position domain)) =
        ∫ x in lower..upper, 1 - (4 / domain.length) * |x| := by
      apply intervalIntegral.integral_congr
      intro x within
      rw [Set.uIcc_of_le ordered] at within
      change seamTent domain (x : Position domain) = 1 - (4 / domain.length) * |x|
      rw [seamTent_coe domain x (lift_interval x within)]
      apply max_eq_left
      have bound : |x| ≤ grid.spacing / 2 := by
        apply abs_le.mpr
        dsimp [lower, upper] at within
        simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add] at within
        exact within
      have scaled := mul_le_mul_of_nonneg_left bound slope
      have scaled_third := mul_le_mul_of_nonneg_left third slope
      nlinarith
    rw [same]
    dsimp [lower, upper]
    simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add]
    have multiplied : IntervalIntegrable (fun x : ℝ => (4 / domain.length) * |x|)
        volume (-(grid.spacing / 2)) (grid.spacing / 2) :=
      (continuous_const.mul continuous_id.abs).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
      (g := fun x : ℝ => (4 / domain.length) * |x|) intervalIntegrable_const multiplied,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_symmetric_abs grid.spacing grid.spacing_positive.le, smul_eq_mul]
    rw [show TentCoefficient.numerator grid.cells 0 = 8 * (grid.cells - 1) by
      simp [TentCoefficient.numerator]]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [Nat.cast_sub (by have := grid.atLeastThree; omega : 1 ≤ grid.cells)]
    simp only [Nat.cast_one, Grid.spacing]
    field_simp [domain.positive.ne', cells_ne]
    ring
  · have positive_distance : (1 : ℝ) ≤ distance := by
      exact_mod_cast (by omega : 1 ≤ distance)
    have lower_nonnegative : 0 ≤ lower := by
      have scaled := mul_le_mul_of_nonneg_right positive_distance grid.spacing_positive.le
      dsimp [lower]
      nlinarith [grid.spacing_positive]
    have same : (∫ x in lower..upper, seamTent domain (x : Position domain)) =
        ∫ x in lower..upper, max (1 - (4 / domain.length) * x) 0 := by
      apply intervalIntegral.integral_congr
      intro x within
      rw [Set.uIcc_of_le ordered] at within
      change seamTent domain (x : Position domain) = max (1 - (4 / domain.length) * x) 0
      rw [seamTent_coe domain x (lift_interval x within),
        abs_of_nonneg (lower_nonnegative.trans within.1)]
    rw [same]
    by_cases full : 4 * distance + 2 ≤ grid.cells
    · have cast : 4 * (distance : ℝ) + 2 ≤ grid.cells := by exact_mod_cast full
      have scaled := mul_le_mul_of_nonneg_right cast grid.spacing_positive.le
      rw [grid.cover_length] at scaled
      have inside : upper ≤ domain.length / 4 := by dsimp [upper]; nlinarith
      rw [integral_ramp_full domain lower upper ordered inside]
      simp only [TentCoefficient.numerator, if_neg zero, if_pos full, Nat.cast_mul, Nat.cast_ofNat]
      rw [Nat.cast_sub (by omega : 4 * distance ≤ grid.cells)]
      simp only [Nat.cast_mul, Nat.cast_ofNat, Grid.spacing]
      dsimp [lower, upper, Grid.spacing]
      field_simp [domain.positive.ne', cells_ne]
      ring
    · by_cases corner : 4 * distance < grid.cells + 2
      · have cast_left : 4 * (distance : ℝ) < grid.cells + 2 := by exact_mod_cast corner
        have cast_right : (grid.cells : ℝ) < 4 * (distance : ℝ) + 2 := by
          exact_mod_cast (by omega : grid.cells < 4 * distance + 2)
        have scaled_left := mul_lt_mul_of_pos_right cast_left grid.spacing_positive
        have scaled_right := mul_lt_mul_of_pos_right cast_right grid.spacing_positive
        rw [grid.cover_length] at scaled_right
        have left : lower ≤ domain.length / 4 := by
          dsimp [lower]
          nlinarith [grid.cover_length]
        have right : domain.length / 4 ≤ upper := by dsimp [upper]; nlinarith
        rw [integral_ramp_corner domain lower upper left right]
        simp only [TentCoefficient.numerator, if_neg zero, if_neg full, if_pos corner, Nat.cast_pow]
        rw [Nat.cast_sub (by omega : 4 * distance ≤ grid.cells + 2)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Grid.spacing]
        dsimp [lower, Grid.spacing]
        field_simp [domain.positive.ne', cells_ne]
        ring
      · have cast : (grid.cells : ℝ) + 2 ≤ 4 * (distance : ℝ) := by
          exact_mod_cast (by omega : grid.cells + 2 ≤ 4 * distance)
        have scaled := mul_le_mul_of_nonneg_right cast grid.spacing_positive.le
        have outside : domain.length / 4 ≤ lower := by
          dsimp [lower]
          nlinarith [grid.cover_length]
        rw [integral_ramp_zero domain lower upper ordered outside]
        simp [TentCoefficient.numerator, zero, full, corner]

/-- Every centered physical cell has exactly the executed integer-ratio coefficient.
The result includes the seam, both support corners, odd grids, and the antipode. -/
theorem Grid.seamTent_average {domain : Domain} (grid : Grid domain) (cell : Fin grid.cells) :
    grid.average (seamTent domain) cell =
      (TentCoefficient.numerator grid.cells (min cell.val (grid.cells - cell.val)) : ℝ) /
        (8 * grid.cells : Nat) := by
  rw [Grid.average, grid.cell_integral (seamTent domain) (seamTent_integrable domain) cell]
  by_cases before : cell.val ≤ grid.cells - cell.val
  · rw [Nat.min_eq_left before]
    exact folded_average grid cell.val (by omega)
  · have mirrored : grid.cells - cell.val ≤ cell.val := by omega
    rw [Nat.min_eq_right mirrored]
    have lower : domain.length - grid.upper cell =
        ((grid.cells - cell.val : Nat) : ℝ) * grid.spacing - grid.spacing / 2 := by
      rw [Grid.upper, Grid.center, Nat.cast_sub cell.isLt.le]
      nlinarith [grid.cover_length]
    have upper : domain.length - grid.lower cell =
        ((grid.cells - cell.val : Nat) : ℝ) * grid.spacing + grid.spacing / 2 := by
      rw [Grid.lower, Grid.center, Nat.cast_sub cell.isLt.le]
      nlinarith [grid.cover_length]
    have reflection := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => seamTent domain (x : Position domain))
      (a := grid.lower cell) (b := grid.upper cell) domain.length
    simp only [seamTent_reflect] at reflection
    rw [reflection, lower, upper]
    exact folded_average grid (grid.cells - cell.val) (by omega)

end
end Navier.Spatial

/-- info: 'Navier.Spatial.seamTent_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_formula
/-- info: 'Navier.Spatial.seamTent_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_range
/-- info: 'Navier.Spatial.seamTent_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_lipschitz
/-- info: 'Navier.Spatial.seamTent_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_continuous
/-- info: 'Navier.Spatial.seamTent_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_integrable
/-- info: 'Navier.Spatial.seamTent_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_neg
/-- info: 'Navier.Spatial.seamTent_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_reflect
/-- info: 'Navier.Spatial.seamTent_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.seamTent_coe
/-- info: 'Navier.Spatial.Grid.seamTent_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Spatial.Grid.seamTent_average
