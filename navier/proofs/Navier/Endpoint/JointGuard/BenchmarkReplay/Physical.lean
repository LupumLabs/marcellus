import Navier.Endpoint.JointGuard.BenchmarkReplay.Route

/-! Exact interval averages and observations for the manufactured finite-volume route. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

open MeasureTheory

noncomputable section

def cellAverage (f : ℝ → ℝ) (left right : ℝ) : ℝ :=
  (∫ x in left..right, f x) / (right - left)

private theorem integral_phi (left right : ℝ) :
    (∫ x in left..right, phi x) = (right - left) * (left + right - 1) := by
  simp only [phi]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact continuous_const.intervalIntegrable _ _

private theorem integral_chi (left right : ℝ) :
    (∫ x in left..right, chi x) =
      (2 * right ^ 3 - 3 * right ^ 2 + right) - (2 * left ^ 3 - 3 * left ^ 2 + left) := by
  have expand (x : ℝ) : chi x = 6 * x ^ 2 + (-6) * x + 1 := by
    unfold chi
    ring
  simp only [expand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul (-6 : ℝ) (fun x => x)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, smul_eq_mul]
  ring

theorem initial_cell_average (a b left right : ℝ) (width : left < right) :
    cellAverage (density a b 0) left right =
      1 + a * (left + right - 1) +
        b * (2 * (left ^ 2 + left * right + right ^ 2) - 3 * (left + right) + 1) := by
  simp only [cellAverage, density, zero_div, add_zero]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by simp only [phi, chi] <;> fun_prop) _ _
  all_goals try exact continuous_const.intervalIntegrable _ _
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_phi, integral_chi, smul_eq_mul, mul_one]
  field_simp [sub_ne_zero.mpr width.ne']
  ring

theorem source_cell_average (left right : ℝ) (width : left < right) :
    cellAverage (fun x => x - 1 / 2) left right = (left + right - 1) / 2 := by
  have expand (x : ℝ) : x - 1 / 2 = (1 / 2) * phi x := by
    unfold phi
    ring
  simp only [cellAverage, expand, intervalIntegral.integral_const_mul, integral_phi]
  field_simp [sub_ne_zero.mpr width.ne']

theorem integral_gap_weight (left right : ℝ) :
    (∫ x in left..right, -(chi x) / 16) =
      ((2 * left ^ 3 - 3 * left ^ 2 + left) - (2 * right ^ 3 - 3 * right ^ 2 + right)) / 16 := by
  have expand (x : ℝ) : -(chi x) / 16 = (-1 / 16) * chi x := by ring
  simp only [expand, intervalIntegral.integral_const_mul, integral_chi]
  ring

theorem manufactured_source_step (a b time dt x : ℝ) :
    density a b (time + dt) x = density a b time x + dt * (x - 1 / 2) := by
  unfold density phi
  ring

def physicalCellLeft (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) : ℝ :=
  ((registeredCell N positive shifted i).left : ℝ) / ((3 * N : ℕ) : ℝ)

def physicalCellRight (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) : ℝ :=
  ((registeredCell N positive shifted i).right : ℝ) / ((3 * N : ℕ) : ℝ)

private theorem physicalCell_width (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    physicalCellLeft N positive shifted i < physicalCellRight N positive shifted i := by
  have hunit : (0 : ℝ) < ((3 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) positive)
  exact div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (registeredCell_left_lt_right N positive shifted i)) hunit

theorem registeredInitial_is_cell_average (N : ℕ) (positive : 0 < N) (a b : ℝ) (i : Fin N) :
    registeredInitial N positive a b i =
      cellAverage (density a b 0) (physicalCellLeft N positive false i)
        (physicalCellRight N positive false i) := by
  rw [initial_cell_average a b _ _ (physicalCell_width N positive false i)]
  unfold registeredInitial physicalCellLeft physicalCellRight
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
  push_cast
  field_simp [hN]

theorem registeredSourceIncrement_is_cell_average (N : ℕ) (positive : 0 < N)
    (shifted : Bool) (i : Fin N) :
    registeredSourceIncrement N positive shifted i =
      cellAverage (fun x => x - 1 / 2) (physicalCellLeft N positive shifted i)
        (physicalCellRight N positive shifted i) / (N : ℝ) := by
  rw [source_cell_average _ _ (physicalCell_width N positive shifted i)]
  unfold registeredSourceIncrement physicalCellLeft physicalCellRight
  rw [(registeredCell_numerators N positive shifted i).1]
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
  push_cast
  field_simp [hN]

theorem registeredGapWeight_is_cell_integral (N : ℕ) (positive : 0 < N)
    (shifted : Bool) (i : Fin N) :
    registeredGapWeight N positive shifted i =
      ∫ x in physicalCellLeft N positive shifted i..physicalCellRight N positive shifted i, -(chi x) / 16 := by
  rw [integral_gap_weight]
  unfold registeredGapWeight physicalCellLeft physicalCellRight
  rw [(registeredCell_numerators N positive shifted i).2]
  simp only [registeredChiPrimitive_eq]
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
  push_cast
  field_simp [hN]

theorem registeredGapWeight_is_guard_difference (N : ℕ) (positive : 0 < N)
    (shifted : Bool) (i : Fin N) :
    registeredGapWeight N positive shifted i =
      (∫ x in physicalCellLeft N positive shifted i..physicalCellRight N positive shifted i, 1 + x) -
      (∫ x in physicalCellLeft N positive shifted i..physicalCellRight N positive shifted i,
        1 + x + chi x / 16) := by
  have weight (x : ℝ) : -(chi x) / 16 = (1 + x) - (1 + x + chi x / 16) := by ring
  simp only [registeredGapWeight_is_cell_integral, weight]
  rw [intervalIntegral.integral_sub]
  · exact (continuous_const.add continuous_id).intervalIntegrable _ _
  · exact Continuous.intervalIntegrable (by unfold chi; fun_prop) _ _

theorem fvmStart_zero_is_cell_average (N : ℕ) (positive : 0 < N) (a b : ℝ) (i : Fin N) :
    fvmStart N positive a b 0 i =
      cellAverage (density a b 0) (physicalCellLeft N positive false i)
        (physicalCellRight N positive false i) :=
  registeredInitial_is_cell_average N positive a b i

theorem fvmStart_succ_is_source_remap (N : ℕ) (positive : 0 < N) (a b : ℝ) (k : ℕ) :
    fvmStart N positive a b (k + 1) = (registeredOverlap N positive (shiftAt k)).remap (fun i =>
      fvmStart N positive a b k i +
        cellAverage (fun x => x - 1 / 2) (physicalCellLeft N positive (shiftAt k) i)
          (physicalCellRight N positive (shiftAt k) i) / (N : ℝ)) := by
  simp only [fvmStart, registeredSourceIncrement_is_cell_average]

def cellGuardReading (N : ℕ) (positive : 0 < N) (shifted : Bool)
    (weight : ℝ → ℝ) (threshold : ℝ) (u : Fin N → ℝ) : ℝ :=
  (∑ i, (∫ x in physicalCellLeft N positive shifted i..physicalCellRight N positive shifted i,
    weight x) * u i) - threshold

/-- The replay's signed row is the difference of the two fixed physical guard readings
on the same piecewise constant field at the indicated window offset. -/
theorem fvmGap_is_guard_difference (N : ℕ) (positive : 0 < N) (a b : ℝ) (k : ℕ) (phase : ℝ) :
    let u := fun i => fvmStart N positive a b k i + phase *
      (cellAverage (fun x => x - 1 / 2) (physicalCellLeft N positive (shiftAt k) i)
        (physicalCellRight N positive (shiftAt k) i) / (N : ℝ))
    fvmGap N positive a b k phase =
      cellGuardReading N positive (shiftAt k) (fun x => 1 + x) (37 / 24) u -
        cellGuardReading N positive (shiftAt k) (fun x => 1 + x + chi x / 16) (37 / 24 + 1 / 100) u := by
  simp only [fvmGap, cellGuardReading, registeredGapWeight_is_guard_difference,
    registeredSourceIncrement_is_cell_average, sub_mul, Finset.sum_sub_distrib]
  ring

end

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
