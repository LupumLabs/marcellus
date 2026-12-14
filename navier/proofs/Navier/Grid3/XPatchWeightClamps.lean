import Navier.Grid3.XPatchPressure
import Navier.Semantics.FreeSurfacePhaseTaylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Analytic limits for the slot-zero point and integral clamping.
The rounding of the phase and the outward row sum are separate premises. -/

namespace Navier.Grid3.XPatchWeightClamps

open Finset XPatchPressure
open Navier.Semantics

set_option autoImplicit false

private theorem abs_band_le {n : ℕ} (positive : 0 < n) (base : ℝ) (nonnegative : 0 ≤ base)
    (mode : ℕ → ℝ) (mode_bound : ∀ m ∈ range ((n - 1) / 2), |mode m| ≤ 2 * base) :
    |(base + ∑ m ∈ range ((n - 1) / 2), mode m) / n| ≤ base := by
  have size : (1 : ℝ) + 2 * (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show 1 + 2 * ((n - 1) / 2) ≤ n by omega)
  have denominator : 0 < (n : ℝ) := Nat.cast_pos.mpr positive
  rw [abs_div, abs_of_pos denominator]
  apply (div_le_iff₀ denominator).2
  calc
    |base + ∑ m ∈ range ((n - 1) / 2), mode m|
        ≤ |base| + |∑ m ∈ range ((n - 1) / 2), mode m| := abs_add_le _ _
    _ ≤ base + ∑ m ∈ range ((n - 1) / 2), |mode m| := by
      rw [abs_of_nonneg nonnegative]
      exact add_le_add (le_refl base) (abs_sum_le_sum_abs _ _)
    _ ≤ base + ∑ _ ∈ range ((n - 1) / 2), 2 * base :=
      add_le_add (le_refl base) (sum_le_sum mode_bound)
    _ = base * (1 + 2 * (((n - 1) / 2 : ℕ) : ℝ)) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ base * n := mul_le_mul_of_nonneg_left size nonnegative

/-- The true point row survives clamping to the unit interval. -/
theorem point_abs_le_one {n : ℕ} (positive : 0 < n) (plane : ℝ) (i : Fin n) :
    |point n plane i| ≤ 1 := by
  unfold point
  apply abs_band_le positive 1 (by norm_num)
  intro m _
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)

theorem integratedMode_abs_le {n m : ℕ} (modePositive : 0 < m) (start span : ℝ)
    (nonnegative : 0 ≤ span) (i : Fin n) :
    |integratedMode n m start span i| ≤ 2 * span := by
  have frequency : 0 < Real.pi * (m : ℝ) := mul_pos Real.pi_pos (Nat.cast_pos.mpr modePositive)
  have difference : angle n m (start + span) i - angle n m start i = (2 * span) * (Real.pi * (m : ℝ)) := by
    unfold angle
    ring
  rw [integratedMode, abs_div, abs_of_pos frequency]
  apply (div_le_iff₀ frequency).2
  calc
    |Real.sin (angle n m (start + span) i) - Real.sin (angle n m start i)|
        ≤ |angle n m (start + span) i - angle n m start i| := Real.abs_sin_sub_sin_le _ _
    _ = _ := by rw [difference, abs_of_nonneg (mul_nonneg (by positivity) frequency.le)]

/-- The true integrated row survives clamping to an outward span bound. -/
theorem integral_abs_le_span {n : ℕ} (positive : 0 < n) (start span : ℝ)
    (nonnegative : 0 ≤ span) (i : Fin n) :
    |integral n start span i| ≤ span := by
  unfold integral
  exact abs_band_le positive span nonnegative _ fun m _ =>
    integratedMode_abs_le (Nat.succ_pos m) start span nonnegative i

theorem integral_full_turn {n : ℕ} (start : ℝ) (i : Fin n) :
    integral n start 1 i = 1 / n := by
  unfold integral
  have skipped : ∑ m ∈ range ((n - 1) / 2), integratedMode n (m + 1) start 1 i = 0 := by
    apply sum_eq_zero
    intro m _
    exact integratedMode_zero_of_whole_periods n (m + 1) start 1 i (m + 1 : ℕ) (by simp)
  rw [skipped, add_zero]

/-- The exact divisibility condition used to skip a tangent mode. -/
theorem integratedMode_zero_of_divides {n m num den : ℕ} (start : ℝ) (i : Fin n)
    (positive : 0 < den) (whole : den ∣ m * num) :
    integratedMode n m start ((num : ℝ) / den) i = 0 := by
  obtain ⟨cycles, equality⟩ := whole
  apply integratedMode_zero_of_whole_periods n m start _ i (cycles : ℕ)
  have denominator : 0 < (den : ℝ) := Nat.cast_pos.mpr positive
  rw [← mul_div_assoc]
  apply (div_eq_iff denominator.ne').2
  push_cast
  exact_mod_cast (equality.trans (Nat.mul_comm _ _))

theorem point_clamped {n : ℕ} (positive : 0 < n) (plane : ℝ) (i : Fin n)
    (lo hi : ℝ) (lower : lo ≤ point n plane i) (upper : point n plane i ≤ hi) :
    max lo (-1) ≤ point n plane i ∧ point n plane i ≤ min hi 1 := by
  obtain ⟨left, right⟩ := abs_le.mp (point_abs_le_one positive plane i)
  exact ⟨max_le lower left, le_min upper right⟩

theorem integral_clamped {n : ℕ} (positive : 0 < n) (start span : ℝ) (nonnegative : 0 ≤ span)
    (i : Fin n) (lo hi bound : ℝ) (outward : span ≤ bound)
    (lower : lo ≤ integral n start span i) (upper : integral n start span i ≤ hi) :
    max lo (-bound) ≤ integral n start span i ∧ integral n start span i ≤ min hi bound := by
  obtain ⟨left, right⟩ := abs_le.mp (integral_abs_le_span positive start span nonnegative i)
  exact ⟨max_le lower ((neg_le_neg outward).trans left), le_min upper (right.trans outward)⟩

theorem integral_denominator_bounds {m : ℕ} (positive : 0 < m) :
    (884279719003555 : ℝ) * m < Real.pi * 2 ^ 48 * m ∧
      Real.pi * 2 ^ 48 * m < (884279719003556 : ℝ) * m := by
  have scale : FreeSurfacePhaseTaylor.scale = (2 : ℝ) ^ 48 := by
    norm_num [FreeSurfacePhaseTaylor.scale]
  have ⟨lower, upper⟩ := FreeSurfacePhaseTaylor.pi_q48_bounds
  rw [scale] at lower upper
  have p : 0 < (2 : ℝ) ^ 48 := by positivity
  have q : 0 < (m : ℝ) := Nat.cast_pos.mpr positive
  exact ⟨mul_lt_mul_of_pos_right ((div_lt_iff₀ p).mp lower) q,
    mul_lt_mul_of_pos_right ((lt_div_iff₀ p).mp upper) q⟩

theorem trig_denominator_bounds :
    (398065729532860 : ℝ) < Real.sqrt 2 * 2 ^ 48 ∧
      Real.sqrt 2 * 2 ^ 48 < (398065729532861 : ℝ) := by
  have scale : FreeSurfacePhaseTaylor.scale = (2 : ℝ) ^ 48 := by
    norm_num [FreeSurfacePhaseTaylor.scale]
  have ⟨lower, upper⟩ := FreeSurfacePhaseTaylor.sqrt_two_q48_bounds
  rw [scale] at lower upper
  have p : 0 < (2 : ℝ) ^ 48 := by positivity
  exact ⟨(div_lt_iff₀ p).mp lower, (lt_div_iff₀ p).mp upper⟩

/-- A supplied one-unit Q64 phase error costs strictly less than a single Q48 unit. -/
theorem trig_q64_pad {exactTurn roundedTurn : ℝ}
    (phaseError : |exactTurn - roundedTurn| ≤ 1 / 2 ^ 64) :
    |Real.cos (2 * Real.pi * exactTurn) - Real.cos (2 * Real.pi * roundedTurn)| < 1 / 2 ^ 48 ∧
    |Real.sin (2 * Real.pi * exactTurn) - Real.sin (2 * Real.pi * roundedTurn)| < 1 / 2 ^ 48 := by
  have twice : 0 < 2 * Real.pi := by positivity
  have angleError : |2 * Real.pi * exactTurn - 2 * Real.pi * roundedTurn| < 1 / 2 ^ 48 := by
    rw [← mul_sub, abs_mul, abs_of_pos twice]
    calc
      _ ≤ 2 * Real.pi * (1 / 2 ^ 64) := mul_le_mul_of_nonneg_left phaseError twice.le
      _ < 8 * (1 / 2 ^ 64) := mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_four]) (by positivity)
      _ < 1 / 2 ^ 48 := by norm_num
  exact ⟨(Real.abs_cos_sub_cos_le _ _).trans_lt angleError,
    (Real.abs_sin_sub_sin_le _ _).trans_lt angleError⟩

end Navier.Grid3.XPatchWeightClamps

/-- info: 'Navier.Grid3.XPatchWeightClamps.point_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchWeightClamps.point_clamped

/-- info: 'Navier.Grid3.XPatchWeightClamps.integral_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchWeightClamps.integral_clamped

/-- info: 'Navier.Grid3.XPatchWeightClamps.integratedMode_zero_of_divides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchWeightClamps.integratedMode_zero_of_divides

/-- info: 'Navier.Grid3.XPatchWeightClamps.integral_full_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchWeightClamps.integral_full_turn

/-- info: 'Navier.Grid3.XPatchWeightClamps.integral_denominator_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchWeightClamps.integral_denominator_bounds

/-- info: 'Navier.Grid3.XPatchWeightClamps.trig_denominator_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchWeightClamps.trig_denominator_bounds

/-- info: 'Navier.Grid3.XPatchWeightClamps.trig_q64_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchWeightClamps.trig_q64_pad
