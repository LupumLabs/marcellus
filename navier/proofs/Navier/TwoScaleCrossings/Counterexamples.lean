import Navier.TwoScaleCrossings.Limits
import Mathlib.Analysis.Real.Sqrt

/-! A finite loss of contact from using only the clock-corrected linear launch. -/

namespace Navier.TwoScaleCrossings

noncomputable section

private theorem log_one_sub_lt_quadratic {u : ℝ} (hu : 0 < u) (hunit : u < 1) :
    Real.log (1 - u) < -u - u ^ 2 / 4 := by
  let v := Real.sqrt (1 - u)
  have hv : 0 < v := Real.sqrt_pos.mpr (sub_pos.mpr hunit)
  have hv_sq : v ^ 2 = 1 - u := Real.sq_sqrt (sub_nonneg.mpr hunit.le)
  have hv_lt : v < 1 := by
    by_contra! h
    nlinarith only [h, hu, hv_sq, sq_nonneg (v - 1)]
  have log_eq : Real.log (1 - u) = 2 * Real.log v := by
    rw [← hv_sq, pow_two, Real.log_mul hv.ne' hv.ne']
    ring
  have quadratic : u = 2 * (1 - v) - (1 - v) ^ 2 := by nlinarith only [hv_sq]
  have half_le : u / 2 ≤ 1 - v := by linarith only [quadratic, sq_nonneg (1 - v)]
  have square_le : u ^ 2 / 4 ≤ (1 - v) ^ 2 := by
    rw [show u ^ 2 / 4 = (u / 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (div_nonneg hu.le (by norm_num)) half_le 2
  have strict := Real.log_lt_sub_one_of_pos hv hv_lt.ne
  linarith only [log_eq, strict, quadratic, square_le]

/-- A conservative clock bound which admits the later exactly phased contact. -/
theorem late_phase_crosses_before {q hold : ℝ} (hq : 0 < q) (small : q ≤ 1 / 16)
    (hold_min : 4 / 5 ≤ hold) : crossingTime q (3 / 4) < hold := by
  have phase_admitted : (3 / 4 : ℝ) * q < 1 := by linarith only [small]
  have phase_nonneg : 0 ≤ (3 / 4 : ℝ) * q := mul_nonneg (by norm_num) hq.le
  suffices final_pos : 0 < (lowerNormal q).evolve (-(3 / 4 : ℝ) * q) hold from
    ((crossing_before_hold_iff hq phase_nonneg phase_admitted).2 final_pos).2
  rw [second_flight hq.ne']
  have hfactor := sub_pos.mpr phase_admitted
  have hExp : 1 + (4 / 5 : ℝ) * q ≤ Real.exp (q * hold) := by
    calc
      1 + (4 / 5 : ℝ) * q = ((4 / 5 : ℝ) * q) + 1 := add_comm _ _
      _ ≤ q * hold + 1 := by
        rw [mul_comm (4 / 5 : ℝ) q]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hold_min hq.le) 1
      _ ≤ Real.exp (q * hold) := Real.add_one_le_exp _
  have gain : 0 < q * (1 / 20 - (3 / 5 : ℝ) * q) :=
    mul_pos hq (by linarith only [small])
  have before_exp : 1 < (1 - (3 / 4 : ℝ) * q) * (1 + (4 / 5 : ℝ) * q) := by
    nlinarith only [gain]
  exact sub_pos.mpr (before_exp.trans_le (mul_le_mul_of_nonneg_left hExp hfactor.le))

/-- The linear launch stays inside the lower cells through both holds. -/
theorem linear_late_stays_lower {q firstHold secondHold : ℝ} (hq : 0 < q) (small : q ≤ 1 / 4)
    (first_min : 9 / 10 ≤ firstHold) (first_max : firstHold ≤ 1)
    (second_nonneg : 0 ≤ secondHold) (second_max : secondHold ≤ 9 / 10) :
    (∀ t ≤ firstHold,
      -1 < (lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) t ∧
        (lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) t < 0) ∧
    (∀ t ≤ secondHold,
      -1 < (lowerNormal (q ^ 2)).evolve
        ((lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) firstHold) t ∧
        (lowerNormal (q ^ 2)).evolve
          ((lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) firstHold) t < 0) := by
  have hq₂ : 0 < q ^ 2 := pow_pos hq 2
  have hq₂_max : q ^ 2 ≤ (1 / 16 : ℝ) := by
    calc
      q ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hq.le small 2
      _ = 1 / 16 := by norm_num
  let u := q * firstHold + (3 / 4 : ℝ) * q ^ 2
  let a := 1 - u
  have hClock : 0 < firstHold := (by norm_num : (0 : ℝ) < 9 / 10).trans_le first_min
  have hu : 0 < u := add_pos (mul_pos hq hClock) (mul_pos (by norm_num) hq₂)
  have hu_lt : u < 1 := by
    have hfirst := mul_le_of_le_one_right hq.le first_max
    dsimp only [u]
    linarith only [hfirst, small, hq₂_max]
  have ha : 0 < a := sub_pos.mpr hu_lt
  have hu_low : (9 / 10 : ℝ) * q ≤ u := by
    have hfirst := mul_le_mul_of_nonneg_left first_min hq.le
    dsimp only [u]
    linarith only [hfirst, hq₂]
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) hq.le) hu_low 2
  have hsq_lower : (81 / 400 : ℝ) * q ^ 2 ≤ u ^ 2 / 4 := by nlinarith only [hsq]
  have log_bound : Real.log a < -u - u ^ 2 / 4 := log_one_sub_lt_quadratic hu hu_lt
  have end_neg : a * Real.exp (q * firstHold + q ^ 2 * secondHold) < 1 := by
    rw [← Real.exp_log ha, ← Real.exp_add]
    apply Real.exp_lt_one_iff.mpr
    have htime := mul_le_mul_of_nonneg_left second_max hq₂.le
    have hu_value : u = q * firstHold + (3 / 4 : ℝ) * q ^ 2 := rfl
    linarith only [log_bound, hsq_lower, htime, hu_value, hq₂]
  have first_formula (t : ℝ) :
      (lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) t =
        a * Real.exp (q * t) - 1 := by
    rw [lower_evolve hq.ne']
    dsimp only [linearLaunch, a, u]
    ring
  have second_formula (t : ℝ) :
      (lowerNormal (q ^ 2)).evolve
        ((lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) firstHold) t =
          a * Real.exp (q * firstHold + q ^ 2 * t) - 1 := by
    rw [lower_evolve hq₂.ne', first_formula]
    rw [show 1 + (a * Real.exp (q * firstHold) - 1) = a * Real.exp (q * firstHold) by ring,
      mul_assoc, ← Real.exp_add]
  have inside {exponent : ℝ} (bound : exponent ≤ q * firstHold + q ^ 2 * secondHold) :
      -1 < a * Real.exp exponent - 1 ∧ a * Real.exp exponent - 1 < 0 := by
    have positive := mul_pos ha (Real.exp_pos exponent)
    refine ⟨by linarith only [positive], sub_neg.mpr ?_⟩
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr bound) ha.le).trans_lt end_neg
  constructor
  · intro t ht
    rw [first_formula]
    apply inside
    exact (mul_le_mul_of_nonneg_left ht hq.le).trans
      (le_add_of_nonneg_right (mul_nonneg hq₂.le second_nonneg))
  · intro t ht
    rw [second_formula]
    apply inside
    exact add_le_add_right (mul_le_mul_of_nonneg_left ht hq₂.le) _

/-- On the same positive two-panel rates and clocks, the exact late phase crosses
before the lower-panel exit while the linear launch stays in the lower cells. -/
theorem linear_launch_loses_late_contact {q firstHold secondHold : ℝ}
    (hq : 0 < q) (small : q ≤ 1 / 4) (first_min : 9 / 10 ≤ firstHold)
    (first_max : firstHold ≤ 1) (second_min : 4 / 5 ≤ secondHold)
    (second_max : secondHold ≤ 9 / 10) :
    crossingTime (q ^ 2) (3 / 4) < secondHold ∧
    (∀ t ≤ firstHold,
      (lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) t < 0) ∧
    (∀ t ≤ secondHold,
      (lowerNormal (q ^ 2)).evolve
        ((lowerNormal q).evolve (linearLaunch q (q ^ 2) firstHold (3 / 4)) firstHold) t < 0) := by
  have bound : q ^ 2 ≤ (1 / 16 : ℝ) := by
    calc
      q ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hq.le small 2
      _ = 1 / 16 := by norm_num
  have stays := linear_late_stays_lower hq small first_min first_max
    ((by norm_num : (0 : ℝ) ≤ 4 / 5).trans second_min) second_max
  exact ⟨late_phase_crosses_before (pow_pos hq 2) bound second_min,
    fun t ht ↦ (stays.1 t ht).2, fun t ht ↦ (stays.2 t ht).2⟩

end

end Navier.TwoScaleCrossings
