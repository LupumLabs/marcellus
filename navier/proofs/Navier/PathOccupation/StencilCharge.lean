import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Navier.PathOccupation.StencilCharge

private theorem neighbor_le {rate mass error : ℝ}
    (rate_nonneg : 0 ≤ rate) (has_mass : (13 / 100) * rate ≤ mass) :
    (rate * error) ^ 2 / mass ≤ (100 / 13) * (rate * error ^ 2) := by
  rcases rate_nonneg.eq_or_lt with zero | positive
  · simp [← zero]
  · calc
      (rate * error) ^ 2 / mass ≤ (rate * error) ^ 2 / ((13 / 100) * rate) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) has_mass
      _ = _ := by field_simp [positive.ne']

private theorem stay_le {left right mass eL eR : ℝ} (left_nonneg : 0 ≤ left)
    (right_nonneg : 0 ≤ right) (total_rate : left + right ≤ 1 / 8)
    (stay_mass : 19 / 20 ≤ mass) :
    (right * eR - left * eL) ^ 2 / mass ≤ (5 / 38) * (left * eL ^ 2 + right * eR ^ 2) := by
  let impulse := left * eL ^ 2 + right * eR ^ 2
  have impulse_nonneg : 0 ≤ impulse := by dsimp [impulse]; positivity
  have cross : 0 ≤ (left * right) * (eL + eR) ^ 2 := by positivity
  have square : (right * eR - left * eL) ^ 2 ≤ (left + right) * impulse := by
    dsimp [impulse]
    nlinarith only [cross]
  calc
    _ ≤ (right * eR - left * eL) ^ 2 / (19 / 20) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) stay_mass
    _ ≤ ((left + right) * impulse) / (19 / 20) :=
      div_le_div_of_nonneg_right square (by norm_num)
    _ ≤ ((1 / 8) * impulse) / (19 / 20) := by gcongr
    _ = _ := by ring

/-- The three transition differences are proportional to the left and right
mean errors. Divisions at a zero rate have zero numerator. -/
noncomputable def charge (left right actualLeft actualRight actualStay q eL eR : ℝ) : ℝ :=
  (left * (q * eL)) ^ 2 / actualLeft + (right * (q * eR)) ^ 2 / actualRight +
    (right * (q * eR) - left * (q * eL)) ^ 2 / actualStay

/-- The local bound preserves the squared wall factor in the numerator. -/
theorem charge_le {left right actualLeft actualRight actualStay q eL eR : ℝ}
    (left_nonneg : 0 ≤ left) (right_nonneg : 0 ≤ right) (total_rate : left + right ≤ 1 / 8)
    (left_mass : (13 / 100) * left ≤ actualLeft)
    (right_mass : (13 / 100) * right ≤ actualRight) (stay_mass : 19 / 20 ≤ actualStay) :
    charge left right actualLeft actualRight actualStay q eL eR ≤
      8 * q ^ 2 * (left * eL ^ 2 + right * eR ^ 2) := by
  have l := neighbor_le (error := q * eL) left_nonneg left_mass
  have r := neighbor_le (error := q * eR) right_nonneg right_mass
  have d := stay_le (eL := q * eL) (eR := q * eR) left_nonneg right_nonneg total_rate stay_mass
  have impulse_nonneg : 0 ≤ left * (q * eL) ^ 2 + right * (q * eR) ^ 2 := by positivity
  calc
    _ ≤ (100 / 13 + 5 / 38) * (left * (q * eL) ^ 2 + right * (q * eR) ^ 2) := by
      unfold charge
      linarith only [l, r, d]
    _ ≤ 8 * (left * (q * eL) ^ 2 + right * (q * eR) ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) impulse_nonneg
    _ = _ := by ring

/-- Use the bracket's dimensionless rates to obtain the unweighted charge
used in the energy estimate. The duration fraction is `s / h`. -/
theorem charge_le_unweighted {left right actualLeft actualRight actualStay q eL eR fraction : ℝ}
    (left_nonneg : 0 ≤ left) (right_nonneg : 0 ≤ right) (total_rate : left + right ≤ 1 / 8)
    (left_rate : left ≤ (3 / 40) * fraction) (right_rate : right ≤ (3 / 40) * fraction)
    (left_mass : (13 / 100) * left ≤ actualLeft)
    (right_mass : (13 / 100) * right ≤ actualRight) (stay_mass : 19 / 20 ≤ actualStay)
    (wall : |q| ≤ 1 / 8) :
    charge left right actualLeft actualRight actualStay q eL eR ≤
      (3 / 320) * fraction * (eL ^ 2 + eR ^ 2) := by
  have wall_sq : q ^ 2 ≤ (1 / 8) ^ 2 := by
    rw [← sq_abs q]
    gcongr
  have impulse_nonneg : 0 ≤ left * eL ^ 2 + right * eR ^ 2 := by positivity
  have impulse_le : left * eL ^ 2 + right * eR ^ 2 ≤
      ((3 / 40) * fraction) * (eL ^ 2 + eR ^ 2) := by
    rw [mul_add]
    gcongr
  calc
    _ ≤ _ := charge_le left_nonneg right_nonneg total_rate left_mass right_mass stay_mass
    _ ≤ 8 * (1 / 8) ^ 2 * (left * eL ^ 2 + right * eR ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wall_sq (by norm_num)) impulse_nonneg
    _ ≤ 8 * (1 / 8) ^ 2 * (((3 / 40) * fraction) * (eL ^ 2 + eR ^ 2)) :=
      mul_le_mul_of_nonneg_left impulse_le (by norm_num)
    _ = _ := by ring

end Navier.PathOccupation.StencilCharge
