import Navier.FreeSurface.PhaseModel
import Navier.Semantics.FreeSurfacePhaseTaylor

/-! Floor and recurrence errors for the actual integer phase model. -/

namespace Navier.Semantics.FreeSurfacePhaseRounding

open Navier.FreeSurface

noncomputable section

local notation "T" => (PhaseModel.scale : ℝ)

def reducedAngle (phase : ℕ) : ℝ :=
  Real.pi * (PhaseModel.folded phase : ℝ) / (PhaseModel.half : ℝ)

def roundedAngle (phase : ℕ) : ℝ := (PhaseModel.angle phase : ℝ) / T

theorem roundedAngle_nonnegative (phase : ℕ) : 0 ≤ roundedAngle phase := by
  unfold roundedAngle
  positivity

theorem roundedAngle_lt_one (phase : ℕ) : roundedAngle phase < 1 := by
  have bound : (PhaseModel.angle phase : ℝ) < T := by
    exact_mod_cast PhaseModel.angle_bound phase
  unfold roundedAngle
  exact (div_lt_one (by exact_mod_cast PhaseModel.scale_pos)).mpr bound

private theorem division_bounds (numerator denominator : ℕ) (positive : 0 < denominator) :
    ((numerator / denominator : ℕ) : ℝ) * denominator ≤ numerator ∧
      (numerator : ℝ) < (((numerator / denominator : ℕ) : ℝ) + 1) * denominator := by
  have lower := Nat.div_mul_le_self numerator denominator
  have identity := Nat.div_add_mod numerator denominator
  have remainder := Nat.mod_lt numerator positive
  have upper : numerator < (numerator / denominator + 1) * denominator := by nlinarith
  constructor
  · exact_mod_cast lower
  · exact_mod_cast upper

theorem angle_quantization (phase : ℕ) :
    0 ≤ reducedAngle phase - roundedAngle phase ∧
      reducedAngle phase - roundedAngle phase < (5 / 4 : ℝ) / T := by
  have floor := division_bounds (PhaseModel.piWord * PhaseModel.folded phase)
    PhaseModel.half (by norm_num [PhaseModel.half])
  have fold_nonnegative : (0 : ℝ) ≤ PhaseModel.folded phase := by positivity
  have fold_upper : (PhaseModel.folded phase : ℝ) ≤ PhaseModel.eighth := by
    exact_mod_cast PhaseModel.folded_bound phase
  have pi_lower := FreeSurfacePhaseTaylor.pi_q48_bounds.1
  have pi_upper := FreeSurfacePhaseTaylor.pi_q48_bounds.2
  have delta_nonnegative : 0 ≤ Real.pi - 884279719003555 / T := by
    norm_num [PhaseModel.scale, FreeSurfacePhaseTaylor.scale] at pi_lower ⊢
    linarith
  have delta_upper : Real.pi - 884279719003555 / T < 1 / T := by
    norm_num [PhaseModel.scale, FreeSurfacePhaseTaylor.scale] at pi_upper ⊢
    linarith
  have product_lower := mul_nonneg delta_nonnegative fold_nonnegative
  have product_upper := mul_le_mul_of_nonneg_left fold_upper delta_nonnegative
  unfold reducedAngle roundedAngle
  norm_num [PhaseModel.angle, PhaseModel.piWord, PhaseModel.scale, PhaseModel.half,
    PhaseModel.eighth] at floor fold_upper product_lower product_upper delta_upper ⊢
  constructor <;> nlinarith [floor.1, floor.2]

theorem square_quantization (phase : ℕ) :
    0 ≤ roundedAngle phase ^ 2 - (PhaseModel.square phase : ℝ) / T ∧
      roundedAngle phase ^ 2 - (PhaseModel.square phase : ℝ) / T < 1 / T := by
  have floor := division_bounds (PhaseModel.angle phase * PhaseModel.angle phase)
    PhaseModel.scale PhaseModel.scale_pos
  unfold roundedAngle
  norm_num [PhaseModel.square, PhaseModel.scale] at floor ⊢
  constructor <;> nlinarith [floor.1, floor.2]

/-- The unrounded real Taylor recurrence, used only as a comparison sequence. -/
def exactTerm (initial z : ℝ) (offset : ℕ) : ℕ → ℝ
  | 0 => initial
  | index + 1 => exactTerm initial z offset index * z ^ 2 /
      (((2 * index + offset) * (2 * index + offset + 1) : ℕ) : ℝ)

def exactSeries (initial z : ℝ) (offset : ℕ) : ℝ :=
  exactTerm initial z offset 0 - exactTerm initial z offset 1 +
    exactTerm initial z offset 2 - exactTerm initial z offset 3 +
    exactTerm initial z offset 4 - exactTerm initial z offset 5 +
    exactTerm initial z offset 6 - exactTerm initial z offset 7 +
    exactTerm initial z offset 8

private theorem term_floor_error (phase initial offset index : ℕ) (positive : 0 < offset) :
    let current := (PhaseModel.term initial (PhaseModel.square phase) offset index : ℝ) / T
    let next := (PhaseModel.term initial (PhaseModel.square phase) offset (index + 1) : ℝ) / T
    let factor := (((2 * index + offset) * (2 * index + offset + 1) : ℕ) : ℝ)
    0 ≤ current * ((PhaseModel.square phase : ℝ) / T) - next * factor ∧
      current * ((PhaseModel.square phase : ℝ) / T) - next * factor < factor / T := by
  have floor := division_bounds
    (PhaseModel.term initial (PhaseModel.square phase) offset index * PhaseModel.square phase)
    (PhaseModel.denominator offset index)
    (lt_of_lt_of_le PhaseModel.scale_pos (PhaseModel.denominator_ge offset index positive))
  dsimp only
  simp only [PhaseModel.term]
  norm_num [PhaseModel.denominator, PhaseModel.scale] at floor ⊢
  constructor <;> nlinarith [floor.1, floor.2]

theorem term_error (phase initial offset index : ℕ)
    (initial_bound : initial ≤ PhaseModel.scale) (positive : 0 < offset) :
    0 ≤ exactTerm ((initial : ℝ) / T) (roundedAngle phase) offset index -
        (PhaseModel.term initial (PhaseModel.square phase) offset index : ℝ) / T ∧
      exactTerm ((initial : ℝ) / T) (roundedAngle phase) offset index -
        (PhaseModel.term initial (PhaseModel.square phase) offset index : ℝ) / T < 3 / T := by
  induction index with
  | zero => norm_num [exactTerm, PhaseModel.term, PhaseModel.scale]
  | succ index induction =>
      let z := roundedAngle phase
      let factor : ℝ := (((2 * index + offset) * (2 * index + offset + 1) : ℕ) : ℝ)
      let current := (PhaseModel.term initial (PhaseModel.square phase) offset index : ℝ) / T
      let next := (PhaseModel.term initial (PhaseModel.square phase) offset (index + 1) : ℝ) / T
      let ideal := exactTerm ((initial : ℝ) / T) z offset index
      let following := exactTerm ((initial : ℝ) / T) z offset (index + 1)
      have factor_nat : 2 ≤ (2 * index + offset) * (2 * index + offset + 1) := by
        have first : 1 ≤ 2 * index + offset := by omega
        nlinarith
      have factor_lower : 2 ≤ factor := by
        dsimp only [factor]
        exact_mod_cast factor_nat
      have factor_positive : 0 < factor := by linarith
      have recurrence : following * factor = ideal * z ^ 2 := by
        change (ideal * z ^ 2 / factor) * factor = ideal * z ^ 2
        exact div_mul_cancel₀ _ (ne_of_gt factor_positive)
      have previous : 0 ≤ ideal - current ∧ ideal - current < 3 / T := induction
      have current_lower : 0 ≤ current := by dsimp [current]; positivity
      have current_upper : current ≤ 1 := by
        have bound : (PhaseModel.term initial (PhaseModel.square phase) offset index : ℝ) ≤ T := by
          exact_mod_cast (PhaseModel.term_le initial (PhaseModel.square phase) offset index
            (PhaseModel.square_bound phase).le positive).trans initial_bound
        dsimp only [current]
        exact (div_le_one (by exact_mod_cast PhaseModel.scale_pos)).mpr bound
      have square_nonnegative : 0 ≤ z ^ 2 := sq_nonneg _
      have square_upper : z ^ 2 ≤ 1 :=
        pow_le_one₀ (roundedAngle_nonnegative phase) (roundedAngle_lt_one phase).le
      have gap := square_quantization phase
      change 0 ≤ z ^ 2 - (PhaseModel.square phase : ℝ) / T ∧
        z ^ 2 - (PhaseModel.square phase : ℝ) / T < 1 / T at gap
      have floor := term_floor_error phase initial offset index positive
      change 0 ≤ current * ((PhaseModel.square phase : ℝ) / T) - next * factor ∧
        current * ((PhaseModel.square phase : ℝ) / T) - next * factor < factor / T at floor
      have first_lower := mul_nonneg previous.1 square_nonnegative
      have first_upper : (ideal - current) * z ^ 2 < 3 / T := by
        calc
          _ ≤ (ideal - current) * 1 := mul_le_mul_of_nonneg_left square_upper previous.1
          _ = ideal - current := mul_one _
          _ < 3 / T := previous.2
      have second_lower := mul_nonneg current_lower gap.1
      have second_upper : current * (z ^ 2 - (PhaseModel.square phase : ℝ) / T) < 1 / T := by
        calc
          _ ≤ 1 * (z ^ 2 - (PhaseModel.square phase : ℝ) / T) :=
            mul_le_mul_of_nonneg_right current_upper gap.1
          _ = z ^ 2 - (PhaseModel.square phase : ℝ) / T := one_mul _
          _ < 1 / T := gap.2
      have combined_lower : 0 ≤ (following - next) * factor := by
        nlinarith [first_lower, second_lower, floor.1]
      have combined_upper : (following - next) * factor < (3 / T) * factor := by
        have sum_upper : (following - next) * factor < 3 / T + 1 / T + factor / T := by
          nlinarith [floor.2]
        have budget : 3 / T + 1 / T + factor / T ≤ (3 / T) * factor := by
          norm_num [PhaseModel.scale] at ⊢
          nlinarith
        exact sum_upper.trans_le budget
      change 0 ≤ following - next ∧ following - next < 3 / T
      constructor
      · by_contra negative
        have product_negative := mul_neg_of_neg_of_pos (lt_of_not_ge negative) factor_positive
        linarith
      · by_contra not_less
        have product_order := mul_le_mul_of_nonneg_right (le_of_not_gt not_less) factor_positive.le
        linarith

theorem series_rounding_error (phase initial offset : ℕ)
    (initial_bound : initial ≤ PhaseModel.scale) (positive : 0 < offset) :
    |(PhaseModel.series initial (PhaseModel.square phase) offset : ℝ) / T -
        exactSeries ((initial : ℝ) / T) (roundedAngle phase) offset| < 24 / T := by
  have h1 := term_error phase initial offset 1 initial_bound positive
  have h2 := term_error phase initial offset 2 initial_bound positive
  have h3 := term_error phase initial offset 3 initial_bound positive
  have h4 := term_error phase initial offset 4 initial_bound positive
  have h5 := term_error phase initial offset 5 initial_bound positive
  have h6 := term_error phase initial offset 6 initial_bound positive
  have h7 := term_error phase initial offset 7 initial_bound positive
  have h8 := term_error phase initial offset 8 initial_bound positive
  have first : PhaseModel.term initial (PhaseModel.square phase) offset 0 = initial := rfl
  have exact_first : exactTerm ((initial : ℝ) / T) (roundedAngle phase) offset 0 =
      (initial : ℝ) / T := rfl
  unfold exactSeries PhaseModel.series
  push_cast
  rw [first, exact_first, abs_lt]
  norm_num [PhaseModel.scale] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

theorem exactSeries_cosine (z : ℝ) :
    exactSeries 1 z 1 = FreeSurfacePhaseTaylor.cosinePolynomial z := by
  norm_num [exactSeries, exactTerm, FreeSurfacePhaseTaylor.cosinePolynomial,
    Finset.sum_range_succ]
  ring

theorem exactSeries_sine (z : ℝ) :
    exactSeries z z 2 = FreeSurfacePhaseTaylor.sinePolynomial z := by
  norm_num [exactSeries, exactTerm, FreeSurfacePhaseTaylor.sinePolynomial,
    Finset.sum_range_succ]
  ring

theorem cosine_series_rounding (phase : ℕ) :
    |(PhaseModel.series PhaseModel.scale (PhaseModel.square phase) 1 : ℝ) / T -
        FreeSurfacePhaseTaylor.cosinePolynomial (roundedAngle phase)| < 24 / T := by
  have bound := series_rounding_error phase PhaseModel.scale 1 le_rfl (by norm_num)
  have nonzero : T ≠ 0 := by exact_mod_cast (ne_of_gt PhaseModel.scale_pos)
  simpa only [div_self nonzero, exactSeries_cosine] using bound

theorem sine_series_rounding (phase : ℕ) :
    |(PhaseModel.series (PhaseModel.angle phase) (PhaseModel.square phase) 2 : ℝ) / T -
        FreeSurfacePhaseTaylor.sinePolynomial (roundedAngle phase)| < 24 / T := by
  have bound := series_rounding_error phase (PhaseModel.angle phase) 2
    (PhaseModel.angle_bound phase).le (by norm_num)
  change |(PhaseModel.series (PhaseModel.angle phase) (PhaseModel.square phase) 2 : ℝ) / T -
    exactSeries (roundedAngle phase) (roundedAngle phase) 2| < 24 / T at bound
  simpa only [exactSeries_sine] using bound

private theorem angle_error (phase : ℕ) :
    |roundedAngle phase - reducedAngle phase| < (5 / 4 : ℝ) / T := by
  rw [abs_sub_comm, abs_of_nonneg (angle_quantization phase).1]
  exact (angle_quantization phase).2

theorem cosine_series_error (phase : ℕ) :
    |(PhaseModel.series PhaseModel.scale (PhaseModel.square phase) 1 : ℝ) / T -
        Real.cos (reducedAngle phase)| < (105 / 4 : ℝ) / T := by
  have rounding := cosine_series_rounding phase
  have taylor := FreeSurfacePhaseTaylor.abs_cosinePolynomial_sub_cos
    (roundedAngle_nonnegative phase) (roundedAngle_lt_one phase).le
  have perturbation := (Real.abs_cos_sub_cos_le (roundedAngle phase) (reducedAngle phase)).trans_lt
    (angle_error phase)
  have decomposition : (PhaseModel.series PhaseModel.scale (PhaseModel.square phase) 1 : ℝ) / T -
      Real.cos (reducedAngle phase) =
      ((PhaseModel.series PhaseModel.scale (PhaseModel.square phase) 1 : ℝ) / T -
        FreeSurfacePhaseTaylor.cosinePolynomial (roundedAngle phase)) +
      (FreeSurfacePhaseTaylor.cosinePolynomial (roundedAngle phase) - Real.cos (roundedAngle phase)) +
      (Real.cos (roundedAngle phase) - Real.cos (reducedAngle phase)) := by ring
  rw [decomposition]
  apply lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  norm_num [FreeSurfacePhaseTaylor.scale, PhaseModel.scale] at rounding taylor perturbation ⊢
  linarith

theorem sine_series_error (phase : ℕ) :
    |(PhaseModel.series (PhaseModel.angle phase) (PhaseModel.square phase) 2 : ℝ) / T -
        Real.sin (reducedAngle phase)| < (105 / 4 : ℝ) / T := by
  have rounding := sine_series_rounding phase
  have taylor := FreeSurfacePhaseTaylor.abs_sinePolynomial_sub_sin
    (roundedAngle_nonnegative phase) (roundedAngle_lt_one phase).le
  have perturbation := (Real.abs_sin_sub_sin_le (roundedAngle phase) (reducedAngle phase)).trans_lt
    (angle_error phase)
  have decomposition : (PhaseModel.series (PhaseModel.angle phase) (PhaseModel.square phase) 2 : ℝ) / T -
      Real.sin (reducedAngle phase) =
      ((PhaseModel.series (PhaseModel.angle phase) (PhaseModel.square phase) 2 : ℝ) / T -
        FreeSurfacePhaseTaylor.sinePolynomial (roundedAngle phase)) +
      (FreeSurfacePhaseTaylor.sinePolynomial (roundedAngle phase) - Real.sin (roundedAngle phase)) +
      (Real.sin (roundedAngle phase) - Real.sin (reducedAngle phase)) := by ring
  rw [decomposition]
  apply lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  norm_num [FreeSurfacePhaseTaylor.scale, PhaseModel.scale] at rounding taylor perturbation ⊢
  linarith

end

end Navier.Semantics.FreeSurfacePhaseRounding
