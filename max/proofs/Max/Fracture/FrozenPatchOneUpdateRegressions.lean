import Max.Fracture.FrozenPatchOneUpdateDesign

/-! # The rational one-update control and the epoch-two query

Two mass-one signed patches give a common raw run through epoch one at error
allowance `1/100`. A zero-voltage reading at epoch two separates this pair.
An opposite-voltage pair at epoch two certifies an improved fixed upper bound.
-/

namespace Max.FrozenPatchOneUpdateRegressions

open FrozenPatchNoiselessProbeWidth FrozenPatchOneUpdateModel
open FrozenPatchOneUpdateDesign FrozenPatchOneUpdatePhases
open scoped BigOperators

set_option autoImplicit false

noncomputable section

theorem control_radius :
    radius ((3/5 : ℝ)^2) ((4/5 : ℝ)^2) ((1/100 : ℝ)/1) = 89/289 := by
  norm_num [radius, saturation]

theorem control_minimax : OptimalRadius (3/5) 1 (4/5) (1/100) (89/289) := by
  simpa only [control_radius, one_mul] using
    minimax (d := 3/5) (M := 1) (V := 4/5) (ε := 1/100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def highSquares : Fin 2 → ℝ := ![9/25, 1]
private def highWeights : Fin 2 → ℝ := ![225/272, 47/272]
private def lowSquares : Fin 2 → ℝ := ![17/25, 0]
private def lowWeights : Fin 2 → ℝ := ![200/289, 89/289]

def controlHigh : Patch := radialPatch highSquares highWeights
def controlLow : Patch := radialPatch lowSquares lowWeights

private theorem high_squares_nonnegative (i : Fin 2) : 0 ≤ highSquares i := by
  fin_cases i <;> norm_num [highSquares]

private theorem high_weights_nonnegative (i : Fin 2) : 0 ≤ highWeights i := by
  fin_cases i <;> norm_num [highWeights]

private theorem low_squares_nonnegative (i : Fin 2) : 0 ≤ lowSquares i := by
  fin_cases i <;> norm_num [lowSquares]

private theorem low_weights_nonnegative (i : Fin 2) : 0 ≤ lowWeights i := by
  fin_cases i <;> norm_num [lowWeights]

theorem controlHigh_admitted : controlHigh.Admitted (3/5) 1 := by
  refine radialPatch_admitted (by norm_num) _ _ ?_ high_weights_nonnegative ?_
  · intro i
    fin_cases i <;> norm_num [highSquares]
  · norm_num [Fin.sum_univ_two, highWeights]

theorem controlLow_admitted : controlLow.Admitted (3/5) 1 := by
  refine radialPatch_admitted (by norm_num) _ _ ?_ low_weights_nonnegative ?_
  · intro i
    fin_cases i <;> norm_num [lowSquares]
  · norm_num [Fin.sum_univ_two, lowWeights]

theorem control_lifetimes : controlHigh.lifetime = 2 ∧ controlLow.lifetime = 400/289 := by
  constructor
  · rw [controlHigh, radialPatch_lifetime _ _ high_squares_nonnegative high_weights_nonnegative]
    norm_num [Fin.sum_univ_two, highSquares, highWeights]
  · rw [controlLow, radialPatch_lifetime _ _ low_squares_nonnegative low_weights_nonnegative]
    norm_num [Fin.sum_univ_two, lowSquares, lowWeights]

theorem control_lifetime_gap : controlHigh.lifetime - controlLow.lifetime = 178/289 := by
  rw [control_lifetimes.1, control_lifetimes.2]
  norm_num

private theorem controlHigh_heat (t : ℕ) (v : ℝ) :
    controlHigh.heat t v =
      (225/272) * (1 - (9/25)/2)^t * (v^2 + 9/25) + (47/272) * (1 - 1/2)^t * (v^2 + 1) := by
  rw [controlHigh, radialPatch_heat _ _ high_squares_nonnegative high_weights_nonnegative]
  simp [Fin.sum_univ_two, highSquares, highWeights]

private theorem controlLow_heat (t : ℕ) (v : ℝ) :
    controlLow.heat t v =
      (200/289) * (1 - (17/25)/2)^t * (v^2 + 17/25) + (89/289) * v^2 := by
  rw [controlLow, radialPatch_heat _ _ low_squares_nonnegative low_weights_nonnegative]
  simp [Fin.sum_univ_two, lowSquares, lowWeights]

theorem control_epoch_zero (v : ℝ) :
    controlHigh.heat 0 v = v^2 + 8/17 ∧ controlLow.heat 0 v = v^2 + 8/17 := by
  rw [controlHigh_heat, controlLow_heat]
  constructor <;> ring

theorem control_epoch_one (v : ℝ) :
    controlHigh.heat 1 v = (13/17) * v^2 + 281/850 ∧
      controlLow.heat 1 v = (13/17) * v^2 + 132/425 := by
  rw [controlHigh_heat, controlLow_heat]
  constructor <;> ring

theorem control_epoch_zero_difference (v : ℝ) :
    controlHigh.heat 0 v - controlLow.heat 0 v = 0 := by
  rw [(control_epoch_zero v).1, (control_epoch_zero v).2, sub_self]

theorem control_epoch_one_difference (v : ℝ) :
    controlHigh.heat 1 v - controlLow.heat 1 v = 1/50 := by
  rw [(control_epoch_one v).1, (control_epoch_one v).2]
  ring

/-- The witness covers every real signed voltage through epoch one. -/
theorem control_overlap {t : ℕ} (deadline : t ≤ 1) (v : ℝ) :
    |controlHigh.heat t v - controlLow.heat t v| ≤ 2 * (1/100 : ℝ) := by
  interval_cases t
  · norm_num [control_epoch_zero_difference]
  · norm_num [control_epoch_one_difference]

theorem control_epoch_two_zero_difference :
    controlHigh.heat 2 0 - controlLow.heat 2 0 = 817/21250 := by
  rw [controlHigh_heat, controlLow_heat]
  norm_num

theorem control_epoch_two_gap_exceeds_error :
    2 * (1/100 : ℝ) < |controlHigh.heat 2 0 - controlLow.heat 2 0| := by
  rw [control_epoch_two_zero_difference]
  norm_num

/-- Allowing epoch two admits a query whose raw intervals are disjoint. -/
theorem control_epoch_two_no_shared_response :
    ¬ ∃ y : ℝ, |y - controlHigh.heat 2 0| ≤ 1/100 ∧ |y - controlLow.heat 2 0| ≤ 1/100 := by
  rintro ⟨y, high, low⟩
  linarith [control_epoch_two_zero_difference, neg_le_of_abs_le high, le_of_abs_le low]

def epochTwoContrast (z : ℝ) : ℝ := (1 - z/2)^2 * (z + 31/1650) - 31/1650

/-- Factored residuals bound the cubic on the entire active interval. -/
theorem epochTwoContrast_bounds {z : ℝ} (lower : 9/25 ≤ z) (upper : z ≤ 1) :
    519/2200 ≤ epochTwoContrast z ∧ epochTwoContrast z ≤ 34680581191/121287375000 := by
  have lowerFactor : epochTwoContrast z - 519/2200 = (z - 9/25) * (1 - z) * (173/66 - z) / 4 := by
    unfold epochTwoContrast
    ring
  have upperFactor : 34680581191/121287375000 - epochTwoContrast z =
      (z - 1619/2475)^2 * (13231/4950 - z) / 4 := by
    unfold epochTwoContrast
    ring
  constructor
  · apply sub_nonneg.mp
    rw [lowerFactor]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)) (by linarith))
      (by norm_num)
  · apply sub_nonneg.mp
    rw [upperFactor]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)

theorem epochTwoContrast_extrema :
    IsLeast (epochTwoContrast '' Set.Icc (9/25) 1) (519/2200) ∧
      IsGreatest (epochTwoContrast '' Set.Icc (9/25) 1) (34680581191/121287375000) := by
  constructor
  · refine ⟨⟨9/25, by norm_num [Set.mem_Icc], by norm_num [epochTwoContrast]⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (epochTwoContrast_bounds hz.1 hz.2).1
  · refine ⟨⟨1619/2475, by norm_num [Set.mem_Icc], by norm_num [epochTwoContrast]⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (epochTwoContrast_bounds hz.1 hz.2).2

def epochTwoVoltage : ℝ := Real.sqrt (31/1650)

theorem epochTwo_voltage_legal : |epochTwoVoltage| ≤ 4/5 ∧ |-epochTwoVoltage| ≤ 4/5 := by
  have positive : |epochTwoVoltage| ≤ 4/5 := by
    rw [epochTwoVoltage, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨positive, by simpa only [abs_neg] using positive⟩

private theorem epochTwo_voltage_squared : epochTwoVoltage^2 = 31/1650 :=
  Real.sq_sqrt (by norm_num)

private theorem epochTwo_mean (P : Patch) (admitted : P.Admitted (3/5) 1) :
    (P.heat 2 epochTwoVoltage + P.heat 2 (-epochTwoVoltage)) / 2 - 31/1650 =
      ∑ i, P.weight i * epochTwoContrast ((P.drive i)^2) := by
  have baseline : (31/1650 : ℝ) = ∑ i, P.weight i * (31/1650) := by
    rw [← Finset.sum_mul, ← Patch.mass, admitted.1, one_mul]
  rw [Patch.heat, Patch.heat, ← Finset.sum_add_distrib, Finset.sum_div, baseline,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = P.weight i * ((1 - (P.drive i)^2/2)^2 * (epochTwoVoltage^2 + (P.drive i)^2) - 31/1650) := by
      unfold rate
      ring
    _ = _ := by rw [epochTwo_voltage_squared, epochTwoContrast]; ring

def epochTwoEstimate (plus minus : ℝ) : ℝ :=
  estimate 1 (519/2200) (34680581191/121287375000) ((plus + minus)/2 - 31/1650)

/-- The fixed schedule uses two legal raw reads at epoch two, with one error
allowance for each read. -/
theorem epochTwoEstimate_error {P : Patch} (admitted : P.Admitted (3/5) 1)
    {plus minus : ℝ} (fitsPlus : |plus - P.heat 2 epochTwoVoltage| ≤ 1/100)
    (fitsMinus : |minus - P.heat 2 (-epochTwoVoltage)| ≤ 1/100) :
    |epochTwoEstimate plus minus - P.lifetime| ≤ 8493534316/34680581191 := by
  have noise : |(plus + minus)/2 - 31/1650 -
      ∑ i, P.weight i * epochTwoContrast ((P.drive i)^2)| ≤ 1/100 := by
    rw [← epochTwo_mean P admitted]
    convert mean_error fitsPlus fitsMinus using 1
    congr 1
    ring
  calc
    |epochTwoEstimate plus minus - P.lifetime| ≤
        1 * (1 - (519/2200) / (34680581191/121287375000)) + 2 * (1/100)/(34680581191/121287375000) := by
      refine estimate_error (lower := 519/2200) (upper := 34680581191/121287375000) (by norm_num)
        admitted epochTwoContrast (by norm_num [epochTwoContrast]) (by norm_num) (by norm_num) ?_ noise
      intro z lo hi
      rw [show (3/5 : ℝ)^2 = 9/25 by norm_num] at lo
      exact epochTwoContrast_bounds lo hi
    _ = _ := by norm_num

theorem epochTwo_radius_lt_one_update :
    (8493534316/34680581191 : ℝ) < radius ((3/5 : ℝ)^2) ((4/5 : ℝ)^2) ((1/100 : ℝ)/1) := by
  rw [control_radius]
  norm_num

end

end Max.FrozenPatchOneUpdateRegressions
