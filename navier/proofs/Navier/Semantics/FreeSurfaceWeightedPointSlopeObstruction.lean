import Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions

/-! Explicit finite coherent heights obstruct an unweighted-energy point-slope operator. -/

namespace Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceGlobalStateSpace FreeSurfacePhysicalFourier
open FreeSurfaceWeightedPointSlopeRegressions
open scoped Topology ENNReal BigOperators RealInnerProductSpace BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def nominalPoint : Point := ⟨⟨1, 1, 1, 1, 1⟩, by
  constructor <;> norm_num [FreeSurfacePhysical.lower, FreeSurfacePhysical.upper]⟩

def axisEmbedding : ℕ ↪ Index := ⟨xAxis, xAxis_injective⟩
def axisBand (N : ℕ) : Finset Index := (Finset.range N).map axisEmbedding

theorem axisBand_card (N : ℕ) : (axisBand N).card = N := by simp [axisBand]

theorem mem_axisBand (N : ℕ) (i : Index) : i ∈ axisBand N ↔ ∃ n < N, xAxis n = i := by
  simp only [axisBand, Finset.mem_map, Finset.mem_range, axisEmbedding, Function.Embedding.coeFn_mk]

def axisState (N : ℕ) : State nominalPoint :=
  ∑ i ∈ axisBand N, lp.single (E := fun j : Index => X nominalPoint (frequency j)) 2 i
    (physicalCell nominalPoint i ((waveNumber (frequency i))⁻¹ • sinePhase))

theorem axisState_coordinate (N : ℕ) (i : Index) :
    axisState N i = if i ∈ axisBand N then physicalCell nominalPoint i
      ((waveNumber (frequency i))⁻¹ • sinePhase) else 0 := by
  simp only [axisState, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]

theorem axisState_height (N : ℕ) (i : Index) (inside : i ∈ axisBand N) :
    physicalHeight nominalPoint (frequency i) (axisState N i) = (waveNumber (frequency i))⁻¹ • sinePhase := by
  rw [axisState_coordinate, if_pos inside, physicalCell_height]

theorem sinePhase_norm_sq : ‖sinePhase‖ ^ 2 = 1 := by
  norm_num [PiLp.norm_sq_eq_of_L2, sinePhase, Fin.sum_univ_two]

theorem axisState_norm_sq_le (N : ℕ) : ‖axisState N‖ ^ 2 ≤ 2 * (N : ℝ) := by
  rw [lp2_norm_sq, tsum_eq_sum (s := axisBand N) (fun i outside => by
    rw [axisState_coordinate, if_neg outside]; simp)]
  calc
    _ ≤ ∑ _i ∈ axisBand N, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i inside
      rw [axisState_coordinate, if_pos inside, physicalCell_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, sinePhase_norm_sq, mul_one]
      simp only [restoringWeight, nominalPoint, one_mul]
      rw [inv_pow, ← div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos (waveNumber_pos (frequency i)))).mpr
      nlinarith [waveNumber_ge_one (frequency i)]
    _ = 2 * (N : ℝ) := by simp [axisBand_card]; ring

theorem waveNumber_xAxis (n : ℕ) : waveNumber (frequency (xAxis n)) = (n : ℝ) + 1 := by
  have square := waveNumber_sq (frequency (xAxis n))
  norm_num [waveSquare, frequency, xAxis] at square
  change waveNumber (frequency (xAxis n)) ^ 2 = ((n : ℝ) + 1) ^ 2 at square
  nlinarith [waveNumber_pos (frequency (xAxis n))]

theorem axis_gradient_origin (n : ℕ) :
    gradient (xAxis n).1 ((waveNumber (frequency (xAxis n)))⁻¹ • sinePhase) 0 =
      WithLp.toLp 2 ![Real.sqrt 2, 0] := by
  rw [waveNumber_xAxis]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [gradient, FreeSurfaceHorizontalRealization.slope, directionFactor, angle, sinePhase, xAxis]
  field_simp

theorem axisState_slope_origin (N : ℕ) :
    finiteGradient nominalPoint (axisBand N) (axisState N) 0 =
      (N : ℝ) • WithLp.toLp 2 ![Real.sqrt 2, 0] := by
  calc
    _ = ∑ i ∈ axisBand N, gradient i.1 (physicalHeight nominalPoint (frequency i) (axisState N i)) 0 := by
      rw [finiteGradient_eq_sum, Finset.sum_apply]
    _ = ∑ _i ∈ axisBand N, WithLp.toLp 2 ![Real.sqrt 2, 0] := by
      apply Finset.sum_congr rfl
      intro i inside
      rw [axisState_height N i inside]
      obtain ⟨n, _, rfl⟩ := (mem_axisBand N i).mp inside
      exact axis_gradient_origin n
    _ = _ := by rw [Finset.sum_const, axisBand_card, Nat.cast_smul_eq_nsmul]

theorem axisState_slope_norm_sq (N : ℕ) :
    ‖finiteGradient nominalPoint (axisBand N) (axisState N) 0‖ ^ 2 = 2 * (N : ℝ) ^ 2 := by
  rw [axisState_slope_origin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have vector : ‖(WithLp.toLp 2 ![Real.sqrt 2, 0] : SlopeVector)‖ ^ 2 = 2 := by
    norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt]
  rw [vector]
  ring

/-- Every witness is a finite physical height state, with zero velocity in each retained cell. -/
theorem finite_unweighted_energy_obstruction (C : ℝ) (nonnegative : 0 ≤ C) :
    ∃ N : ℕ, ‖axisState N‖ ^ 2 ≤ 2 * (N : ℝ) ∧
      ‖finiteGradient nominalPoint (axisBand N) (axisState N) 0‖ ^ 2 = 2 * (N : ℝ) ^ 2 ∧
      C * ‖axisState N‖ < ‖finiteGradient nominalPoint (axisBand N) (axisState N) 0‖ := by
  obtain ⟨N, large⟩ := exists_nat_gt (C ^ 2 + 1)
  have positive : 0 < (N : ℝ) := by nlinarith [sq_nonneg C]
  have product := mul_lt_mul_of_pos_right (show C ^ 2 < (N : ℝ) by linarith) positive
  have state := axisState_norm_sq_le N
  have scaled := mul_le_mul_of_nonneg_left state (sq_nonneg C)
  have slope := axisState_slope_norm_sq N
  refine ⟨N, state, slope, ?_⟩
  apply (sq_lt_sq₀ (mul_nonneg nonnegative (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow]
  nlinarith

theorem no_unweighted_point_operator :
    ¬ ∃ T : State nominalPoint →L[ℝ] SlopeVector,
      ∀ N : ℕ, T (axisState N) = finiteGradient nominalPoint (axisBand N) (axisState N) 0 := by
  rintro ⟨T, correct⟩
  obtain ⟨N, _, _, too_large⟩ := finite_unweighted_energy_obstruction ‖T‖ (norm_nonneg _)
  have bounded := T.le_opNorm (axisState N)
  rw [correct N] at bounded
  exact (not_lt_of_ge bounded) too_large

end
end Navier.Semantics.FreeSurfaceWeightedPointSlopeObstruction
