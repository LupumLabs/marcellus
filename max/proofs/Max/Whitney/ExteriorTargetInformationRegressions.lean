import Max.BackwardEuler.BoundaryReturnRegressions
import Max.Whitney.ExteriorTargetInformation
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Exact common-factor thresholds for finite exterior classes. -/

namespace Max.ExteriorTargetInformationRegressions

set_option autoImplicit false

open BoundaryReturnRegressions (Plane planeForm planeForm_apply unitForm unitForm_apply)
open LocalResidualTarget (HasTail remainder_apply)
open PassiveFeedback (IsMetric)

private def direction : Fin 3 → Plane := ![(1, 0), (0, 1), (3 / 5, 4 / 5)]

def defect (i : Fin 3) : ℚ →ₗ[ℚ] Plane := LinearMap.id.smulRight (direction i)

def target : ℚ →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • LinearMap.id

private def row (a b : ℚ) : Plane →ₗ[ℚ] ℚ :=
  a • LinearMap.fst ℚ ℚ ℚ + b • LinearMap.snd ℚ ℚ ℚ

@[simp] private theorem row_apply (a b : ℚ) (x : Plane) : row a b x = a * x.1 + b * x.2 := rfl

theorem residual_energy (i : Fin 3) (x : ℚ) :
    planeForm (defect i x) (defect i x) = x ^ 2 := by
  fin_cases i <;> norm_num [defect, direction, Prod.smul_mk] <;> ring

private def pairFactor (i j : Fin 3) : Plane →ₗ[ℚ] ℚ :=
  if i.val ≠ 2 ∧ j.val ≠ 2 then row (1 / 2) (1 / 2)
  else if i.val ≠ 1 ∧ j.val ≠ 1 then row (1 / 2) (1 / 4)
  else row (1 / 6) (1 / 2)

/-- Any two exterior cases share an exact linear prediction using both original residual rows. -/
theorem every_pair_exact (i j : Fin 3) (distinct : i ≠ j) :
    ∃ W : Plane →ₗ[ℚ] ℚ, W.comp (defect i) = target ∧ W.comp (defect j) = target := by
  refine ⟨pairFactor i j, ?_⟩
  constructor <;> apply LinearMap.ext <;> intro x <;> fin_cases i <;> fin_cases j <;>
    norm_num at distinct <;> norm_num [pairFactor, defect, direction, Prod.smul_mk, target] <;> ring

def balancedStates : Fin 3 → ℚ := ![-3 / 5, -4 / 5, 1]

/-- The absolute state amplitudes equal the original residual lengths by `residual_energy`. -/
theorem balanced_batch :
    (∑ i, defect i (balancedStates i)) = 0 ∧
      (∑ i, target (balancedStates i)) = (-1 / 5 : ℚ) ∧
      (∑ i, |balancedStates i|) = (12 / 5 : ℚ) := by
  have state₂ : balancedStates (2 : Fin 3) = 1 := rfl
  have direction₂ : direction (2 : Fin 3) = (3 / 5, 4 / 5) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three, state₂]
    simp only [defect, LinearMap.smulRight_apply, LinearMap.id_apply, direction₂]
    apply Prod.ext <;> norm_num [direction, balancedStates, Prod.smul_mk]
  · rw [Fin.sum_univ_three, state₂]
    norm_num [target, balancedStates]
  · rw [Fin.sum_univ_three, state₂]
    norm_num [balancedStates]

def optimalFactor : Plane →ₗ[ℚ] ℚ := row (5 / 12) (5 / 12)

private theorem optimal_error (i : Fin 3) (x : ℚ) :
    (target x - optimalFactor (defect i x)) ^ 2 = (1 / 12 : ℚ) ^ 2 * x ^ 2 := by
  fin_cases i <;> norm_num [optimalFactor, target, defect, direction, Prod.smul_mk] <;> ring

private theorem unit_metric : IsMetric unitForm :=
  ⟨⟨mul_comm⟩, fun _ nonzero => mul_self_pos.mpr nonzero⟩

private theorem plane_metric : IsMetric planeForm := by
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · simp only [planeForm_apply, mul_comm x.1 y.1, mul_comm x.2 y.2]
  · rintro ⟨x, y⟩ nonzero
    rw [planeForm_apply]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => nonzero (Prod.ext hx hy)
      simpa only [hx, zero_mul, zero_add] using mul_self_pos.mpr hy
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg _)

private theorem threshold_sq : (1 / 12 : ℚ) ^ 2 = 1 / 144 := by norm_num

theorem optimal_squared_tails {g : ℚ} (gain : (1 / 144 : ℚ) ≤ g) (i : Fin 3) :
    HasTail planeForm unitForm (defect i) target LinearMap.id optimalFactor g := by
  refine ⟨plane_metric, unit_metric, by simp, (by norm_num : (0 : ℚ) ≤ 1 / 144).trans gain, fun x => ?_⟩
  rw [unitForm_apply, remainder_apply, ← pow_two, optimal_error, residual_energy, threshold_sq]
  exact mul_le_mul_of_nonneg_right gain (sq_nonneg _)

theorem optimal_tails {ε : ℚ} (gain : (1 / 12 : ℚ) ≤ ε) (i : Fin 3) :
    HasTail planeForm unitForm (defect i) target LinearMap.id optimalFactor (ε ^ 2) := by
  have thresholdNonneg : (0 : ℚ) ≤ 1 / 12 := by norm_num
  refine optimal_squared_tails ?_ i
  rw [← threshold_sq]
  exact (sq_le_sq₀ thresholdNonneg (thresholdNonneg.trans gain)).mpr gain

/-- The balanced batch forces the sharp squared gain in the original metric. -/
theorem common_squared_tail_iff (g : ℚ) :
    (∃ W, ∀ i, HasTail planeForm unitForm (defect i) target LinearMap.id W g) ↔
      (1 / 144 : ℚ) ≤ g := by
  constructor
  · rintro ⟨W, tail⟩
    by_contra! below
    rw [← threshold_sq] at below
    let error : Fin 3 → ℚ := fun i => target (balancedStates i) - W (defect i (balancedStates i))
    have bound (i : Fin 3) : |error i| < (1 / 12 : ℚ) * |balancedStates i| := by
      have energy (x : ℚ) : (target x - W (defect i x)) ^ 2 ≤ g * x ^ 2 := by
        simpa only [remainder_apply, unitForm_apply, residual_energy, pow_two] using (tail i).bound x
      have positive : 0 < (balancedStates i) ^ 2 := by
        rw [pow_two]
        apply mul_self_pos.mpr
        fin_cases i <;> norm_num [balancedStates]
      apply (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))).mp
      rw [mul_pow, sq_abs, sq_abs]
      exact (energy _).trans_lt (mul_lt_mul_of_pos_right below positive)
    obtain ⟨balanced, sumTarget, sumNorm⟩ := balanced_batch
    have impossible : (1 / 5 : ℚ) < 1 / 5 := calc
      _ = |∑ i, target (balancedStates i)| := by rw [sumTarget]; norm_num
      _ = |∑ i, error i| := by
        dsimp only [error]
        rw [Finset.sum_sub_distrib, ← map_sum W, balanced, map_zero, sub_zero]
      _ ≤ ∑ i, |error i| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ i, (1 / 12 : ℚ) * |balancedStates i| :=
        Finset.sum_lt_sum (fun i _ => (bound i).le) ⟨0, Finset.mem_univ _, bound 0⟩
      _ = _ := by rw [← Finset.mul_sum, sumNorm]; norm_num
    exact (lt_irrefl _ impossible)
  · exact fun gain => ⟨optimalFactor, optimal_squared_tails gain⟩

theorem common_tail_iff {ε : ℚ} (nonneg : 0 ≤ ε) :
    (∃ W, ∀ i, HasTail planeForm unitForm (defect i) target LinearMap.id W (ε ^ 2)) ↔
      (1 / 12 : ℚ) ≤ ε := by
  rw [common_squared_tail_iff, ← threshold_sq]
  exact sq_le_sq₀ (by norm_num) nonneg

noncomputable section

private abbrev RealPlane := WithLp 2 (ℝ × ℝ)

private def realDirection (i : Fin 2) : RealPlane :=
  WithLp.toLp 2 (if i.val = 0 then 3 / 5 else -(3 / 5), 4 / 5)

private def realDefect (i : Fin 2) : ℝ →ₗ[ℝ] RealPlane := LinearMap.id.smulRight (realDirection i)

private def realTarget : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id

private def realObserve : RealPlane →ₗ[ℝ] ℝ := WithLp.fstₗ 2 ℝ ℝ ℝ

private theorem real_residual_norm (i : Fin 2) (x : ℝ) : ‖realDefect i x‖ = |x| := by
  have unit : ‖realDirection i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    fin_cases i <;> norm_num [realDirection, Real.norm_eq_abs, sq_abs]
  change ‖x • realDirection i‖ = |x|
  rw [norm_smul, unit, mul_one, Real.norm_eq_abs]

/-- The unit batch balances in the observed coordinate and leaves a nonzero omitted sum. -/
theorem projected_unit_batch :
    (∑ i, realObserve (realDefect i 1)) = 0 ∧
      (∑ i, realDefect i 1).snd = (8 / 5 : ℝ) := by
  constructor <;> norm_num [Fin.sum_univ_two, realObserve, realDefect, realDirection]

/-- A proper observation map gives the sharp real tolerance `1 / 2`. -/
theorem projected_common_iff (ε : NNReal) :
    (∃ W : ℝ →ₗ[ℝ] ℝ, ∀ (i : Fin 2) (x : ℝ),
      |realTarget x - W (realObserve (realDefect i x))| ≤ (ε : ℝ) * ‖realDefect i x‖) ↔
      (1 / 2 : ℝ) ≤ (ε : ℝ) := by
  constructor
  · intro factor
    have balanced := (ExteriorTargetInformation.exists_common_iff_balanced realDefect
      (fun _ => realTarget) (fun _ => realObserve) ε).mp factor (fun _ => 1) projected_unit_batch.1
    norm_num [Fin.sum_univ_two, realTarget, real_residual_norm] at balanced
    linarith
  · intro gain
    refine ⟨0, fun i x => ?_⟩
    change |(1 / 2 : ℝ) * x - 0| ≤ (ε : ℝ) * ‖realDefect i x‖
    rw [sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), real_residual_norm]
    exact mul_le_mul_of_nonneg_right gain (abs_nonneg _)

end

end Max.ExteriorTargetInformationRegressions

/-- info: 'Max.ExteriorTargetInformationRegressions.every_pair_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetInformationRegressions.every_pair_exact

/-- info: 'Max.ExteriorTargetInformationRegressions.balanced_batch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetInformationRegressions.balanced_batch

/-- info: 'Max.ExteriorTargetInformationRegressions.common_tail_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetInformationRegressions.common_tail_iff

/-- info: 'Max.ExteriorTargetInformationRegressions.common_squared_tail_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetInformationRegressions.common_squared_tail_iff

/-- info: 'Max.ExteriorTargetInformationRegressions.projected_unit_batch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetInformationRegressions.projected_unit_batch

/-- info: 'Max.ExteriorTargetInformationRegressions.projected_common_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetInformationRegressions.projected_common_iff
