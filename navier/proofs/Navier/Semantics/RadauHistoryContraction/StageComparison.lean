import Navier.Semantics.RadauHistoryContraction.Consistency
import Navier.Semantics.RadauHistoryContraction.Stages

/-! Perturbations through both accepted cuts of the frozen plan. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem input_difference (A : Port L P) (B : Port R P) (Y Z : CoupledHistory L R P)
    {D : ℝ} (distance : (Y.difference Z).weightedNorm ≤ D) :
    (∀ i, ‖coarseWave B.output Y i - coarseWave B.output Z i‖ ≤ (5 / 4) * D) ∧
      ∀ i, ‖fineWave A.output Y i - fineWave A.output Z i‖ ≤ (5 / 4) * D := by
  have scale := mul_le_mul_of_nonneg_left distance (by norm_num : (0 : ℝ) ≤ 5 / 4)
  constructor
  · intro i
    rw [coarse_wave_difference]
    exact ((numerical_input_bound A B (Y.difference Z)).1 i).trans scale
  · intro i
    rw [fine_wave_difference]
    exact ((numerical_input_bound A B (Y.difference Z)).2 i).trans scale

private theorem pair_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s h D : ℝ} (hs : 0 ≤ s) (small : s ≤ 1 / 1024) (sh : s ≤ h) (hD : 0 ≤ D)
    (x y v₀ v₁ w₀ w₁ : E) (state : ‖x - y‖ ≤ D)
    (input : ‖(v₀, v₁) - (w₀, w₁)‖ ≤ (5 / 4) * D) :
    ‖stageValues s x v₀ v₁ - stageValues s y w₀ w₁‖ ≤
      (512 / 511) * (1 + (5 / 4) * h) * D := by
  apply (local_sensitivity hs small _ _ _ _ _ _).trans
  have scaled := (mul_le_mul_of_nonneg_left input hs).trans
    (mul_le_mul_of_nonneg_right sh (by positivity : 0 ≤ (5 / 4) * D))
  have sum := add_le_add state scaled
  nlinarith only [mul_le_mul_of_nonneg_left sum (by norm_num : (0 : ℝ) ≤ 512 / 511)]

/-- A perturbation of the frozen history propagates to every physical stage.
The accepted first fine endpoint has the sharper bound `D`; its value starts
the second solve, whose two forcing samples still come from the frozen plan. -/
theorem stages_perturbation (A : Port L P) (B : Port R P) {h D : ℝ}
    (hh : 0 ≤ h) (small : h ≤ 1/1024) (Y Z : CoupledHistory L R P)
    (distance : (Y.difference Z).weightedNorm ≤ D) :
    (∀ i, ‖coarseStages A B h Y i - coarseStages A B h Z i‖ ≤
      (512/511)*(1+(5/4)*h)*D) ∧
    (∀ j, ‖fineStages A B h Y j - fineStages A B h Z j‖ ≤
      (512/511)*(1+(5/4)*h)*D) ∧
    ‖fineStages A B h Y 1 - fineStages A B h Z 1‖ ≤ D := by
  have state : ‖Y.state-Z.state‖ ≤ D := (Y.difference Z).components_le.1.trans distance
  have hD := (norm_nonneg _).trans state
  have leftState : ‖Y.state.1 - Z.state.1‖ ≤ D := (le_max_left _ _).trans state
  have rightState : ‖Y.state.2 - Z.state.2‖ ≤ D := (le_max_right _ _).trans state
  obtain ⟨cw,fw⟩ := input_difference A B Y Z distance
  have coarseInput (i : Fin 2) : ‖coarseForcing A B Y i - coarseForcing A B Z i‖ ≤ (5/4)*D := by
    unfold coarseForcing
    rw [← map_sub]
    exact (A.input_le _).trans (cw i)
  have fineInput (j : Fin 4) : ‖fineForcing A B Y j - fineForcing A B Z j‖ ≤ (5/4)*D := by
    unfold fineForcing
    rw [← map_sub]
    exact (B.input_le _).trans (fw j)
  have finePair (i j : Fin 4) :
      ‖(fineForcing A B Y i, fineForcing A B Y j) -
        (fineForcing A B Z i, fineForcing A B Z j)‖ ≤ (5/4)*D :=
    max_le (fineInput i) (fineInput j)
  have he : 0 ≤ h/2 := by linarith
  have smaller : h/2 ≤ h := by linarith
  have coarse := pair_perturbation hh small le_rfl hD Y.state.1 Z.state.1
    (coarseForcing A B Y 0) (coarseForcing A B Y 1) (coarseForcing A B Z 0) (coarseForcing A B Z 1)
    leftState (max_le (coarseInput 0) (coarseInput 1))
  have first := pair_perturbation he (smaller.trans small) smaller hD _ _ _ _ _ _ rightState (finePair 0 1)
  let midpoint (X : CoupledHistory L R P) :=
    localEndpoint (h/2) X.state.2 (fineForcing A B X 0) (fineForcing A B X 1)
  have mid : ‖midpoint Y - midpoint Z‖ ≤ D :=
    endpoint_history_sensitivity he (by linarith) rightState (finePair 0 1)
  have second := pair_perturbation he (smaller.trans small) smaller hD _ _ _ _ _ _ mid (finePair 2 3)
  refine ⟨?_, ?_, mid⟩
  · intro i
    fin_cases i
    · exact (le_max_left _ _).trans coarse
    · exact (le_max_right _ _).trans coarse
  · intro j
    fin_cases j
    · exact (le_max_left _ _).trans first
    · exact (le_max_right _ _).trans first
    · exact (le_max_left _ _).trans second
    · exact (le_max_right _ _).trans second

end

/-- info: 'Navier.Semantics.RadauHistoryContraction.stages_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stages_perturbation

end Navier.Semantics.RadauHistoryContraction
