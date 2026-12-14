import Navier.Semantics.FreeSurfaceHilbertTimeReconstruction
import Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions
import Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction

/-! Exact cell conventions, tested defects and a mismatch invisible to the pivot. -/

namespace Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceHilbertDiscreteHistory
  FreeSurfaceHilbertDiscreteHistoryRegressions FreeSurfaceHilbertTimeReconstruction
open FreeSurfaceHilbertTimeRegularization (timeMeasure pivot formPivot)
open scoped BigOperators ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local notation "axisAffine" =>
  affineState axisInclusion scalarIdentity scalarDissipation scalar_self (scalar_shifted axisInclusion)
local notation "axisRight" =>
  rightForm axisInclusion scalarIdentity scalarDissipation scalar_self (scalar_shifted axisInclusion)
local notation "axisDefect" =>
  defect axisInclusion scalarIdentity scalarDissipation scalar_self (scalar_shifted axisInclusion)

theorem nonsurjective_right_form_and_pivot_defect_are_identically_zero
    (h : {r : ℝ // 0 < r}) (a : ℝ) :
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
    let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => 0
    (∀ t, axisRight steps loads orthogonalInitial a t = 0) ∧
      ∀ t, axisDefect steps loads orthogonalInitial a t = 0 := by
  intro steps loads
  obtain ⟨form, _, jump, _, _⟩ := nonsurjective_first_history_retains_the_mass_increment h
  have right : ∀ t, axisRight steps loads orthogonalInitial a t = 0 := by
    intro t
    change (∑ i : Fin 1, (cell steps a i).indicator
      (fun _ => formState axisInclusion scalarIdentity scalarDissipation scalar_self
        (scalar_shifted axisInclusion) steps loads orthogonalInitial i) t) = 0
    rw [Fin.sum_univ_one, form]
    simp
  refine ⟨right, fun t => ?_⟩
  have kernel : pivot axisInclusion orthogonalInitial = 0 := by
    rw [← pivot_eq_timePivot]
    exact axis_pivot_kills_orthogonal_initial.1
  rw [defect, right, map_zero, sub_zero]
  change pivot axisInclusion (orthogonalInitial + ∑ i : Fin 1, ramp steps a i t •
    increment axisInclusion scalarIdentity scalarDissipation scalar_self
      (scalar_shifted axisInclusion) steps loads orthogonalInitial i) = 0
  rw [Fin.sum_univ_one, jump, map_add, map_smul, map_neg, kernel]
  simp

theorem nonsurjective_mismatch_attains_mesh_third_despite_zero_pivot_defect
    (h : {r : ℝ // 0 < r}) (a : ℝ) :
    let steps : Fin 1 → {r : ℝ // 0 < r} := fun _ => h
    let loads : Fin 1 → StrongDual ℝ ℝ := fun _ => 0
    mesh steps = h.1 ∧
      (∫ t, ‖axisAffine steps loads orthogonalInitial a t -
        axisInclusion (axisRight steps loads orthogonalInitial a t)‖ ^ 2
        ∂timeMeasure a (finish steps a)) = h.1 / 3 ∧
      0 < (∫ t, ‖axisAffine steps loads orthogonalInitial a t -
        axisInclusion (axisRight steps loads orthogonalInitial a t)‖ ^ 2
        ∂timeMeasure a (finish steps a)) ∧
      (∀ t, axisDefect steps loads orthogonalInitial a t = 0) ∧
      (∫ t, ‖axisAffine steps loads orthogonalInitial a t -
        axisInclusion (axisRight steps loads orthogonalInitial a t)‖ ^ 2
        ∂timeMeasure a (finish steps a)) = mesh steps / 3 * ‖orthogonalInitial‖ ^ 2 := by
  intro steps loads
  have size : mesh steps = h.1 := by
    apply le_antisymm
    · unfold mesh
      rw [dif_pos ⟨0, Finset.mem_univ _⟩]
      exact Finset.sup'_le _ _ (fun _ _ => le_rfl)
    · exact step_le_mesh steps 0
  have mismatch : (∫ t, ‖axisAffine steps loads orthogonalInitial a t -
      axisInclusion (axisRight steps loads orthogonalInitial a t)‖ ^ 2
      ∂timeMeasure a (finish steps a)) = h.1 / 3 := by
    rw [mismatch_quadrature, Fin.sum_univ_one,
      (nonsurjective_first_history_retains_the_mass_increment h).2.2.1,
      norm_neg, axis_pivot_kills_orthogonal_initial.2.1]
    dsimp only [steps]
    ring
  refine ⟨size, mismatch, ?_,
    (nonsurjective_right_form_and_pivot_defect_are_identically_zero h a).2, ?_⟩
  · rw [mismatch]
    exact div_pos h.2 (by norm_num)
  · rw [mismatch, size, axis_pivot_kills_orthogonal_initial.2.1, mul_one]

theorem unequal_shared_endpoint_belongs_to_left_step :
    (3 : ℝ) ∈ cell unequalSteps 2 0 ∧ (3 : ℝ) ∉ cell unequalSteps 2 1 ∧
      affineState scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 3 = 1 ∧
      rightForm scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 3 = 1 ∧
      stepLoad unequalSteps oppositeLoads 2 3 = scalarDissipation 1 ∧
      stepDual scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 2 3 = 0 := by
  have zeroStart : cellStart unequalSteps 2 0 = 2 := grid_zero _ _
  have firstEnd : cellEnd unequalSteps 2 0 = 3 := by
    rw [cellEnd_eq, zeroStart]
    norm_num [unequalSteps]
  have secondStart : cellStart unequalSteps 2 1 = 3 := firstEnd
  have member : (3 : ℝ) ∈ cell unequalSteps 2 0 := by
    rw [cell, zeroStart, firstEnd]
    exact ⟨by norm_num, le_rfl⟩
  obtain ⟨firstForm, firstState, _, _⟩ := unequal_two_steps_with_opposite_signed_loads
  refine ⟨member, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cell, secondStart]
    exact fun other => (lt_irrefl (3 : ℝ)) other.1
  · rw [← firstEnd]
    rw [cellEnd, affineState_grid]
    exact firstState
  · rw [rightForm_on_cell _ _ _ _ _ _ _ _ _ 0 member, firstForm]
  · rw [stepLoad_on_cell _ _ _ 0 member]
    rfl
  · rw [stepDual_on_cell _ _ _ _ _ _ _ _ _ 0 member, dualDerivative_balance, firstForm]
    change scalarDissipation 1 - scalarDissipation 1 = 0
    exact sub_self _

theorem unequal_signed_grid_has_exact_weighted_mismatch (a : ℝ) :
    finish unequalSteps a = a + 4 ∧ mesh unequalSteps = 3 ∧
      (∫ t, ‖affineState scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 a t -
        scalarIdentity (rightForm scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 a t)‖ ^ 2
        ∂timeMeasure a (finish unequalSteps a)) = 9 / 4 ∧
      (∫ t, ‖affineState scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 a t -
        scalarIdentity (rightForm scalarIdentity scalarIdentity scalarDissipation scalar_self
          (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 a t)‖ ^ 2
        ∂timeMeasure a (finish unequalSteps a)) ≤ mesh unequalSteps / 3 * 3 := by
  obtain ⟨firstForm, firstState, secondForm, _⟩ := unequal_two_steps_with_opposite_signed_loads
  have firstJump : increment scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 0 = 0 := by
    rw [increment, firstForm]
    norm_num [state, scalarIdentity]
  have secondJump : increment scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 1 = -3 / 2 := by
    have previous : state scalarIdentity scalarIdentity scalarDissipation scalar_self
        (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 (1 : Fin 2) (by omega) = 1 := firstState
    rw [increment, secondForm, previous]
    norm_num [scalarIdentity]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change a + (∑ i : Fin 2, (unequalSteps i).1) = a + 4
    rw [Fin.sum_univ_two]
    change a + ((1 : ℝ) + 3) = a + 4
    norm_num
  · apply le_antisymm
    · unfold mesh
      rw [dif_pos ⟨0, Finset.mem_univ _⟩]
      apply Finset.sup'_le
      intro i _
      fin_cases i <;> norm_num [unequalSteps]
    · exact step_le_mesh unequalSteps 1
  · rw [mismatch_quadrature, Fin.sum_univ_two, firstJump, secondJump]
    norm_num [unequalSteps]
  · have estimate := mismatch_bound scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unequalSteps oppositeLoads 1 a
    have loads := unequal_signed_energy_and_half_load_budget.2.2.2.1
    simpa only [loads, show ‖(1 : ℝ)‖ ^ 2 + 4 / 2 = 3 by norm_num] using estimate

theorem noncontractive_initial_pivot_defect_requires_factor_two :
    let I := doubleInclusion
    let h := unequalSteps
    let f := oppositeLoads
    ‖defect I scalarIdentity scalarDissipation scalar_self (scalar_shifted I) h f 1 0 0‖ = 2 ∧
      ‖affineState I scalarIdentity scalarDissipation scalar_self (scalar_shifted I) h f 1 0 0 -
        I (rightForm I scalarIdentity scalarDissipation scalar_self (scalar_shifted I) h f 1 0 0)‖ = 1 ∧
      ‖I‖ = 2 := by
  intro I h f
  have outside : (0 : ℝ) ∉ Ioc 0 (finish h 0) := fun member => (lt_irrefl (0 : ℝ)) member.1
  have right := (steps_outside I scalarIdentity scalarDissipation scalar_self
    (scalar_shifted I) h f 1 0 outside).1
  have affine := affineState_before I scalarIdentity scalarDissipation scalar_self
    (scalar_shifted I) h f 1 0 (t := 0) le_rfl
  have pivotTwo : pivot I (1 : ℝ) = scalarDissipation 2 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [FreeSurfaceHilbertTimeRegularization.pivot_apply]
    change inner ℝ (1 : ℝ) (2 * v) = inner ℝ (2 : ℝ) v
    simp only [Real.inner_apply]
    ring
  refine ⟨?_, ?_, doubleInclusion_norm⟩
  · rw [defect, affine, right, map_zero, sub_zero, pivotTwo, scalar_dual_norm]
    norm_num
  · rw [affine, right, map_zero, sub_zero]
    norm_num

section EmptyGrid

variable {W X V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem empty_grid_retains_only_arbitrary_initial (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
    (h : Fin 0 → {r : ℝ // 0 < r}) (f : Fin 0 → StrongDual ℝ V) (initial : X) (a : ℝ) :
    finish h a = a ∧ mesh h = 0 ∧
      (∀ t, affineState I P A self shifted h f initial a t = initial ∧
        rightForm I P A self shifted h f initial a t = 0 ∧ stepLoad h f a t = 0 ∧
        stepDual I P A self shifted h f initial a t = 0) ∧
      (∫ t, ‖affineState I P A self shifted h f initial a t -
        I (rightForm I P A self shifted h f initial a t)‖ ^ 2 ∂timeMeasure a (finish h a)) = 0 := by
  have endpoint : finish h a = a := by simp [finish, grid, elapsed]
  refine ⟨endpoint, by simp [mesh], ?_, ?_⟩
  · intro t
    have outside : t ∉ Ioc a (finish h a) := by rw [endpoint, Ioc_self]; exact notMem_empty t
    exact ⟨by simp [affineState], steps_outside I P A self shifted h f initial a outside⟩
  · rw [mismatch_quadrature]
    simp

end EmptyGrid

section PrimaryContact

variable (p : FreeSurfaceHilbert.Point)

local notation "prI" => (FreeSurfaceStateSpace.stateInclusion p)
local notation "prP" => (FreeSurfaceStateSpace.formVelocity p)
local notation "prA" => (FreeSurfaceStateSpace.coupledForm p)
local notation "prSelf" => (FreeSurfaceStateSpace.coupledForm_self p)
local notation "prShifted" => (FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted p)

theorem primary_reconstruction_preserves_the_actual_five_functions {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p))
    (initial : FreeSurfaceStateSpace.X p) (a : ℝ) :
    affineState prI prP prA prSelf prShifted h f initial a =
        FreeSurfaceEvolutionTimeReconstruction.affineState p h f initial a ∧
      rightForm prI prP prA prSelf prShifted h f initial a =
        FreeSurfaceEvolutionTimeReconstruction.rightForm p h f initial a ∧
      stepLoad h f a = FreeSurfaceEvolutionTimeReconstruction.stepLoad p h f a ∧
      stepDual prI prP prA prSelf prShifted h f initial a =
        FreeSurfaceEvolutionTimeReconstruction.stepDual p h f initial a ∧
      defect prI prP prA prSelf prShifted h f initial a =
        FreeSurfaceEvolutionTimeReconstruction.defect p h f initial a := by
  have affine : affineState prI prP prA prSelf prShifted h f initial a =
      FreeSurfaceEvolutionTimeReconstruction.affineState p h f initial a := by
    funext t
    change initial + ∑ i, ramp h a i t • increment prI prP prA prSelf prShifted h f initial i =
      initial + ∑ i, FreeSurfaceEvolutionTimeReconstruction.ramp h a i t •
        FreeSurfaceEvolutionDiscreteHistory.increment p h f initial i
    apply congrArg (fun x => initial + x)
    apply Finset.sum_congr rfl
    intro i _
    rw [(primary_history_form_and_increment_transport p h f initial i).2]
    rfl
  have right : rightForm prI prP prA prSelf prShifted h f initial a =
      FreeSurfaceEvolutionTimeReconstruction.rightForm p h f initial a := by
    funext t
    change (∑ i, (cell h a i).indicator (fun _ => formState prI prP prA prSelf prShifted h f initial i) t) =
      ∑ i, (FreeSurfaceEvolutionTimeReconstruction.cell h a i).indicator
        (fun _ => FreeSurfaceEvolutionDiscreteHistory.formState p h f initial i) t
    apply Finset.sum_congr rfl
    intro i _
    rw [(primary_history_form_and_increment_transport p h f initial i).1]
    rfl
  have dual : stepDual prI prP prA prSelf prShifted h f initial a =
      FreeSurfaceEvolutionTimeReconstruction.stepDual p h f initial a := by
    funext t
    change (∑ i, (cell h a i).indicator
      (fun _ => dualDerivative prI prP prA prSelf prShifted h f initial i) t) =
      ∑ i, (FreeSurfaceEvolutionTimeReconstruction.cell h a i).indicator
        (fun _ => FreeSurfaceEvolutionDiscreteHistory.dualDerivative p h f initial i) t
    apply Finset.sum_congr rfl
    intro i _
    rw [primary_history_dual_transport]
    rfl
  refine ⟨affine, right, rfl, dual, ?_⟩
  funext t
  rw [defect, FreeSurfaceEvolutionTimeReconstruction.defect, affine, right,
    FreeSurfaceHilbertTimeRegularizationRegressions.primary_pivot_specialization,
    FreeSurfaceHilbertTimeRegularizationRegressions.primary_formPivot_specialization]

theorem primary_boundary_formula_is_the_generic_formula {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p))
    (initial : FreeSurfaceStateSpace.X p) (a : ℝ) (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • FreeSurfaceTimeRegularization.formPivot p
        (FreeSurfaceEvolutionTimeReconstruction.rightForm p h f initial a t)
      ∂timeMeasure a (FreeSurfaceEvolutionTimeReconstruction.finish h a)) +
      (∫ t, θ t • FreeSurfaceEvolutionTimeReconstruction.stepDual p h f initial a t
        ∂timeMeasure a (FreeSurfaceEvolutionTimeReconstruction.finish h a)) =
      θ (FreeSurfaceEvolutionTimeReconstruction.finish h a) •
          FreeSurfaceStateSpace.pivot p (FreeSurfaceEvolutionDiscreteHistory.state p h f initial n le_rfl) -
        θ a • FreeSurfaceStateSpace.pivot p initial -
        (∫ t, deriv θ t • FreeSurfaceEvolutionTimeReconstruction.defect p h f initial a t
          ∂timeMeasure a (FreeSurfaceEvolutionTimeReconstruction.finish h a)) := by
  have identity := boundary_formula prI prP prA prSelf prShifted h f initial a θ smooth
  obtain ⟨_, right, _, dual, mismatch⟩ := primary_reconstruction_preserves_the_actual_five_functions p h f initial a
  rw [right, dual, mismatch, primary_history_state_transport,
    FreeSurfaceHilbertTimeRegularizationRegressions.primary_pivot_specialization,
    FreeSurfaceHilbertTimeRegularizationRegressions.primary_formPivot_specialization] at identity
  exact identity

theorem primary_exact_mismatch_is_the_generic_quadrature {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p))
    (initial : FreeSurfaceStateSpace.X p) (a : ℝ) :
    (∫ t, ‖FreeSurfaceEvolutionTimeReconstruction.affineState p h f initial a t -
      prI (FreeSurfaceEvolutionTimeReconstruction.rightForm p h f initial a t)‖ ^ 2
      ∂timeMeasure a (FreeSurfaceEvolutionTimeReconstruction.finish h a)) =
      (1 / 3 : ℝ) * ∑ i, (h i).1 * ‖FreeSurfaceEvolutionDiscreteHistory.increment p h f initial i‖ ^ 2 := by
  have identity := mismatch_quadrature prI prP prA prSelf prShifted h f initial a
  obtain ⟨affine, right, _, _, _⟩ := primary_reconstruction_preserves_the_actual_five_functions p h f initial a
  have jumps : ∀ i, increment prI prP prA prSelf prShifted h f initial i =
      FreeSurfaceEvolutionDiscreteHistory.increment p h f initial i :=
    fun i => (primary_history_form_and_increment_transport p h f initial i).2
  have endpoint : finish h a = FreeSurfaceEvolutionTimeReconstruction.finish h a := rfl
  simpa only [affine, right, jumps, endpoint] using identity

theorem primary_pivot_defect_retains_the_contractive_specialization {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (FreeSurfaceHilbert.V p))
    (initial : FreeSurfaceStateSpace.X p) (a t : ℝ) :
    ‖FreeSurfaceEvolutionTimeReconstruction.defect p h f initial a t‖ ≤
      ‖FreeSurfaceEvolutionTimeReconstruction.affineState p h f initial a t -
        prI (FreeSurfaceEvolutionTimeReconstruction.rightForm p h f initial a t)‖ := by
  have estimate := defect_norm_le prI prP prA prSelf prShifted h f initial a t
  obtain ⟨affine, right, _, _, mismatch⟩ := primary_reconstruction_preserves_the_actual_five_functions p h f initial a
  rw [affine, right, mismatch] at estimate
  have contractive : ‖prI‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa only [one_mul] using FreeSurfaceStateSpace.stateInclusion_norm p w
  exact estimate.trans (mul_le_of_le_one_left (norm_nonneg _) contractive)

end PrimaryContact

def unitStep : Fin 1 → {r : ℝ // 0 < r} := fun _ => ⟨1, by norm_num⟩

def zeroScalarLoads : Fin 1 → StrongDual ℝ ℝ := fun _ => 0

local notation "testAffine" =>
  affineState scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
local notation "testRight" =>
  rightForm scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
local notation "testDual" =>
  stepDual scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
local notation "testDefect" =>
  defect scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)

theorem one_cell_zero_load_halves_actual_state :
    formState scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
        unitStep zeroScalarLoads 1 0 = 1 / 2 ∧
      state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
        unitStep zeroScalarLoads 1 1 (by omega) = 1 / 2 ∧
      increment scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
        unitStep zeroScalarLoads 1 0 = -1 / 2 := by
  have form : formState scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unitStep zeroScalarLoads 1 0 = 1 / 2 := by
    change FreeSurfaceImplicitHilbertStep.resolvent scalarIdentity scalarIdentity scalarDissipation
      scalar_self (scalar_shifted scalarIdentity) 1 (by norm_num) 1 0 = 1 / 2
    rw [show (0 : StrongDual ℝ ℝ) = scalarDissipation 0 from (map_zero _).symm,
      scalar_resolvent_formula]
    norm_num
  refine ⟨form, ?_, ?_⟩
  · change scalarIdentity (formState scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unitStep zeroScalarLoads 1 0) = 1 / 2
    rw [form]
    rfl
  · rw [increment, form]
    norm_num [state, scalarIdentity]

private theorem unit_start : cellStart unitStep 1 0 = 1 := grid_zero _ _

private theorem unit_end : cellEnd unitStep 1 0 = 2 := by
  rw [cellEnd_eq, unit_start]
  norm_num [unitStep]

private theorem unit_finish : finish unitStep 1 = 2 := unit_end

private theorem scalar_pivot (x : ℝ) : pivot scalarIdentity x = scalarDissipation x := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem tested_defect_on_open_cell {t : ℝ} (member : t ∈ Ioo (1 : ℝ) 2) :
    testDefect unitStep zeroScalarLoads 1 1 t = scalarDissipation (1 - t / 2) := by
  have closed : t ∈ Icc (cellStart unitStep 1 0) (cellEnd unitStep 1 0) := by
    rw [unit_start, unit_end]
    exact ⟨member.1.le, member.2.le⟩
  have stepped : t ∈ cell unitStep 1 0 := by
    rw [cell, unit_start, unit_end]
    exact ⟨member.1, member.2.le⟩
  obtain ⟨form, _, jump⟩ := one_cell_zero_load_halves_actual_state
  rw [defect, affineState_on_cell _ _ _ _ _ _ _ _ _ 0 closed,
    rightForm_on_cell _ _ _ _ _ _ _ _ _ 0 stepped, form, jump, unit_start]
  apply ContinuousLinearMap.ext
  intro v
  change inner ℝ ((1 : ℝ) + ((t - 1) / 1) * (-1 / 2)) v - inner ℝ (1 / 2) v =
    inner ℝ (1 - t / 2) v
  simp only [Real.inner_apply]
  ring

private theorem unit_linear_integral : (∫ t in (1 : ℝ)..2, (1 : ℝ) - t / 2) = 1 / 4 := by
  have constant : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 2 :=
    continuous_const.intervalIntegrable 1 2
  have linear : IntervalIntegrable (fun t : ℝ => t / 2) volume 1 2 :=
    (continuous_id.div_const 2).intervalIntegrable 1 2
  rw [intervalIntegral.integral_sub constant linear, intervalIntegral.integral_const,
    intervalIntegral.integral_div, integral_id]
  norm_num

theorem positive_tested_defect_has_negative_boundary_sign_and_two_unequal_anchors :
    finish unitStep 1 = 2 ∧
      (finish unitStep 1 + 1) • pivot scalarIdentity
        (state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
          unitStep zeroScalarLoads 1 1 (by omega)) = scalarDissipation (3 / 2) ∧
      ((1 : ℝ) + 1) • pivot scalarIdentity 1 = scalarDissipation 2 ∧
      scalarDissipation (3 / 2) ≠ 0 ∧ scalarDissipation 2 ≠ 0 ∧
      scalarDissipation (3 / 2) ≠ scalarDissipation 2 ∧
      (∫ t, testDefect unitStep zeroScalarLoads 1 1 t ∂timeMeasure 1 (finish unitStep 1)) =
        scalarDissipation (1 / 4) ∧
      0 < (∫ t, (testDefect unitStep zeroScalarLoads 1 1 t) 1
        ∂timeMeasure 1 (finish unitStep 1)) ∧
      (∫ t, formPivot scalarIdentity (testRight unitStep zeroScalarLoads 1 1 t)
        ∂timeMeasure 1 (finish unitStep 1)) +
        (∫ t, (t + 1) • testDual unitStep zeroScalarLoads 1 1 t ∂timeMeasure 1 (finish unitStep 1)) =
          scalarDissipation (-3 / 4) := by
  have integral : (∫ t, testDefect unitStep zeroScalarLoads 1 1 t ∂timeMeasure 1 (finish unitStep 1)) =
      scalarDissipation (1 / 4) := by
    rw [unit_finish, timeMeasure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)
      (fun _ member => tested_defect_on_open_cell member)]
    have integrable : IntervalIntegrable (fun t : ℝ => (1 : ℝ) - t / 2) volume 1 2 :=
      (continuous_const.sub (continuous_id.div_const 2)).intervalIntegrable 1 2
    rw [scalarDissipation.intervalIntegral_comp_comm integrable, unit_linear_integral]
  have terminal : (finish unitStep 1 + 1) • pivot scalarIdentity
      (state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
        unitStep zeroScalarLoads 1 1 (by omega)) = scalarDissipation (3 / 2) := by
    rw [unit_finish, one_cell_zero_load_halves_actual_state.2.1, scalar_pivot, ← map_smul]
    norm_num
  have initial : ((1 : ℝ) + 1) • pivot scalarIdentity 1 = scalarDissipation 2 := by
    rw [scalar_pivot, ← map_smul]
    norm_num
  have terminalNonzero : scalarDissipation (3 / 2) ≠ 0 := by
    intro zero
    have norm := scalar_dual_norm (3 / 2)
    rw [zero, norm_zero] at norm
    norm_num at norm
  have initialNonzero : scalarDissipation 2 ≠ 0 := by
    intro zero
    have norm := scalar_dual_norm 2
    rw [zero, norm_zero] at norm
    norm_num at norm
  have distinct : scalarDissipation (3 / 2) ≠ scalarDissipation 2 := by
    intro same
    have tested := congrArg (fun ell : StrongDual ℝ ℝ => ell 1) same
    change inner ℝ (3 / 2 : ℝ) 1 = inner ℝ (2 : ℝ) 1 at tested
    norm_num [Real.inner_apply] at tested
  refine ⟨unit_finish, terminal, initial, terminalNonzero, initialNonzero, distinct, integral, ?_, ?_⟩
  · rw [unit_finish, timeMeasure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)
      (fun t member => congrArg (fun ell : StrongDual ℝ ℝ => ell 1) (tested_defect_on_open_cell member))]
    change 0 < ∫ t in (1 : ℝ)..2, inner ℝ (1 - t / 2) 1
    simp only [Real.inner_apply, mul_one]
    rw [unit_linear_integral]
    norm_num
  · have identity := boundary_formula scalarIdentity scalarIdentity scalarDissipation scalar_self
      (scalar_shifted scalarIdentity) unitStep zeroScalarLoads 1 1
      (fun t => t + 1) (contDiff_id.add contDiff_const)
    have derivative : deriv (fun t : ℝ => t + 1) = fun _ => 1 := by
      funext t
      exact ((hasDerivAt_id t).add_const (1 : ℝ)).deriv
    simp only [derivative, one_smul] at identity
    rw [terminal, initial, integral, ← map_sub, ← map_sub] at identity
    rw [show (3 / 2 : ℝ) - 2 - 1 / 4 = -3 / 4 by norm_num] at identity
    exact identity

section PublicValueGuards

variable {W X V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (I : W →L[ℝ] X) (P : W →L[ℝ] V) (A : W →L[ℝ] StrongDual ℝ W)
  (self : ∀ w, A w w = ‖P w‖ ^ 2) (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2)
  {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ V) (initial : X)

example (a : ℝ) (m : ℕ) (bound : m ≤ n) : grid h a m bound = a + elapsed h m bound := rfl

example (a : ℝ) : finish h a = grid h a n le_rfl := rfl

example (a : ℝ) (i : Fin n) : cellStart h a i = grid h a i i.isLt.le := rfl

example (a : ℝ) (i : Fin n) :
    cellEnd h a i = grid h a (i + 1) (Nat.succ_le_of_lt i.isLt) := rfl

example (a : ℝ) (i : Fin n) : cell h a i = Ioc (cellStart h a i) (cellEnd h a i) := rfl

example (a t : ℝ) (i : Fin n) :
    ramp h a i t = min 1 (max 0 ((t - cellStart h a i) / (h i).1)) := rfl

example (a t : ℝ) : affineState I P A self shifted h f initial a t = initial +
    ∑ i, ramp h a i t • increment I P A self shifted h f initial i := rfl

example (a t : ℝ) : rightForm I P A self shifted h f initial a t =
    ∑ i, (cell h a i).indicator (fun _ => formState I P A self shifted h f initial i) t := rfl

example (a t : ℝ) : stepLoad h f a t = ∑ i, (cell h a i).indicator (fun _ => f i) t := rfl

example (a t : ℝ) : stepDual I P A self shifted h f initial a t =
    ∑ i, (cell h a i).indicator (fun _ => dualDerivative I P A self shifted h f initial i) t := rfl

example (a t : ℝ) : defect I P A self shifted h f initial a t =
    pivot I (affineState I P A self shifted h f initial a t) -
      formPivot I (rightForm I P A self shifted h f initial a t) := rfl

example : mesh h = if inhabited : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' inhabited (fun i => (h i).1) else 0 := rfl

example (i : Fin 1) : unitStep i = ⟨1, by norm_num⟩ := rfl

example (i : Fin 1) : zeroScalarLoads i = 0 := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions

noncomputable section
section PublicStatementGuards

open Navier.Semantics Set MeasureTheory
open FreeSurfaceCellCertificate FreeSurfaceHilbertDiscreteHistory FreeSurfaceHilbertDiscreteHistoryRegressions
open FreeSurfaceHilbertTimeReconstruction FreeSurfaceHilbertTimeReconstructionRegressions
open FreeSurfaceHilbertTimeRegularization (timeMeasure pivot formPivot)
open scoped BigOperators ENNReal

universe u_1 u_2 u_3

example :
    {_n : Nat} →
      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
        Real → (_k : Nat) → LE.le.{0} _k _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid

example :
    {_n : Nat} → (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) → Real → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish

example :
    {_n : Nat} → (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) → Real → Fin _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart

example :
    {_n : Nat} → (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) → Real → Fin _n → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd

example :
    {_n : Nat} →
      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) → Real → Fin _n → Set.{0} Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real),
      Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a (OfNat.ofNat.{0} (nat_lit 0)) (Nat.zero_le _n))
        _a :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_zero

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real) (_k : Nat)
      (_bound : LE.le.{0} (HAdd.hAdd.{0, 0, 0} _k (OfNat.ofNat.{0} (nat_lit 1))) _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a
          (HAdd.hAdd.{0, 0, 0} _k (OfNat.ofNat.{0} (nat_lit 1))) _bound)
        (HAdd.hAdd.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a _k (Nat.le_of_succ_le _bound))
          (Subtype.val.{1} (_h ⟨_k, Nat.lt_of_succ_le _bound⟩))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_succ

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real) (_k _l : Nat)
      (_hk : LE.le.{0} _k _n) (_hl : LE.le.{0} _l _n),
      LE.le.{0} _k _l →
        LE.le.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a _k _hk)
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a _l _hl) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_mono

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real) (_k _l : Nat)
      (_hk : LE.le.{0} _k _n) (_hl : LE.le.{0} _l _n),
      LT.lt.{0} _k _l →
        LT.lt.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a _k _hk)
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a _l _hl) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_strict

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real)
      (_i : Fin _n),
      Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i)
        (HAdd.hAdd.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i)
          (Subtype.val.{1} (_h _i))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd_eq

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real)
      (_i : Fin _n),
      LT.lt.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i)
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_positive

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real)
      {_i _j : Fin _n},
      LT.lt.{0} _i _j →
        LE.le.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i)
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _j) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_order

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real)
      (_i : Fin _n),
      HasSubset.Subset.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell _h _a _i)
        (Set.Ioc.{0} _a (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_subset

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real)
      {_i _j : Fin _n},
      Ne.{1} _i _j →
        Disjoint.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell _h _a _i)
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell _h _a _j) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cells_disjoint

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real),
      LE.le.{0} _a (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.start_le_finish

example :
    {_n : Nat} →
      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) → Real → Fin _n → Real → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real)
      (_i : Fin _n), Continuous.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp _h _a _i) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_continuous

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real) (_i : Fin _n)
      {_t : Real},
      LE.le.{0} _t (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i) →
        Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp _h _a _i _t) (OfNat.ofNat.{0} (nat_lit 0)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_before

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real) (_i : Fin _n)
      {_t : Real},
      LE.le.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i) _t →
        Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp _h _a _i _t) (OfNat.ofNat.{0} (nat_lit 1)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_after

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real) (_i : Fin _n)
      {_t : Real},
      Membership.mem.{0, 0}
          (Set.Icc.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i)
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i))
          _t →
        Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp _h _a _i _t)
          (HDiv.hDiv.{0, 0, 0}
            (HSub.hSub.{0, 0, 0} _t (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i))
            (Subtype.val.{1} (_h _i))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_on_cell

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → Real → Real → _X :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → Real → Real → _W :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm

example :
    {_V : Type u_3} →
      [_inst : NormedAddCommGroup.{u_3} _V] →
        [_inst_1 : InnerProductSpace.{0, u_3} Real _V] →
          {_n : Nat} →
            (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
              (Fin _n → StrongDual.{0, u_3} Real _V) → Real → Real → StrongDual.{0, u_3} Real _V :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → Real → Real → StrongDual.{0, u_1} Real _W :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        {_V : Type u_3} →
          [_inst : NormedAddCommGroup.{u_1} _W] →
            [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
              [CompleteSpace.{u_1} _W] →
                [_inst_3 : NormedAddCommGroup.{u_2} _X] →
                  [_inst_4 : InnerProductSpace.{0, u_2} Real _X] →
                    [CompleteSpace.{u_2} _X] →
                      [_inst_6 : NormedAddCommGroup.{u_3} _V] →
                        [_inst_7 : InnerProductSpace.{0, u_3} Real _V] →
                          (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) →
                            (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V) →
                              (_A :
                                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W
                                    (StrongDual.{0, u_1} Real _W)) →
                                (∀ (_w : _W),
                                    Eq.{1}
                                      (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
                                      (HPow.hPow.{0, 0, 0}
                                        (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                        (OfNat.ofNat.{0} (nat_lit 2)))) →
                                  (∀ (_w : _W),
                                      LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                                            (OfNat.ofNat.{0} (nat_lit 2)))
                                          (HPow.hPow.{0, 0, 0}
                                            (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                                            (OfNat.ofNat.{0} (nat_lit 2))))) →
                                    {_n : Nat} →
                                      (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) →
                                        (Fin _n → StrongDual.{0, u_3} Real _V) → _X → Real → Real → StrongDual.{0, u_1} Real _W :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      Continuous.{0, u_2}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_continuous

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real) (_i : Fin _n)
      (_k : Nat) (_bound : LE.le.{0} _k _n),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp _h _a _i
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a _k _bound))
        (ite.{1} (LT.lt.{0} _i.val _k) (OfNat.ofNat.{0} (nat_lit 1)) (OfNat.ofNat.{0} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_grid

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_k : Nat) (_bound : LE.le.{0} _k _n),
      Eq.{u_2 + 1}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid _h _a _k _bound))
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _k _bound) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_grid

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) {_t : Real},
      LE.le.{0} _t _a →
        Eq.{u_2 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
            _a _t)
          _initial :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_before

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) {_t : Real},
      LE.le.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a) _t →
        Eq.{u_2 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
            _a _t)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _n
            le_rfl.{0}) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_after

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_i : Fin _n) {_t : Real},
      Membership.mem.{0, 0}
          (Set.Icc.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i)
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i))
          _t →
        Eq.{u_2 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
            _a _t)
          (HAdd.hAdd.{u_2, u_2, u_2}
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i.val
              (LT.lt.le.{0} _i.isLt))
            (HSMul.hSMul.{0, u_2, u_2}
              (HDiv.hDiv.{0, 0, 0}
                (HSub.hSub.{0, 0, 0} _t (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i))
                (Subtype.val.{1} (_h _i)))
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                _i))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_on_cell

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_i : Fin _n) {_t : Real},
      Membership.mem.{0, 0}
          (Set.Ioo.{0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart _h _a _i)
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i))
          _t →
        HasDerivAt.{0, u_2}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
            _a)
          (HSMul.hSMul.{0, u_2, u_2} (Inv.inv.{0} (Subtype.val.{1} (_h _i)))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i))
          _t :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_hasDerivAt

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_i : Fin _n) {_t : Real},
      Membership.mem.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell _h _a _i) _t →
        Eq.{u_1 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a
            _t)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_on_cell

example :
    ∀ {_V : Type u_3} [_inst : NormedAddCommGroup.{u_3} _V] [_inst_1 : InnerProductSpace.{0, u_3} Real _V] {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_a : Real) (_i : Fin _n) {_t : Real},
      Membership.mem.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell _h _a _i) _t →
        Eq.{u_3 + 1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{u_3} _h _f _a _t) (_f _i) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_on_cell

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_i : Fin _n) {_t : Real},
      Membership.mem.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell _h _a _i) _t →
        Eq.{u_1 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a
            _t)
          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualDerivative.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
            _i) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_on_cell

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) {_t : Real},
      Not (Membership.mem.{0, 0} (Set.Ioc.{0} _a (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) _t) →
        And
          (Eq.{u_1 + 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
              _a _t)
            (OfNat.ofNat.{u_1} (nat_lit 0)))
          (And
            (Eq.{u_3 + 1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{u_3} _h _f _a _t)
              (OfNat.ofNat.{u_3} (nat_lit 0)))
            (Eq.{u_1 + 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                _a _t)
              (OfNat.ofNat.{u_1} (nat_lit 0)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.steps_outside

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a _t : Real),
      Eq.{u_1 + 1}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a _t)
        (HSub.hSub.{u_1, u_1, u_1}
          (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_3 + 1, u_1 + 1}
            (Navier.Semantics.FreeSurfaceImplicitHilbertStep.momentum.{u_1, u_3} _P)
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{u_3} _h _f _a _t))
          (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
              _a _t))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.step_balance

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      MeasureTheory.MemLp.{0, u_2}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a)
        (OfNat.ofNat.{0} (nat_lit 2))
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_memL2

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      MeasureTheory.MemLp.{0, u_1}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a)
        (OfNat.ofNat.{0} (nat_lit 2))
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_memL2

example :
    ∀ {_V : Type u_3} [_inst : NormedAddCommGroup.{u_3} _V] [_inst_1 : InnerProductSpace.{0, u_3} Real _V] {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_a : Real),
      MeasureTheory.MemLp.{0, u_3} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{u_3} _h _f _a)
        (OfNat.ofNat.{0} (nat_lit 2))
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_memL2

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      MeasureTheory.MemLp.{0, u_1}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a)
        (OfNat.ofNat.{0} (nat_lit 2))
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_memL2

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      MeasureTheory.MemLp.{0, u_2}
        (fun (_t : Real) =>
          HSub.hSub.{u_2, u_2, u_2}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
              _initial _a _t)
            (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                _initial _a _t)))
        (OfNat.ofNat.{0} (nat_lit 2))
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_memL2

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      MeasureTheory.MemLp.{0, u_1}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a)
        (OfNat.ofNat.{0} (nat_lit 2))
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_memL2

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      Eq.{1}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                _initial _a _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.formEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _n
          le_rfl.{0}) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_quadrature

example :
    ∀ {_V : Type u_3} [_inst : NormedAddCommGroup.{u_3} _V] [_inst_1 : InnerProductSpace.{0, u_3} Real _V] {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_a : Real),
      Eq.{1}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_3} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{u_3} _h _f _a _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0}) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_quadrature

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      Eq.{1}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                _a _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.dualEnergy.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _n
          le_rfl.{0}) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_quadrature

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_i : Fin _n) {_t : Real},
      Membership.mem.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell _h _a _i) _t →
        Eq.{u_2 + 1}
          (HSub.hSub.{u_2, u_2, u_2}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
              _initial _a _t)
            (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                _initial _a _t)))
          (HSMul.hSMul.{0, u_2, u_2}
            (HDiv.hDiv.{0, 0, 0}
              (HSub.hSub.{0, 0, 0} _t (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd _h _a _i))
              (Subtype.val.{1} (_h _i)))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _i)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_on_cell

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      Eq.{1}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_2}
              (HSub.hSub.{u_2, u_2, u_2}
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                  _initial _a _t)
                (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial _a _t))))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 1)) : Real) (OfNat.ofNat.{0} (nat_lit 3)))
          (Finset.sum.{0, 0} Finset.univ.{0} fun (_i : Fin _n) =>
            HMul.hMul.{0, 0, 0} (Subtype.val.{1} (_h _i))
              (HPow.hPow.{0, 0, 0}
                (Norm.norm.{u_2}
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.increment.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial _i))
                (OfNat.ofNat.{0} (nat_lit 2))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_quadrature

example :
    {_n : Nat} → (Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_i : Fin _n),
      LE.le.{0} (Subtype.val.{1} (_h _i)) (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.step_le_mesh

example :
    ∀ {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r),
      LE.le.{0} (OfNat.ofNat.{0} (nat_lit 0)) (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh_nonneg

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      LE.le.{0}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_2}
              (HSub.hSub.{u_2, u_2, u_2}
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                  _initial _a _t)
                (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial _a _t))))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HMul.hMul.{0, 0, 0}
          (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h) (OfNat.ofNat.{0} (nat_lit 3)))
          (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
            (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0})
              (OfNat.ofNat.{0} (nat_lit 2))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      LE.le.{0}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                _initial _a _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0}))
          (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _n le_rfl.{0})
            (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
              (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0})
                (OfNat.ofNat.{0} (nat_lit 2)))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_integral_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      LE.le.{0}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                _a _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HAdd.hAdd.{0, 0, 0}
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{max u_1 u_3} _P) (OfNat.ofNat.{0} (nat_lit 2))))
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0}))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 2)) : Real)
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _A) (OfNat.ofNat.{0} (nat_lit 2))))
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0}))
              (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.elapsed _h _n le_rfl.{0})
                (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                  (HDiv.hDiv.{0, 0, 0}
                    (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0})
                    (OfNat.ofNat.{0} (nat_lit 2)))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_integral_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_θ : Real → Real),
      ContDiff.{0, 0, 0} Real (OfNat.ofNat.{0} (nat_lit 1)) _θ →
        Eq.{u_1 + 1}
          (HAdd.hAdd.{u_1, u_1, u_1}
            (MeasureTheory.integral.{0, u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, u_1, u_1} (deriv.{0, 0} _θ _t)
                (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I)
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial _a _t)))
            (MeasureTheory.integral.{0, u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, u_1, u_1} (_θ _t)
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                  _initial _a _t)))
          (HSub.hSub.{u_1, u_1, u_1}
            (HSMul.hSMul.{0, u_1, u_1} (_θ (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I)
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _n
                  le_rfl.{0})))
            (HSMul.hSMul.{0, u_1, u_1} (_θ _a)
              (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I) _initial))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affine_boundary_formula

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_θ : Real → Real),
      ContDiff.{0, 0, 0} Real (OfNat.ofNat.{0} (nat_lit 1)) _θ →
        Eq.{u_1 + 1}
          (HAdd.hAdd.{u_1, u_1, u_1}
            (MeasureTheory.integral.{0, u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, u_1, u_1} (deriv.{0, 0} _θ _t)
                (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I)
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial _a _t)))
            (MeasureTheory.integral.{0, u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, u_1, u_1} (_θ _t)
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                  _initial _a _t)))
          (HSub.hSub.{u_1, u_1, u_1}
            (HSub.hSub.{u_1, u_1, u_1}
              (HSMul.hSMul.{0, u_1, u_1} (_θ (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
                (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I)
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.state.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _n
                    le_rfl.{0})))
              (HSMul.hSMul.{0, u_1, u_1} (_θ _a)
                (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I) _initial)))
            (MeasureTheory.integral.{0, u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, u_1, u_1} (deriv.{0, 0} _θ _t)
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                  _a _t))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.boundary_formula

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a _t : Real),
      LE.le.{0}
        (Norm.norm.{u_1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a _t))
        (HMul.hMul.{0, 0, 0} (Norm.norm.{max u_1 u_2} _I)
          (Norm.norm.{u_2}
            (HSub.hSub.{u_2, u_2, u_2}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                _initial _a _t)
              (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                  _initial _a _t))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_norm_le

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      LE.le.{0}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial _a
                _t))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{max u_1 u_2} _I) (OfNat.ofNat.{0} (nat_lit 2)))
          (HMul.hMul.{0, 0, 0}
            (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h)
              (OfNat.ofNat.{0} (nat_lit 3)))
            (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
              (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0})
                (OfNat.ofNat.{0} (nat_lit 2)))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_integral_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      {_n : Nat} (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real) (_θ : Real → Real),
      ContDiff.{0, 0, 0} Real (OfNat.ofNat.{0} (nat_lit 1)) _θ →
        LE.le.{0}
          (Norm.norm.{u_1}
            (MeasureTheory.integral.{0, u_1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, u_1, u_1} (deriv.{0, 0} _θ _t)
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f _initial
                  _a _t)))
          (HMul.hMul.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} (Norm.norm.{max u_1 u_2} _I)
              (MeasureTheory.integral.{0, 0}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                    (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
                  fun (_t : Real) =>
                  HPow.hPow.{0, 0, 0} (Norm.norm.{0} (deriv.{0, 0} _θ _t)) (OfNat.ofNat.{0} (nat_lit 2))).sqrt)
            (HMul.hMul.{0, 0, 0}
                (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h)
                  (OfNat.ofNat.{0} (nat_lit 3)))
                (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} _initial) (OfNat.ofNat.{0} (nat_lit 2)))
                  (HDiv.hDiv.{0, 0, 0}
                    (Navier.Semantics.FreeSurfaceHilbertDiscreteHistory.loadEnergy.{u_3} _h _f _n le_rfl.{0})
                    (OfNat.ofNat.{0} (nat_lit 2))))).sqrt) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.test_defect_bound

example :
    ∀ (_h : Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r) (_a : Real),
      have steps := fun (_x : Fin (OfNat.ofNat.{0} (nat_lit 1))) => _h;
      have loads := fun (_x : Fin (OfNat.ofNat.{0} (nat_lit 1))) => OfNat.ofNat.{0} (nat_lit 0);
      And
        (∀ (_t : Real),
          Eq.{1}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
              steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a _t)
            (OfNat.ofNat.{0} (nat_lit 0)))
        (∀ (_t : Real),
          Eq.{1}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{0, 0, 0}
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
              steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a _t)
            (OfNat.ofNat.{0} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.nonsurjective_right_form_and_pivot_defect_are_identically_zero

example :
    ∀ (_h : Subtype.{1} fun (_r : Real) => LT.lt.{0} ((OfNat.ofNat.{0} (nat_lit 0)) : Real) _r) (_a : Real),
      have steps := fun (_x : Fin (OfNat.ofNat.{0} (nat_lit 1))) => _h;
      have loads := fun (_x : Fin (OfNat.ofNat.{0} (nat_lit 1))) => OfNat.ofNat.{0} (nat_lit 0);
      And (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh steps) (Subtype.val.{1} _h))
        (And
          (Eq.{1}
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish steps _a))
              fun (_t : Real) =>
              HPow.hPow.{0, 0, 0}
                (Norm.norm.{0}
                  (HSub.hSub.{0, 0, 0}
                    (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0}
                      Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                      Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                      Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                      Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                      (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
                      steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a _t)
                    (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                      (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
                        steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a _t))))
                (OfNat.ofNat.{0} (nat_lit 2)))
            (HDiv.hDiv.{0, 0, 0} (Subtype.val.{1} _h) (OfNat.ofNat.{0} (nat_lit 3))))
          (And
            (LT.lt.{0} ((OfNat.ofNat.{0} (nat_lit 0)) : Real)
              (MeasureTheory.integral.{0, 0}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish steps _a))
                fun (_t : Real) =>
                HPow.hPow.{0, 0, 0}
                  (Norm.norm.{0}
                    (HSub.hSub.{0, 0, 0}
                      (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0}
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
                        steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a _t)
                      (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
                          steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a
                          _t))))
                  (OfNat.ofNat.{0} (nat_lit 2))))
            (And
              (∀ (_t : Real),
                Eq.{1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{0, 0, 0}
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                    (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                      Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
                    steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a _t)
                  (OfNat.ofNat.{0} (nat_lit 0)))
              (Eq.{1}
                (MeasureTheory.integral.{0, 0}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                    (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish steps _a))
                  fun (_t : Real) =>
                  HPow.hPow.{0, 0, 0}
                    (Norm.norm.{0}
                      (HSub.hSub.{0, 0, 0}
                        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
                          steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a _t)
                        (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.axisInclusion)
                            steps loads Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial _a
                            _t))))
                    (OfNat.ofNat.{0} (nat_lit 2)))
                (HMul.hMul.{0, 0, 0}
                  (HDiv.hDiv.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh steps)
                    (OfNat.ofNat.{0} (nat_lit 3)))
                  (HPow.hPow.{0, 0, 0}
                    (Norm.norm.{0} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.orthogonalInitial)
                    (OfNat.ofNat.{0} (nat_lit 2)))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.nonsurjective_mismatch_attains_mesh_third_despite_zero_pivot_defect

example :
    And
      (Membership.mem.{0, 0}
        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell
          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps (OfNat.ofNat.{0} (nat_lit 2))
          ⟨nat_lit 0, by norm_num⟩)
        (OfNat.ofNat.{0} (nat_lit 3)))
      (And
        (Not
          (Membership.mem.{0, 0}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps (OfNat.ofNat.{0} (nat_lit 2))
              ⟨nat_lit 1, by norm_num⟩)
            (OfNat.ofNat.{0} (nat_lit 3))))
        (And
          (Eq.{1}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0}
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads (OfNat.ofNat.{0} (nat_lit 1))
              (OfNat.ofNat.{0} (nat_lit 2)) (OfNat.ofNat.{0} (nat_lit 3)))
            (OfNat.ofNat.{0} (nat_lit 1)))
          (And
            (Eq.{1}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads (OfNat.ofNat.{0} (nat_lit 1))
                (OfNat.ofNat.{0} (nat_lit 2)) (OfNat.ofNat.{0} (nat_lit 3)))
              (OfNat.ofNat.{0} (nat_lit 1)))
            (And
              (Eq.{1}
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{0}
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads (OfNat.ofNat.{0} (nat_lit 2))
                  (OfNat.ofNat.{0} (nat_lit 3)))
                (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                  (OfNat.ofNat.{0} (nat_lit 1))))
              (Eq.{1}
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{0, 0, 0}
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads (OfNat.ofNat.{0} (nat_lit 1))
                  (OfNat.ofNat.{0} (nat_lit 2)) (OfNat.ofNat.{0} (nat_lit 3)))
                (OfNat.ofNat.{0} (nat_lit 0))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unequal_shared_endpoint_belongs_to_left_step

example :
    ∀ (_a : Real),
      And
        (Eq.{1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps _a)
          (HAdd.hAdd.{0, 0, 0} _a (OfNat.ofNat.{0} (nat_lit 4))))
        (And
          (Eq.{1}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh
              Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps)
            (OfNat.ofNat.{0} (nat_lit 3)))
          (And
            (Eq.{1}
              (MeasureTheory.integral.{0, 0}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps _a))
                fun (_t : Real) =>
                HPow.hPow.{0, 0, 0}
                  (Norm.norm.{0}
                    (HSub.hSub.{0, 0, 0}
                      (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0}
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads
                        (OfNat.ofNat.{0} (nat_lit 1)) _a _t)
                      (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads
                          (OfNat.ofNat.{0} (nat_lit 1)) _a _t))))
                  (OfNat.ofNat.{0} (nat_lit 2)))
              (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 9)) : Real) (OfNat.ofNat.{0} (nat_lit 4))))
            (LE.le.{0}
              (MeasureTheory.integral.{0, 0}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps _a))
                fun (_t : Real) =>
                HPow.hPow.{0, 0, 0}
                  (Norm.norm.{0}
                    (HSub.hSub.{0, 0, 0}
                      (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0}
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                        (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                        Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads
                        (OfNat.ofNat.{0} (nat_lit 1)) _a _t)
                      (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                          (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0}
                            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity)
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps
                          Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads
                          (OfNat.ofNat.{0} (nat_lit 1)) _a _t))))
                  (OfNat.ofNat.{0} (nat_lit 2)))
              (HMul.hMul.{0, 0, 0}
                (HDiv.hDiv.{0, 0, 0}
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh
                    Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps)
                  (OfNat.ofNat.{0} (nat_lit 3)))
                (OfNat.ofNat.{0} (nat_lit 3)))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unequal_signed_grid_has_exact_weighted_mismatch

example :
    let I := Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.doubleInclusion;
    have h := Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.unequalSteps;
    have f := Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.oppositeLoads;
    And
      (Eq.{1}
        (Norm.norm.{0}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{0, 0, 0} I
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
            Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0} I) h f
            (OfNat.ofNat.{0} (nat_lit 1)) (OfNat.ofNat.{0} (nat_lit 0)) (OfNat.ofNat.{0} (nat_lit 0))))
        (OfNat.ofNat.{0} (nat_lit 2)))
      (And
        (Eq.{1}
          (Norm.norm.{0}
            (HSub.hSub.{0, 0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0} I
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0} I) h f
                (OfNat.ofNat.{0} (nat_lit 1)) (OfNat.ofNat.{0} (nat_lit 0)) (OfNat.ofNat.{0} (nat_lit 0)))
              (DFunLike.coe.{1, 1, 1} I
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0} I
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarIdentity
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalarDissipation
                  Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_self
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.scalar_shifted.{0} I) h f
                  (OfNat.ofNat.{0} (nat_lit 1)) (OfNat.ofNat.{0} (nat_lit 0)) (OfNat.ofNat.{0} (nat_lit 0))))))
          (OfNat.ofNat.{0} (nat_lit 1)))
        (Eq.{1} (Norm.norm.{0} I) (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.noncontractive_initial_pivot_defect_requires_factor_two

example :
    ∀ {_W : Type u_1} {_X : Type u_2} {_V : Type u_3} [_inst : NormedAddCommGroup.{u_1} _W]
      [_inst_1 : InnerProductSpace.{0, u_1} Real _W] [_inst_2 : CompleteSpace.{u_1} _W] [_inst_3 : NormedAddCommGroup.{u_2} _X]
      [_inst_4 : InnerProductSpace.{0, u_2} Real _X] [_inst_5 : CompleteSpace.{u_2} _X] [_inst_6 : NormedAddCommGroup.{u_3} _V]
      [_inst_7 : InnerProductSpace.{0, u_3} Real _V] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X)
      (_P : ContinuousLinearMap.{0, 0, u_1, u_3} (RingHom.id.{0} Real) _W _V)
      (_A : ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W))
      (_self :
        ∀ (_w : _W),
          Eq.{1} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} _A _w) _w)
            (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
              (OfNat.ofNat.{0} (nat_lit 2))))
      (_shifted :
        ∀ (_w : _W),
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _w) (OfNat.ofNat.{0} (nat_lit 2)))
            (HAdd.hAdd.{0, 0, 0}
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_3} (DFunLike.coe.{max (u_1 + 1) (u_3 + 1), u_1 + 1, u_3 + 1} _P _w))
                (OfNat.ofNat.{0} (nat_lit 2)))
              (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w))
                (OfNat.ofNat.{0} (nat_lit 2)))))
      (_h : Fin (OfNat.ofNat.{0} (nat_lit 0)) → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin (OfNat.ofNat.{0} (nat_lit 0)) → StrongDual.{0, u_3} Real _V) (_initial : _X) (_a : Real),
      And (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a) _a)
        (And (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh _h) (OfNat.ofNat.{0} (nat_lit 0)))
          (And
            (∀ (_t : Real),
              And
                (Eq.{u_2 + 1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                    _initial _a _t)
                  _initial)
                (And
                  (Eq.{u_1 + 1}
                    (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                      _initial _a _t)
                    (OfNat.ofNat.{u_1} (nat_lit 0)))
                  (And
                    (Eq.{u_3 + 1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{u_3} _h _f _a _t)
                      (OfNat.ofNat.{u_3} (nat_lit 0)))
                    (Eq.{u_1 + 1}
                      (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{u_1, u_2, u_3} _I _P _A _self _shifted _h _f
                        _initial _a _t)
                      (OfNat.ofNat.{u_1} (nat_lit 0))))))
            (Eq.{1}
              (MeasureTheory.integral.{0, 0}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                  (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish _h _a))
                fun (_t : Real) =>
                HPow.hPow.{0, 0, 0}
                  (Norm.norm.{u_2}
                    (HSub.hSub.{u_2, u_2, u_2}
                      (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{u_1, u_2, u_3} _I _P _A _self _shifted
                        _h _f _initial _a _t)
                      (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I
                        (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{u_1, u_2, u_3} _I _P _A _self _shifted
                          _h _f _initial _a _t))))
                  (OfNat.ofNat.{0} (nat_lit 2)))
              (OfNat.ofNat.{0} (nat_lit 0))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.empty_grid_retains_only_arbitrary_initial

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_a : Real),
      And
        (Eq.{1}
          (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState.{0, 0, 0}
            (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
            (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p) (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
            (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
            (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _a)
          (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState _p _h _f _initial _a))
        (And
          (Eq.{1}
            (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm.{0, 0, 0}
              (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
              (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p) (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
              (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
              (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _a)
            (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm _p _h _f _initial _a))
          (And
            (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad.{0} _h _f _a)
              (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad _p _h _f _a))
            (And
              (Eq.{1}
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual.{0, 0, 0}
                  (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _a)
                (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual _p _h _f _initial _a))
              (Eq.{1}
                (Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect.{0, 0, 0}
                  (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.formVelocity _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.coupledForm _p)
                  (Navier.Semantics.FreeSurfaceStateSpace.coupledForm_self _p)
                  (Navier.Semantics.FreeSurfaceHilbertDiscreteHistoryRegressions.primary_shifted _p) _h _f _initial _a)
                (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect _p _h _f _initial _a))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_reconstruction_preserves_the_actual_five_functions

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_a : Real) (_θ : Real → Real),
      ContDiff.{0, 0, 0} Real (OfNat.ofNat.{0} (nat_lit 1)) _θ →
        Eq.{1}
          (HAdd.hAdd.{0, 0, 0}
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceTimeRegularization.formPivot _p)
                  (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm _p _h _f _initial _a _t)))
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (_θ _t)
                (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual _p _h _f _initial _a _t)))
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0}
              (HSMul.hSMul.{0, 0, 0} (_θ (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish _h _a))
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.pivot _p)
                  (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.state _p _h _f _initial _n le_rfl.{0})))
              (HSMul.hSMul.{0, 0, 0} (_θ _a)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.pivot _p) _initial)))
            (MeasureTheory.integral.{0, 0}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
                (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish _h _a))
              fun (_t : Real) =>
              HSMul.hSMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect _p _h _f _initial _a _t))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_boundary_formula_is_the_generic_formula

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_a : Real),
      Eq.{1}
        (MeasureTheory.integral.{0, 0}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a
            (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish _h _a))
          fun (_t : Real) =>
          HPow.hPow.{0, 0, 0}
            (Norm.norm.{0}
              (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState _p _h _f _initial _a _t)
                (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
                  (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm _p _h _f _initial _a _t))))
            (OfNat.ofNat.{0} (nat_lit 2)))
        (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 1)) : Real) (OfNat.ofNat.{0} (nat_lit 3)))
          (Finset.sum.{0, 0} Finset.univ.{0} fun (_i : Fin _n) =>
            HMul.hMul.{0, 0, 0} (Subtype.val.{1} (_h _i))
              (HPow.hPow.{0, 0, 0}
                (Norm.norm.{0} (Navier.Semantics.FreeSurfaceEvolutionDiscreteHistory.increment _p _h _f _initial _i))
                (OfNat.ofNat.{0} (nat_lit 2))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_exact_mismatch_is_the_generic_quadrature

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_n : Nat}
      (_h : Fin _n → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r)
      (_f : Fin _n → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_initial : Navier.Semantics.FreeSurfaceStateSpace.X _p) (_a _t : Real),
      LE.le.{0} (Norm.norm.{0} (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect _p _h _f _initial _a _t))
        (Norm.norm.{0}
          (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState _p _h _f _initial _a _t)
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
              (Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm _p _h _f _initial _a _t)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_pivot_defect_retains_the_contractive_specialization

example :
    Fin (OfNat.ofNat.{0} (nat_lit 1)) → Subtype.{1} fun (_r : Real) => LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) _r :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unitStep

example :
    Fin (OfNat.ofNat.{0} (nat_lit 1)) → StrongDual.{0, 0} Real Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.zeroScalarLoads

example :
    formState scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
            unitStep zeroScalarLoads 1 0 = 1 / 2 ∧
          state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
            unitStep zeroScalarLoads 1 1 (by omega) = 1 / 2 ∧
          increment scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
            unitStep zeroScalarLoads 1 0 = -1 / 2 :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.one_cell_zero_load_halves_actual_state

example :
    finish unitStep 1 = 2 ∧
          (finish unitStep 1 + 1) • pivot scalarIdentity
            (state scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)
              unitStep zeroScalarLoads 1 1 (by omega)) = scalarDissipation (3 / 2) ∧
          ((1 : ℝ) + 1) • pivot scalarIdentity 1 = scalarDissipation 2 ∧
          scalarDissipation (3 / 2) ≠ 0 ∧ scalarDissipation 2 ≠ 0 ∧
          scalarDissipation (3 / 2) ≠ scalarDissipation 2 ∧
          (∫ t, (FreeSurfaceHilbertTimeReconstruction.defect scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unitStep zeroScalarLoads 1 1 t ∂timeMeasure 1 (finish unitStep 1)) =
            scalarDissipation (1 / 4) ∧
          0 < (∫ t, ((FreeSurfaceHilbertTimeReconstruction.defect scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unitStep zeroScalarLoads 1 1 t) 1
            ∂timeMeasure 1 (finish unitStep 1)) ∧
          (∫ t, formPivot scalarIdentity ((FreeSurfaceHilbertTimeReconstruction.rightForm scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unitStep zeroScalarLoads 1 1 t)
            ∂timeMeasure 1 (finish unitStep 1)) +
            (∫ t, (t + 1) • (FreeSurfaceHilbertTimeReconstruction.stepDual scalarIdentity scalarIdentity scalarDissipation scalar_self (scalar_shifted scalarIdentity)) unitStep zeroScalarLoads 1 1 t ∂timeMeasure 1 (finish unitStep 1)) =
              scalarDissipation (-3 / 4) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.positive_tested_defect_has_negative_boundary_sign_and_two_unequal_anchors

end PublicStatementGuards

section ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.finish

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellStart

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_zero

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_succ

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_mono

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.grid_strict

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cellEnd_eq

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_positive

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_order

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cell_subset

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cells_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.cells_disjoint

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.start_le_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.start_le_finish

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_continuous

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_before

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_after

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_continuous

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.ramp_grid

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_grid

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_before

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_after

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.steps_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.steps_outside

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.step_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.step_balance

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affineState_memL2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_memL2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_memL2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_memL2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_memL2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_memL2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepLoad_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.step_le_mesh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.step_le_mesh

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mesh_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.mismatch_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.rightForm_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.stepDual_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affine_boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.affine_boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.defect_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.test_defect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.test_defect_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.nonsurjective_right_form_and_pivot_defect_are_identically_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.nonsurjective_right_form_and_pivot_defect_are_identically_zero

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.nonsurjective_mismatch_attains_mesh_third_despite_zero_pivot_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.nonsurjective_mismatch_attains_mesh_third_despite_zero_pivot_defect

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unequal_shared_endpoint_belongs_to_left_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unequal_shared_endpoint_belongs_to_left_step

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unequal_signed_grid_has_exact_weighted_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unequal_signed_grid_has_exact_weighted_mismatch

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.noncontractive_initial_pivot_defect_requires_factor_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.noncontractive_initial_pivot_defect_requires_factor_two

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.empty_grid_retains_only_arbitrary_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.empty_grid_retains_only_arbitrary_initial

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_reconstruction_preserves_the_actual_five_functions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_reconstruction_preserves_the_actual_five_functions

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_boundary_formula_is_the_generic_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_boundary_formula_is_the_generic_formula

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_exact_mismatch_is_the_generic_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_exact_mismatch_is_the_generic_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_pivot_defect_retains_the_contractive_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.primary_pivot_defect_retains_the_contractive_specialization

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unitStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.unitStep

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.zeroScalarLoads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.zeroScalarLoads

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.one_cell_zero_load_halves_actual_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.one_cell_zero_load_halves_actual_state

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.positive_tested_defect_has_negative_boundary_sign_and_two_unequal_anchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstructionRegressions.positive_tested_defect_has_negative_boundary_sign_and_two_unequal_anchors

end ExactPublicAxiomGuards
end
