import Navier.Semantics.CoupledResidual
import Navier.Semantics.CoupledCurvature

/-! Curvature, endpoint residuals and conservative exchange cannot be omitted. -/

namespace Navier.Semantics.ResidualExamples

open ResidualQuadrature CoupledAmount AmountComparison
open scoped NNReal

noncomputable section

theorem zero_duration (left right : ℝ) (M : ℝ≥0) : budget left right 0 M 0 = 0 :=
  budget_zero _ _ _ _

theorem curved_residual_has_nonzero_budget :
    (∫ t in (0 : ℝ)..1, |t * (1 - t)|) ≤ (1 / 6 : ℝ) ∧
      budget 0 0 1 2 1 = (1 / 6 : ℝ) := by
  have bound := integral_abs_le_budget (f := fun t => t * (1 - t))
    (f' := fun t => 1 - 2 * t) (f'' := fun _ => -2) 2 (by norm_num : (0 : ℝ) < 1)
    (by fun_prop) (fun t _ => ?_) (fun t _ => ?_) (by intros; norm_num)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  · have value := budget_endpoint 0 0 (h := 1) 2 (by norm_num)
    norm_num at value
    exact ⟨by simpa [value] using bound, value⟩
  · convert! (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1) using 1
    simp
    ring
  · simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1

theorem affine_residual_retains_endpoints :
    (∫ t in (0 : ℝ)..1, |1 + t|) ≤ (3 / 2 : ℝ) ∧ budget 1 2 1 0 1 = (3 / 2 : ℝ) := by
  have bound := integral_abs_le_budget (f := fun t => 1 + t)
    (f' := fun _ => 1) (f'' := fun _ => 0) 0 (by norm_num : (0 : ℝ) < 1)
    (by fun_prop) (fun t _ => (hasDerivAt_id t).const_add 1)
    (fun t _ => hasDerivAt_const t 1) (by intros; norm_num)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  have value := budget_endpoint 1 2 (h := 1) 0 (by norm_num)
  norm_num at value
  norm_num only [zero_add, show (1 : ℝ) + 1 = 2 by norm_num] at bound
  rw [value] at bound
  exact ⟨bound, value⟩

theorem sign_changing_residual :
    (∫ t in (0 : ℝ)..1, |t - 1 / 2|) ≤ (1 / 2 : ℝ) := by
  have bound := integral_abs_le_budget (f := fun t => t - 1 / 2)
    (f' := fun _ => 1) (f'' := fun _ => 0) 0 (by norm_num : (0 : ℝ) < 1)
    (by fun_prop) (fun t _ => (hasDerivAt_id t).sub_const (1 / 2))
    (fun t _ => hasDerivAt_const t 1) (by intros; norm_num)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  have value := budget_endpoint (-(1 / 2)) (1 / 2) (h := 1) 0 (by norm_num)
  norm_num at value
  norm_num only [zero_sub, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at bound
  rwa [value] at bound

/-- All four curvature terms can reinforce each other. -/
theorem curvature_terms_are_sharp :
    |DissolutionCurvature.second 1 (3 / 2)
      (fun t => 1 - t - t ^ 2 / 2) (fun t => 1 / 2 - t + t ^ 2 / 2)
      (fun t => 1 + t) (fun _ => 1) (fun t => -1 + t) (fun _ => 1) 0| = (20 / 9 : ℝ) ∧
    |DissolutionCurvature.second 1 (3 / 2)
      (fun t => 1 - t - t ^ 2 / 2) (fun t => 1 / 2 - t + t ^ 2 / 2)
      (fun t => 1 + t) (fun _ => 1) (fun t => -1 + t) (fun _ => 1) 0| ≤ (20 / 9 : ℝ) := by
  constructor
  · norm_num [DissolutionCurvature.second]
  · have bound := DissolutionCurvature.second_bound
      (stock := fun t => 1 - t - t ^ 2 / 2) (concentration := fun t => 1 / 2 - t + t ^ 2 / 2)
      (rho := fun t => 1 + t) (rho' := fun _ => 1) (c' := fun t => -1 + t) (c'' := fun _ => 1)
      (t := 0) (K := 1) (saturation := 3 / 2) (floor := 1) (upper := 1)
      (R := 1) (R' := 1) (C' := 1) (C'' := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at bound
    exact bound

private def bath : Model 1 Unit where
  transport := ⟨0, 0, 0⟩
  weight _ _ := 1
  weight_nonneg _ _ := by norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨1, by norm_num⟩
  saturation := 1
  conductance _ _ := 0

private def tube : Tube bath where
  stocks _ := Set.univ
  bound _ := 0
  nonneg _ _ _ := le_rfl
  bounded _ _ _ := le_rfl
  monotone _ := monotoneOn_const
  dominance _ _ _ := by simp [bath, HybridModel.generator_apply]

private def reconstruction : Reconstruction bath 1 where
  initialStock _ := 1
  left _ := 1
  slope _ := 0
  field t _ := t
  field_continuous _ := continuousOn_id
  field_derivative t _ _ := by
    convert! (hasDerivAt_id t).hasDerivWithinAt (s := Set.Ici t) using 1
    simp [bath, HybridModel.generator_apply]

private def curvature : reconstruction.Curvature where
  first _ _ := 0
  second _ _ := 0
  cap _ := 0
  continuous _ := by simp [Model.rate, bath]; exact continuousOn_const
  derivative _ t _ := by simpa [Model.rate, bath] using hasDerivAt_const t (0 : ℝ)
  derivative_second _ t _ := hasDerivAt_const t 0
  bound _ _ _ := by norm_num

private def reference : State 1 Unit
  | .inl _ => 0
  | .inr _ => 5 / 4

/-- The initial quarter-unit error and both sides of the exchange are sharp at the endpoint. -/
theorem joint_budget_retains_initial_error_and_exchange :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, amount (reconstruction.state t - reference) ≤ 9 / 4) ∧
      amount (reconstruction.state 1 - reference) = 9 / 4 := by
  have bound := curvature.joint_error_bound tube (by norm_num) (y := fun _ => reference)
    (E := 1 / 4) (fun _ => continuousOn_const) (fun t _ p => ?_)
    (by intros; exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩) ?_
  · constructor
    · norm_num [Reconstruction.Curvature.endpoint, Reconstruction.mismatch, curvature,
        reconstruction, bath, Model.rate] at bound
      intro t ht
      exact bound t ht.1 ht.2
    · norm_num [amount, Fintype.sum_sum_type, Reconstruction.state, reconstruction, reference]
  · have constant := hasDerivWithinAt_const t (Set.Ici t) (reference p)
    cases p <;> simpa [Model.rhs, Model.rate, bath, HybridModel.generator_apply, reference] using constant
  · norm_num [amount, Fintype.sum_sum_type, Reconstruction.state, reconstruction, reference]

private def conservativeTube : Tube bath where
  stocks _ := Set.univ
  bound _ := 1
  nonneg _ _ _ := le_rfl
  bounded _ _ _ := by norm_num [bath]
  monotone _ := monotoneOn_const
  dominance j l different := (different (Subsingleton.elim j l)).elim

/-- A loose conductance cap keeps every error contribution visible. -/
theorem stock_budget_retains_correction_and_inherited_error :
    |reconstruction.state 1 (.inr ()) - reference (.inr ())| ≤ (15 / 4 : ℝ) := by
  have bound := curvature.stock_error_bound conservativeTube (by norm_num) () (fun _ => 1 / 2)
    (y := fun _ => reference) (E := 2) (initialError := 1 / 4)
    continuousOn_const (fun t _ => ?_)
    (by intros; exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩) ?_ ?_
  · norm_num [conservativeTube, bath, FieldSampling.integralEnvelope, FieldSampling.sample,
      amount, HybridModel.generator_apply, Reconstruction.Curvature.endpoint,
      Reconstruction.mismatch, curvature, reconstruction, Model.rate] at bound
    exact bound
  · simpa [Model.rhs, Model.rate, bath, reference] using
      hasDerivWithinAt_const t (Set.Ici t) (5 / 4 : ℝ)
  · intro t ht
    rw [FieldSampling.evolve_constant]
    simp only [amount, Fintype.sum_sum_type, Fintype.sum_unique, Pi.sub_apply,
      Reconstruction.state, reconstruction, reference, fieldOnly]
    norm_num
    rw [abs_of_nonpos (by linarith [ht.1] : 1 - t - 5 / 4 ≤ 0)]
    rcases le_total t (1 / 2) with before | after
    · rw [abs_of_nonpos (by linarith : t - 1 / 2 ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2)]
      linarith [ht.2]
  · norm_num [Reconstruction.state, reconstruction, reference]

private def diffusionBath : Model 1 Unit :=
  { bath with conductance := fun _ s => s ^ (1 / 3 : ℝ) }

private def stationary : Reconstruction diffusionBath 1 where
  initialStock _ := 1
  left _ := 0
  slope _ := 0
  field _ _ := 0
  field_continuous _ := continuousOn_const
  field_derivative t _ _ := by
    simpa [diffusionBath, bath, HybridModel.generator_apply] using
      hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)

private def diffusionBounds : stationary.DiffusionBounds where
  coefficient _ := 1
  law _ _ := by simp [diffusionBath]
  floor _ := ⟨1, by norm_num⟩
  upper _ := 1
  rhoMax _ := 0
  cFirst _ _ := 0
  cSecond _ _ := 0
  firstMax _ := 0
  secondMax _ := 0
  stocks _ _ _ := by simp [stationary, Reconstruction.state]
  gap _ _ _ := by simp [Model.sample, diffusionBath, bath, stationary, Reconstruction.state]
  sampled_derivative _ t _ := by
    simpa [Model.sample, diffusionBath, bath, stationary, Reconstruction.state] using
      hasDerivAt_const t (0 : ℝ)
  sampled_second _ t _ := hasDerivAt_const t 0
  rho_bound _ _ _ := by simp [stationary]
  first_bound _ _ _ := by simp
  second_bound _ _ _ := by simp

/-- Zero curvature does not erase the mismatch between prescribed and constitutive rates. -/
theorem diffusion_curvature_keeps_endpoint_defect :
    diffusionBounds.curvature.cap () = 0 ∧
      diffusionBounds.curvature.budget () 1 = 1 ∧
      |stationary.mismatch (1 / 2) ()| ≤ diffusionBounds.curvature.envelope () (1 / 2) := by
  refine ⟨?_, ?_, diffusionBounds.curvature.mismatch_bound (by norm_num) () (by norm_num)⟩
  · norm_num [Reconstruction.DiffusionBounds.curvature, Reconstruction.DiffusionBounds.cap,
      diffusionBounds, stationary]
    rfl
  · rw [diffusionBounds.curvature.budget_endpoint (by norm_num)]
    norm_num [Reconstruction.Curvature.endpoint, Reconstruction.mismatch,
      Reconstruction.DiffusionBounds.curvature, Reconstruction.DiffusionBounds.cap,
      diffusionBounds, stationary, Model.rate, Model.sample, Reconstruction.state, diffusionBath, bath]
    rfl

end
end Navier.Semantics.ResidualExamples

/-- info: 'Navier.Semantics.ResidualExamples.zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.zero_duration

/-- info: 'Navier.Semantics.ResidualExamples.curved_residual_has_nonzero_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.curved_residual_has_nonzero_budget

/-- info: 'Navier.Semantics.ResidualExamples.affine_residual_retains_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.affine_residual_retains_endpoints

/-- info: 'Navier.Semantics.ResidualExamples.sign_changing_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.sign_changing_residual

/-- info: 'Navier.Semantics.ResidualExamples.curvature_terms_are_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.curvature_terms_are_sharp

/-- info: 'Navier.Semantics.ResidualExamples.joint_budget_retains_initial_error_and_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.joint_budget_retains_initial_error_and_exchange

/-- info: 'Navier.Semantics.ResidualExamples.stock_budget_retains_correction_and_inherited_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.stock_budget_retains_correction_and_inherited_error

/-- info: 'Navier.Semantics.ResidualExamples.diffusion_curvature_keeps_endpoint_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ResidualExamples.diffusion_curvature_keeps_endpoint_defect
