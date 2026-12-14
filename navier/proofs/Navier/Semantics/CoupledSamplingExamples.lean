import Navier.Semantics.CoupledStock
import Mathlib.Tactic.FinCases

/-! Cancellation, normalization and accumulated stock defects. -/

namespace Navier.Semantics.CoupledSamplingExamples

open CoupledAmount AmountComparison FieldSampling
open scoped NNReal

noncomputable section

private theorem norm_two (r : Fin 2 → ℝ) : ‖r‖ = max |r 0| |r 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ((abs_nonneg (r 0)).trans (le_max_left _ _))).mpr
    intro j
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm r 0) (norm_le_pi_norm r 1)

private def heat : HybridModel.Coefficients := ⟨1, 1, 0⟩
private def mean : HybridModel.Field 2 := fun _ => 1 / 2
private def contrast : HybridModel.Field 2 := fun j => if j = 0 then 1 else -1

theorem signed_sample_sharpens_envelope :
    accumulated heat mean contrast (1 / 8) ≤ 1 / 32 ∧
      integralEnvelope heat mean contrast (1 / 8) = 1 / 32 := by
  have envelope : integralEnvelope heat mean contrast (1 / 8) = 1 / 32 := by
    norm_num [integralEnvelope, norm_two, mean, contrast, sample, amount, heat,
      HybridModel.generator_apply, Fin.sum_univ_succ, show (1 : Fin 2) + 1 = 0 from rfl]
  refine ⟨?_, envelope⟩
  rw [← envelope]
  exact sample_integral_bound heat (by intro j; norm_num [mean])
    (by norm_num [mean]) contrast (by norm_num)

theorem zero_duration (r : HybridModel.Field 2) :
    accumulated heat mean r 0 = 0 ∧ integralEnvelope heat mean r 0 = 0 := by
  simp [accumulated, integralEnvelope]

theorem constant_mode_is_retained (h : ℝ≥0) :
    accumulated heat mean (fun _ => 3) h = 3 * h := by
  simp [accumulated, evolve_constant, sample, mean, smul_eq_mul, mul_comm]

theorem unnormalized_sample_exceeds_field_norm :
    ‖fun _ : Fin 2 => (1 : ℝ)‖ < sample (fun _ => 1) (fun _ : Fin 2 => 1) := by
  norm_num [norm_two, sample, Fin.sum_univ_succ]

theorem scalar_damping_retains_initial_error :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |Real.exp (-t)| ≤ 1 := by
  apply ScalarComparison.dissipative_bound (e := fun t => Real.exp (-t))
    (v := fun t => -Real.exp (-t)) (D := fun _ => 0)
    (Real.continuous_exp.comp continuous_neg).continuousOn ?_ ?_
    (by norm_num) continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
  · intro t _
    simpa using (((hasDerivAt_id t).neg).exp).hasDerivWithinAt (s := Set.Ici t)
  · intro t _
    exact ⟨1, 0, by norm_num, by ring, by simp⟩

private def bath : Model 1 Unit where
  transport := ⟨0, 0, 0⟩
  weight _ _ := 1
  weight_nonneg _ _ := by norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨1, by norm_num⟩
  saturation := 1
  conductance _ s := s

private def tube : Tube bath where
  stocks _ := Set.Icc 0 1
  bound _ := 1
  nonneg _ _ h := h.1
  bounded _ _ h := h.2
  monotone _ := fun _ _ _ _ h => h
  dominance j l different := (different (Subsingleton.elim j l)).elim

private def reconstruction (t : ℝ) : State 1 Unit
  | .inl _ => 1
  | .inr _ => 1 / 2 + t / 4

private def reference : State 1 Unit
  | .inl _ => 1
  | .inr _ => 1 / 4

private def residual : State 1 Unit := stockOnly (fun _ => 1 / 4)

theorem integrated_stock_defect_retained :
    |reconstruction 1 (.inr ()) - reference (.inr ())| ≤ 1 := by
  have bound := tube.stock_segment_bound () (z := reconstruction) (y := fun _ => reference)
    (residual := fun _ => residual) 0 (h := 1) (E := 1 / 2) (initialError := 1 / 4)
    (defectBudget := fun t => t / 4) (defectRate := fun _ => 1 / 4) (by norm_num)
    (by dsimp [reconstruction]; fun_prop) continuousOn_const ?_ ?_ ?_ ?_
    (by intro t ht; norm_num [residual, stockOnly]) (by norm_num [reference, reconstruction])
    (by norm_num) (by fun_prop) ?_
  · norm_num [tube, bath, integralEnvelope, sample, amount] at bound
    exact bound
  · intro t _
    simpa [Model.rhs, Model.rate, Model.sample, bath, reconstruction, residual, stockOnly] using
      (((hasDerivAt_id t).div_const 4).const_add (1 / 2)).hasDerivWithinAt (s := Set.Ici t)
  · intro t _
    simpa [Model.rhs, Model.rate, Model.sample, bath, reference] using
      hasDerivWithinAt_const t (Set.Ici t) (1 / 4 : ℝ)
  · intro t ht
    constructor
    · intro i
      change (1 / 2 + t / 4 : ℝ) ∈ Set.Icc 0 1
      constructor <;> linarith [ht.1, ht.2]
    · intro i
      norm_num [tube, reference]
  · intro t ht
    simp only [evolve, map_zero, fieldOnly, Pi.zero_apply, sub_zero, amount,
      Fintype.sum_sum_type, Fintype.sum_unique, Pi.sub_apply, reconstruction, reference]
    norm_num
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  · intro t _
    simpa using ((hasDerivAt_id t).div_const 4).hasDerivWithinAt (s := Set.Ici t)

private def installed : State 1 Unit
  | .inl _ => 1
  | .inr _ => 7 / 8

theorem endpoint_jump_and_joint_cap_retained :
    |installed (.inr ()) - reference (.inr ())| ≤ 5 / 8 := by
  have joint : amount (installed - fieldOnly (0 : HybridModel.Field 1) - reference) ≤ 5 / 8 := by
    norm_num [amount, Fintype.sum_sum_type, installed, reference, fieldOnly]
  have bound := stock_endpoint_budget installed (reconstruction 1) reference 0 ()
    integrated_stock_defect_retained joint
  norm_num [installed, reconstruction] at bound ⊢
  exact bound

theorem endpoint_jump_is_retained :
    |installed (.inr ()) - reference (.inr ())| ≤ 5 / 8 ∧
      1 / 2 < |installed (.inr ()) - reference (.inr ())| := by
  have stock : |reconstruction 1 (.inr ()) - reference (.inr ())| ≤ 1 / 2 := by
    norm_num [reconstruction, reference]
  have joint : amount (installed - fieldOnly (0 : HybridModel.Field 1) - reference) ≤ 1 := by
    norm_num [amount, Fintype.sum_sum_type, installed, reference, fieldOnly]
  have bound := stock_endpoint_budget installed (reconstruction 1) reference 0 () stock joint
  constructor
  · norm_num [installed, reconstruction] at bound ⊢
    exact bound
  · norm_num [installed, reference]

end
end Navier.Semantics.CoupledSamplingExamples

/-- info: 'Navier.Semantics.CoupledSamplingExamples.signed_sample_sharpens_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.signed_sample_sharpens_envelope

/-- info: 'Navier.Semantics.CoupledSamplingExamples.zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.zero_duration

/-- info: 'Navier.Semantics.CoupledSamplingExamples.constant_mode_is_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.constant_mode_is_retained

/-- info: 'Navier.Semantics.CoupledSamplingExamples.unnormalized_sample_exceeds_field_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.unnormalized_sample_exceeds_field_norm

/-- info: 'Navier.Semantics.CoupledSamplingExamples.scalar_damping_retains_initial_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.scalar_damping_retains_initial_error

/-- info: 'Navier.Semantics.CoupledSamplingExamples.integrated_stock_defect_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.integrated_stock_defect_retained

/-- info: 'Navier.Semantics.CoupledSamplingExamples.endpoint_jump_and_joint_cap_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.endpoint_jump_and_joint_cap_retained

/-- info: 'Navier.Semantics.CoupledSamplingExamples.endpoint_jump_is_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledSamplingExamples.endpoint_jump_is_retained
