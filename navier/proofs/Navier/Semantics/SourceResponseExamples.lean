import Navier.Semantics.SourceResponse
import Navier.Semantics.VolterraDiffusion
import Mathlib.Tactic.FinCases

/-! Volume normalization, retained bath modes and concrete kinetic constants. -/

namespace Navier.Semantics.SourceResponseExamples

open CoupledAmount DissolutionKinetics FieldSampling
open scoped NNReal

noncomputable section

private def law : Law := ⟨1, 1⟩

private def stocks : StockRange := ⟨⟨1, by norm_num⟩, 8, by norm_num⟩

private theorem cube_root_eight : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
  convert Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 3) (by norm_num) (by norm_num) using 1
  norm_num

theorem concrete_kinetic_constants :
    law.stockLip stocks = 1 / 3 ∧ law.sampleLip stocks = 2 ∧ law.rateCap stocks = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply NNReal.coe_injective
    change (1 : ℝ) * 1 * (1 / 3) * 1 ^ (-(2 / 3) : ℝ) = 1 / 3
    norm_num
  · apply NNReal.coe_injective
    change (1 : ℝ) * 8 ^ (1 / 3 : ℝ) = 2
    rw [one_mul, cube_root_eight]
  · apply NNReal.coe_injective
    change (1 : ℝ) * 8 ^ (1 / 3 : ℝ) * 1 = 2
    rw [one_mul, mul_one, cube_root_eight]

theorem kinetic_bound_crosses_saturation :
    |law.rate 1 (1 / 2) - law.rate 8 (3 / 2)| = 1 / 2 ∧
      |law.rate 1 (1 / 2) - law.rate 8 (3 / 2)| ≤
        law.stockLip stocks * |(1 : ℝ) - 8| + law.sampleLip stocks * |(1 / 2 : ℝ) - 3 / 2| := by
  constructor
  · norm_num [law, Law.rate]
  · exact law.rate_lipschitz stocks (by norm_num [StockRange.Contains, stocks])
      (by norm_num [StockRange.Contains, stocks]) (by norm_num)

private def uniform : Model 3 Unit where
  transport := ⟨1, 1, 0⟩
  weight _ _ := 1 / 3
  weight_nonneg _ _ := by norm_num
  weight_sum _ := by norm_num [Fin.sum_univ_succ]
  inverseVolume := ⟨6, by norm_num⟩
  saturation := 1
  conductance _ s := s ^ (1 / 3 : ℝ)

theorem uniform_source_retains_bath_feedback (t : ℝ) : uniform.responseKernel () () t = 2 := by
  norm_num [Model.responseKernel, uniform, evolve_constant, FieldSampling.sample, Fin.sum_univ_succ]

private def emitting (T : ℝ) : VolterraComparison.History T :=
  uniform.responseHistory () (fun _ => 0) 2 T (fun _ => 1) continuousOn_const

theorem unit_emission_stock_and_bath (T t : ℝ) :
    (emitting T).stock t = 2 - t ∧ (emitting T).sample t = 2 * t := by
  constructor
  · simp [emitting, Model.responseHistory, VolterraComparison.History.stock]
  · simp [emitting, Model.responseHistory, VolterraComparison.History.sample,
      uniform_source_retains_bath_feedback, evolve_constant, FieldSampling.sample]
    ring

private def saturated (T : ℝ) : VolterraComparison.History T :=
  uniform.responseHistory () (fun _ => 1) 1 T (fun _ => 0) continuousOn_const

theorem saturated_history_admitted (T : ℝ) : VolterraDiffusion.Admissible law stocks (saturated T) := by
  apply VolterraDiffusion.admissible uniform law stocks (fun _ => 1) 1 T (fun _ => 0)
    continuousOn_const
  · intro j
    norm_num
  · rfl
  · intro s
    simp [uniform, law]
  · intro t ht
    norm_num [VolterraDiffusion.state, StockRange.Contains, stocks]
  · intro t ht
    norm_num [Model.rate, Model.sample, VolterraDiffusion.state, Model.sourceField,
      evolve_constant, FieldSampling.sample, uniform, Fin.sum_univ_succ]

private def nodal (cells : ℕ) (positive : 0 < cells) : Model cells Unit where
  transport := ⟨(cells : ℝ≥0) ^ 2, (cells : ℝ≥0) ^ 2, 0⟩
  weight j _ := if j = ⟨0, positive⟩ then 1 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨cells, by exact_mod_cast positive⟩
  saturation := 1
  conductance _ s := s ^ (1 / 3 : ℝ)

/-- The zero-lag height is unbounded in the mesh even with diffusive generator scaling. -/
theorem nodal_self_response_at_zero (cells : ℕ) (positive : 0 < cells) :
    (nodal cells positive).responseKernel () () 0 = cells := by
  rw [Model.responseKernel_zero]
  simp [nodal]

end
end Navier.Semantics.SourceResponseExamples

/-- info: 'Navier.Semantics.SourceResponseExamples.concrete_kinetic_constants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.SourceResponseExamples.concrete_kinetic_constants

/-- info: 'Navier.Semantics.SourceResponseExamples.kinetic_bound_crosses_saturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.SourceResponseExamples.kinetic_bound_crosses_saturation

/-- info: 'Navier.Semantics.SourceResponseExamples.uniform_source_retains_bath_feedback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.SourceResponseExamples.uniform_source_retains_bath_feedback

/-- info: 'Navier.Semantics.SourceResponseExamples.unit_emission_stock_and_bath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.SourceResponseExamples.unit_emission_stock_and_bath

/-- info: 'Navier.Semantics.SourceResponseExamples.saturated_history_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.SourceResponseExamples.saturated_history_admitted

/-- info: 'Navier.Semantics.SourceResponseExamples.nodal_self_response_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.SourceResponseExamples.nodal_self_response_at_zero
