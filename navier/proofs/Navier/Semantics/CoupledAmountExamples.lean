import Navier.Semantics.CoupledReset
import Mathlib.Tactic.FinCases

/-! Coupling, signed corrections and nontrivial reset sensitivity. -/

namespace Navier.Semantics.CoupledAmountExamples

open CoupledAmount

noncomputable section

private def coupled : Model 2 Bool where
  transport := ⟨1, 1, 0⟩
  weight _ _ := 1 / 2
  weight_nonneg _ _ := by norm_num
  weight_sum _ := by norm_num [Fin.sum_univ_succ]
  inverseVolume := ⟨1 / 4, by norm_num⟩
  saturation := 1
  conductance _ s := s ^ (1 / 3 : ℝ)

private def tube : Tube coupled := coupled.diffusionLimitedTube (fun _ => 1) (fun _ => 1)
  (by intro i s; simp [coupled]) (by
    intro j l different
    fin_cases j <;> fin_cases l <;>
      norm_num [coupled, HybridModel.generator_apply, Pi.single_apply] at * <;>
      split_ifs <;> norm_num)

theorem diffusion_limited_domain_inhabited :
    tube.Contains (fun _ => 1) := by
  intro i
  norm_num [tube, Model.diffusionLimitedTube]

private def dry : State 2 Bool
  | .inl _ => 0
  | .inr _ => 1

private def saturated : State 2 Bool
  | .inl _ => 4
  | .inr _ => 1

theorem bath_changes_both_rates (i : Bool) :
    coupled.rate dry i = 1 ∧ coupled.rate saturated i = 0 := by
  norm_num [Model.rate, Model.sample, coupled, dry, saturated, Fin.sum_univ_succ]

theorem saturation_secant_admitted :
    ∃ operator : State 2 Bool →L[ℝ] State 2 Bool,
      Minerva.Petri.Metzler operator ∧ (∀ q, ∑ p, operator q p = 0) ∧
        coupled.rhs dry - coupled.rhs saturated = operator (dry - saturated) := by
  apply tube.secant_operator <;>
    intro i <;> norm_num [Tube.Contains, tube, Model.diffusionLimitedTube, dry, saturated]

private def undiffused : Model 2 Bool := { coupled with transport := ⟨0, 0, 0⟩ }

theorem conservation_alone_does_not_supply_dominance :
    ¬Minerva.Petri.Metzler (undiffused.linearize (fun _ => 1) (fun _ => 1 / 4)) := by
  intro metzler
  have bad := metzler (.inl 0) (.inl 1) (by decide)
  rw [Model.linearize_field_field] at bad
  norm_num [undiffused, coupled, HybridModel.generator_apply] at bad

theorem corrected_negative_field_admitted :
    tube.Contains (dry - fieldOnly (fun _ => 4)) ∧
      coupled.rate (dry - fieldOnly (fun _ => 4)) true = 2 := by
  constructor
  · intro i
    norm_num [tube, Model.diffusionLimitedTube, dry, fieldOnly]
  · norm_num [Model.rate, Model.sample, coupled, dry, fieldOnly, Fin.sum_univ_succ]

private def contrast (j : Fin 2) : ℝ := if j = 0 then 1 else -1

theorem zero_sample_correction_has_no_feedback :
    AmountComparison.amount contrast = 2 ∧ coupled.feedback dry contrast = 0 := by
  constructor
  · norm_num [AmountComparison.amount, contrast, Fin.sum_univ_succ]
  · ext (j | i) <;>
      norm_num [Model.feedback, Model.exchange, Model.rate, Model.sample, coupled,
        dry, contrast, fieldOnly, Fin.sum_univ_succ]

theorem signed_endpoint_jump_cancels :
    let actual := saturated - fieldOnly contrast
    contrast + (fun j => actual (.inl j) - saturated (.inl j)) = 0 ∧
      AmountComparison.amount (fun i : Bool => actual (.inr i) - saturated (.inr i)) = 0 := by
  constructor
  · ext j
    simp [fieldOnly]
  · simp [fieldOnly, AmountComparison.amount]

private def uneven : Model 2 Bool := { coupled with
  weight := fun j i => if j = 0 then (if i then 3 / 4 else 1 / 4)
    else (if i then 1 / 4 else 3 / 4)
  weight_nonneg := by intro j i; split_ifs <;> norm_num
  weight_sum := by intro i; cases i <;> norm_num [Fin.sum_univ_succ] }

private def unevenTube : Tube uneven := uneven.diffusionLimitedTube (fun _ => 1) (fun _ => 1)
  (by intro i s; simp [uneven, coupled]) (by
    intro j l different
    fin_cases j <;> fin_cases l <;>
      norm_num [uneven, coupled, HybridModel.generator_apply, Pi.single_apply] at * <;>
      split_ifs <;> norm_num)

private instance : Unique {i : Bool // i ≠ true} where
  default := ⟨false, by decide⟩
  uniq i := by
    apply Subtype.ext
    rcases i with ⟨i, hi⟩
    cases i <;> simp_all

theorem reset_sensitivity_includes_transport_and_overlap :
    unevenTube.resetSensitivity true = 35 / 16 := by
  norm_num [Tube.resetSensitivity, AmountComparison.amount, unevenTube,
    Model.diffusionLimitedTube, uneven, coupled, HybridModel.generator_apply,
    Fin.sum_univ_succ, Fintype.sum_unique,
    show (default : {i : Bool // i ≠ true}).val = false from rfl,
    show (1 : Fin 2) + 1 = 0 from rfl]
  change (2 : ℝ) + 2 * (1 * (1 / 4) * (3 / 8)) = 35 / 16
  norm_num

theorem reset_commutator_nonzero :
    uneven.resetCommutator true dry (.inl 0) = 131 / 128 := by
  norm_num [Model.resetCommutator, Model.reset, Model.rhs, Model.rate, Model.sample,
    Model.without, uneven, coupled, dry, HybridModel.generator_apply,
    Fin.sum_univ_succ, Fintype.sum_unique,
    show (default : {i : Bool // i ≠ true}).val = false from rfl]

private def resetResidual : State 2 {i : Bool // i ≠ true}
  | .inl j => if j = 0 then 1 / 32 else -1 / 64
  | .inr _ => -1 / 64

theorem conservative_reset_residual_is_not_zero_error :
    (∑ p, resetResidual p) = 0 ∧ AmountComparison.amount resetResidual = 1 / 16 := by
  norm_num [AmountComparison.amount, Fintype.sum_sum_type, resetResidual,
    Fin.sum_univ_succ, Fintype.sum_unique]

private def inert : Model 2 Bool := { uneven with conductance := fun _ _ => 0 }

private def inertTube : Tube inert where
  stocks _ := Set.univ
  bound _ := 0
  nonneg _ _ _ := le_rfl
  bounded _ _ _ := le_rfl
  monotone _ := fun _ _ _ _ _ => le_rfl
  dominance j l different := by
    fin_cases j <;> fin_cases l <;>
      norm_num [inert, uneven, coupled, HybridModel.generator_apply, Pi.single_apply] at * <;>
      split_ifs <;> norm_num

private def earlyReset (t : ℝ) : State 2 {i : Bool // i ≠ true}
  | .inl j => NormedSpace.exp (t • HybridModel.generator 2 inert.transport)
      (fun l => inert.weight l true) j
  | .inr _ => 1

/-- Releasing an inert stock early changes the field through a full unit of diffusion time. -/
theorem reset_clock_bound_on_nonzero_interval :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      AmountComparison.amount (inert.reset true dry - earlyReset t) ≤ 2 * t := by
  have derivative (t : ℝ) (j : Fin 2) := field_exponential_derivative inert.transport
    (fun l => inert.weight l true) t j
  have sensitivity : inertTube.resetSensitivity true = 2 := by
    norm_num [Tube.resetSensitivity, inertTube, inert, uneven, coupled,
      AmountComparison.amount, HybridModel.generator_apply, Fin.sum_univ_succ,
      show (1 : Fin 2) + 1 = 0 from rfl]
  have bridge := inertTube.reset_clock_bound true (x := fun _ => dry) (y := earlyReset)
    (a := 0) (b := 1) (initialError := 0) 1
    (fun _ => continuousOn_const) (fun p => ?_) (fun t _ p => ?_)
    (fun t _ p => ?_) (fun _ _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩)
    (fun _ _ => by norm_num [dry]) (by simp [Model.reset, earlyReset, dry, AmountComparison.amount])
  · simpa [sensitivity] using bridge
  · cases p with
    | inl j => exact (continuous_iff_continuousAt.mpr fun t =>
        (derivative t j).continuousAt).continuousOn
    | inr _ => exact continuousOn_const
  · have rhs : inert.rhs dry = 0 := by
      ext p
      cases p <;> simp [Model.rhs, Model.rate, inert, dry, HybridModel.generator_apply]
    simpa only [rhs, Pi.zero_apply] using hasDerivWithinAt_const t (Set.Ici t) (dry p)
  · cases p with
    | inl j =>
      simpa [Model.rhs, Model.rate, Model.without, inert, earlyReset] using
        (derivative t j).hasDerivWithinAt (s := Set.Ici t)
    | inr i =>
      simpa [Model.rhs, Model.rate, Model.without, inert, earlyReset] using
        hasDerivWithinAt_const t (Set.Ici t) (1 : ℝ)

end
end Navier.Semantics.CoupledAmountExamples

/-- info: 'Navier.Semantics.CoupledAmountExamples.diffusion_limited_domain_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.diffusion_limited_domain_inhabited

/-- info: 'Navier.Semantics.CoupledAmountExamples.bath_changes_both_rates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.bath_changes_both_rates

/-- info: 'Navier.Semantics.CoupledAmountExamples.saturation_secant_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.saturation_secant_admitted

/-- info: 'Navier.Semantics.CoupledAmountExamples.conservation_alone_does_not_supply_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.conservation_alone_does_not_supply_dominance

/-- info: 'Navier.Semantics.CoupledAmountExamples.corrected_negative_field_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.corrected_negative_field_admitted

/-- info: 'Navier.Semantics.CoupledAmountExamples.zero_sample_correction_has_no_feedback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.zero_sample_correction_has_no_feedback

/-- info: 'Navier.Semantics.CoupledAmountExamples.signed_endpoint_jump_cancels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.signed_endpoint_jump_cancels

/-- info: 'Navier.Semantics.CoupledAmountExamples.reset_sensitivity_includes_transport_and_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.reset_sensitivity_includes_transport_and_overlap

/-- info: 'Navier.Semantics.CoupledAmountExamples.reset_commutator_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.reset_commutator_nonzero

/-- info: 'Navier.Semantics.CoupledAmountExamples.conservative_reset_residual_is_not_zero_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.conservative_reset_residual_is_not_zero_error

/-- info: 'Navier.Semantics.CoupledAmountExamples.reset_clock_bound_on_nonzero_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmountExamples.reset_clock_bound_on_nonzero_interval
