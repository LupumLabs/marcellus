import Navier.CompleteWorkWitness.PhysicalIntegrals
import Navier.CompleteWorkWitness.Denotation
import Navier.Semantics.FreeSurfaceTensorWorkDualHistory

/-! Physical meaning of the actual emitted optional endpoints. They bound
one fixed candidate's actual work action on the same absolute interval. The
raw endpoints acquire the factor1/2 only when used as Young work charges. -/
namespace Navier.CompleteWorkWitness.EndpointPhysical
open Set MeasureTheory Navier.Semantics
open Aeneas Aeneas.Std Result NavierCompleteWorkSource Navier.CompleteWork
open Navier.CompleteWork.Representation
open FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceTriadPolynomial
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakTimeWork
open FreeSurfacePairedWork FreeSurfacePairedWorkTime ActualFields
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
noncomputable section

theorem raw_budget_numeric (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base)) :
    (Meaning.returnedBudgetValue base:ℝ)=(CellBudget.numerator input:ℝ)/(CellBudget.denominator input:ℝ) := by
  obtain ⟨endTime,_,same⟩:=BaseCall.output_shape input base actual
  rw [same,CellMeaning.budget_numeric_value]
  have rational:=BudgetLeaves.canonical_ratio (CellBudget.numerator input) (CellBudget.denominator input)
  simpa only [CellBudget.canonicalDenominator,Rat.cast_div,Rat.cast_natCast] using
    congrArg (fun q : ℚ => (q:ℝ)) rational

theorem actual_trace_entry (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (t : ℝ) :
    tensorTrace (signedTensor (coefficients (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) t)
      (rate (CellPhysical.initialCoefficients input)))=
      -(TensorMoments.tensor (CandidatePolynomial.realPolynomial input) (normalizedTime input t)) (2,2) := by
  rw [CandidatePolynomial.tensor_actual input valid,absolute_affine input valid,
    FreeSurfacePairedWorkRegressions.actual_trace_is_vertical]

theorem actual_pressure_invariance (input : free_surface.complete_work.TriadCellInput) (t : ℝ)
    (w : WeakField) (compatible : w∈CompatibleWeakFields) :
    tensorAction (pressureTensor (coefficients (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) t)
      (rate (CellPhysical.initialCoefficients input)) (pressure input t)) w=
      action (coefficients (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) t)
        (rate (CellPhysical.initialCoefficients input)) w := pressureTensor_represents _ _ _ _ compatible

theorem actual_upper (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    (Denotation.value out.upper:ℝ)=
      ∫ t,upperIntegrand (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (pressure input) t
        ∂cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input) := by
  have valid:=BaseCall.valid_input input base base_actual
  have meaning:=Denotation.construct_paired_witness_denotation input base test out base_actual witness_actual
  have hd:=CellOutput.nonzero_word_positive _ valid.duration_denominator
  have hk:=PhysicalIntegrals.tensor_den_positive input valid
  have hd' : (input.duration.denominator.val:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have hk' : (CellBudget.tensorDen input:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hk
  have numeric : (Denotation.value out.upper:ℝ)=
      (EndpointModel.upper input:ℝ)/(EndpointModel.denominator input:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) meaning.upper_value
  rw [numeric,PhysicalIntegrals.upper_integral input valid,←CellPhysical.actual_budget_real input base base_actual,
    raw_budget_numeric input base base_actual]
  rw [show (EndpointModel.upper input:ℝ)/(EndpointModel.denominator input:ℝ)=
      (3*(CellBudget.numerator input:ℝ)-(EndpointModel.trace input:ℝ)*(input.duration.numerator.val:ℝ))/
        (12*(input.duration.denominator.val:ℝ)*151200*(CellBudget.tensorDen input:ℝ)^2) from
    Budgets.upper_fraction _ _ _ _ _ hk hd (EndpointModel.upper_nonnegative input)]
  simp only [CellBudget.denominator,CellPhysical.duration,Meaning.ratioValue,Rat.cast_div,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [hd',hk']
  ring

theorem actual_lower (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    (Denotation.value out.lower:ℝ)=TimeClamp.rawLower (CellPhysical.initialCoefficients input) (CellPhysical.startTime input)
      (CellPhysical.duration input) (testField input test) := by
  have valid:=BaseCall.valid_input input base base_actual
  have meaning:=Denotation.construct_paired_witness_denotation input base test out base_actual witness_actual
  have hd:=CellOutput.nonzero_word_positive _ valid.duration_denominator
  have hk:=PhysicalIntegrals.tensor_den_positive input valid
  have hd' : (input.duration.denominator.val:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have hk' : (CellBudget.tensorDen input:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hk
  have hh : (Budgets.q48:ℝ)≠0 := by norm_num [Budgets.q48]
  have numeric : (Denotation.value out.lower:ℝ)=
      (EndpointModel.lower input test:ℝ)/(EndpointModel.denominator input:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) meaning.lower_value
  rw [numeric,show (EndpointModel.lower input test:ℝ)/(EndpointModel.denominator input:ℝ)=
      max 0 ((input.duration.numerator.val:ℝ)*(-(2*(Budgets.q48:ℝ)*(EndpointModel.action input test:ℝ)+
        (CellBudget.tensorDen input:ℝ)*(EndpointModel.strain test:ℝ)))/
        (4*(input.duration.denominator.val:ℝ)*151200*(CellBudget.tensorDen input:ℝ)*(Budgets.q48:ℝ)^2)) from
    Budgets.post_integral_clamp _ _ _ _ _ hk hd]
  have ai : Integrable (signedAction (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (testField input test))
      (cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input)) :=
    (PhysicalIntegrals.action_continuous input valid test).continuousOn.integrableOn_compact isCompact_Icc
  unfold TimeClamp.rawLower TimeClamp.minorant
  rw [integral_sub (ai.const_mul 2)
    (PhysicalIntegrals.energy_integrable input test),integral_const_mul,
    PhysicalIntegrals.action_integral input valid test,PhysicalIntegrals.energy_integral input valid test]
  congr 1
  simp only [CellPhysical.duration,Meaning.ratioValue,Rat.cast_div,Rat.cast_natCast]
  field_simp [hd',hk',hh]
  ring

theorem actual_young_adapters (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    (Denotation.value out.lower:ℝ)/2=TimeClamp.postIntegralLowerBudget (CellPhysical.initialCoefficients input)
      (CellPhysical.startTime input) (CellPhysical.duration input) (testField input test) ∧
    (Denotation.value out.upper:ℝ)/2=upperBudget (CellPhysical.initialCoefficients input)
      (CellPhysical.startTime input) (CellPhysical.duration input) (pressure input) := by
  rw [actual_lower input base test out base_actual witness_actual,actual_upper input base test out base_actual witness_actual]
  constructor
  · rfl
  · unfold upperBudget
    ring

theorem actual_lower_le_pointwise (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    (Denotation.value out.lower:ℝ)/2≤lowerBudget (CellPhysical.initialCoefficients input)
      (CellPhysical.startTime input) (CellPhysical.duration input) (testField input test) := by
  have valid:=BaseCall.valid_input input base base_actual
  rw [(actual_young_adapters input base test out base_actual witness_actual).1]
  exact TimeClamp.post_integral_clamp_le_pointwise _ _ _ (testField input test)
    (ae_of_all _ (compatible input test)) (PhysicalIntegrals.action_continuous input valid test).aestronglyMeasurable
    (PhysicalIntegrals.energy_integrable input test)

theorem actual_paired_bounds (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    (Denotation.value out.lower:ℝ)/2≤dualBudget (CellPhysical.initialCoefficients input)
      (CellPhysical.startTime input) (CellPhysical.duration input) ∧
    dualBudget (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (CellPhysical.duration input)≤
      (Denotation.value out.upper:ℝ)/2 := by
  have valid:=BaseCall.valid_input input base base_actual
  obtain ⟨lower,upper⟩:=actual_young_adapters input base test out base_actual witness_actual
  rw [lower,upper]
  exact TimeClamp.post_integral_paired_budgets _ _ _ (pressure input) (testField input test)
    (ae_of_all _ (compatible input test)) (PhysicalIntegrals.action_continuous input valid test).aestronglyMeasurable
    (PhysicalIntegrals.energy_integrable input test)
    (FreeSurfaceTensorWorkDualHistory.original_dualIntegrand_aestronglyMeasurable _ _ _)
    (PhysicalIntegrals.upper_integrable input valid)

end
end Navier.CompleteWorkWitness.EndpointPhysical
