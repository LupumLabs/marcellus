import Navier.CompleteWorkWitness.EndpointPhysical
import Navier.CompleteWork.CellRegressions
import Navier.CompleteWorkWitness.FixtureBridge
import Navier.CompleteWorkWitness.FixtureEdges

/-! Exact, observable optional-call edges. Numeric identities are kernel
checked from the same finite integer model used by the actual producer proof. -/
namespace Navier.CompleteWorkWitness.Regressions
open Aeneas Aeneas.Std Result NavierCompleteWorkSource Navier.CompleteWork
open Navier.CompleteWork.Representation Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

theorem shear_actual_success : ∃ base out,
    free_surface.complete_work.check_triad_cell shearInput=ok (.Ok base) ∧
    free_surface.complete_work.paired_witness.construct_paired_witness base shearTest=ok (.Ok out) ∧
    out.base=base ∧ out.test=shearTest ∧ Denotation.value out.lower=1/144 ∧ Denotation.value out.upper=41/720 ∧
    out.base.budget=base.budget ∧ out.base.accuracy=base.accuracy := by
  have valid : CellOutput.ValidInput shearInput := by
    constructor
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro i; fin_cases i <;> decide +kernel
  let endTime : free_surface.complete_work.RawRatio:=⟨1#u64,8#u64⟩
  have clock : free_surface.complete_work.absolute_end (InitialLeaves.normalizedRatio shearInput.start_time)
      shearInput.duration=ok (.Ok endTime) := by rfl
  have found : ∃ base,free_surface.complete_work.check_triad_cell shearInput=ok (.Ok base) :=
    ⟨CellOutput.ofInput shearInput endTime,CellForward.check_of_valid_clock shearInput valid endTime clock⟩
  obtain ⟨base,base_actual⟩:=found
  let out:=Constructor.output base shearTest
  have witness_actual:=Constructor.construct_of_actual_base shearInput base shearTest base_actual
  have meaning:=Denotation.construct_paired_witness_denotation shearInput base shearTest out base_actual witness_actual
  exact ⟨base,out,base_actual,witness_actual,meaning.base_same,meaning.test_same,
    meaning.lower_value.trans shear_lower_exact,meaning.upper_value.trans shear_upper_exact,
    meaning.raw_budget_same,meaning.tolerance_decision_same⟩

theorem shear_young_halves : (1/144:ℚ)/2=1/288 ∧ (41/720:ℚ)/2=41/1440 := by norm_num


end
end Navier.CompleteWorkWitness.Regressions
