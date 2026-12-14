import Navier.CompleteWork.CellRegressions
import Navier.CompleteWork.CellPairedPhysical

/-! The six actual emitted public WorkCell calls and their checked observations.
The result equations unfold the generated calls themselves. No handwritten
getter model, alternate input identity, normalized replacement or new checker
is introduced. The runtime budget keeps its original strict tolerance meaning. -/
namespace Navier.CompleteWork.CellAccessors

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem input_call (out : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.input out=ok out.input := by rfl

theorem end_time_call (out : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.end_time out=ok out.end_time := by rfl

theorem rate_call (out : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.rate out=ok out.rate := by rfl

theorem endpoint_call (out : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.endpoint out=ok out.endpoint := by rfl

theorem budget_call (out : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.budget out=ok out.budget := by rfl

theorem accuracy_call (out : free_surface.complete_work.WorkCell) :
    free_surface.complete_work.WorkCell.impl.accuracy out=ok out.accuracy := by rfl

/-- Decode the actual returned WorkBudget using the existing limb meaning. -/
def budgetValue (budget : free_surface.complete_work.WorkBudget) : ℚ :=
  (Kernel.natValue budget.numerator:ℚ)/(Kernel.natValue budget.denominator:ℚ)

theorem actual_input_call (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    free_surface.complete_work.WorkCell.impl.input out=ok input := by
  rw [input_call,CellCorrectness.accepted_input_exact input out actual]

theorem end_time_observed (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (observed : free_surface.complete_work.RawRatio)
    (call : free_surface.complete_work.WorkCell.impl.end_time out=ok observed) :
    0<observed.denominator.val ∧ Meaning.ratioValue observed=
      Meaning.ratioValue input.start_time+Meaning.ratioValue input.duration := by
  rw [end_time_call] at call
  injection call with same
  subst observed
  have meaning := CellCorrectness.check_triad_cell_denotation input out actual
  exact ⟨meaning.end_den_positive,meaning.end_value⟩

theorem rate_observed (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (observed : Array free_surface.complete_work.SignedRational 3#usize)
    (call : free_surface.complete_work.WorkCell.impl.rate out=ok observed) (i : Fin 3) :
    Meaning.returnedSignedValue (Meaning.arrayThree observed i)=
      Navier.Semantics.FreeSurfaceTriadRational.rate (Meaning.initial input) i := by
  rw [rate_call] at call
  injection call with same
  subst observed
  exact (CellCorrectness.check_triad_cell_denotation input out actual).rate_value i

theorem endpoint_observed (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (observed : Array free_surface.complete_work.SignedRational 3#usize)
    (call : free_surface.complete_work.WorkCell.impl.endpoint out=ok observed) (i : Fin 3) :
    Meaning.returnedSignedValue (Meaning.arrayThree observed i)=Meaning.initial input i+
      Meaning.ratioValue input.duration*Navier.Semantics.FreeSurfaceTriadRational.rate (Meaning.initial input) i := by
  rw [endpoint_call] at call
  injection call with same
  subst observed
  exact (CellCorrectness.check_triad_cell_denotation input out actual).endpoint_value i

theorem budget_observed (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (observed : free_surface.complete_work.WorkBudget)
    (call : free_surface.complete_work.WorkCell.impl.budget out=ok observed) :
    0<Kernel.natValue observed.denominator ∧ budgetValue observed=
      Navier.Semantics.FreeSurfaceTriadRational.cellBudget (Meaning.initial input)
        (Navier.Semantics.FreeSurfaceTriadRational.rate (Meaning.initial input))
        (Meaning.ratioValue input.duration) := by
  rw [budget_call] at call
  injection call with same
  subst observed
  have meaning := CellCorrectness.check_triad_cell_denotation input out actual
  exact ⟨meaning.budget_den_positive,meaning.budget_value⟩

theorem accuracy_observed (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (budget : free_surface.complete_work.WorkBudget) (accuracy : free_surface.complete_work.WorkAccuracy)
    (budgetCall : free_surface.complete_work.WorkCell.impl.budget out=ok budget)
    (accuracyCall : free_surface.complete_work.WorkCell.impl.accuracy out=ok accuracy) :
    accuracy=if budgetValue budget<Meaning.ratioValue input.work_tolerance
      then .BelowTolerance else .Inconclusive := by
  rw [budget_call] at budgetCall
  rw [accuracy_call] at accuracyCall
  injection budgetCall with budgetSame
  injection accuracyCall with accuracySame
  subst budget
  subst accuracy
  exact (CellCorrectness.check_triad_cell_denotation input out actual).accuracy

theorem budget_physical_observed (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (observed : free_surface.complete_work.WorkBudget)
    (call : free_surface.complete_work.WorkCell.impl.budget out=ok observed) :
    (budgetValue observed:ℝ)=Navier.Semantics.FreeSurfaceTriadPolynomial.cellBudget
      (CellPhysical.initialCoefficients input) (Navier.Semantics.FreeSurfaceTriadAlgebra.rate
        (CellPhysical.initialCoefficients input)) (CellPhysical.duration input) := by
  rw [budget_call] at call
  injection call with same
  subst observed
  exact CellPhysical.actual_budget_real input out actual

theorem clock_physical_observed (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (observed : free_surface.complete_work.RawRatio)
    (call : free_surface.complete_work.WorkCell.impl.end_time out=ok observed) :
    (Meaning.ratioValue observed:ℝ)=CellPhysical.startTime input+CellPhysical.duration input := by
  rw [end_time_call] at call
  injection call with same
  subst observed
  exact CellPhysical.actual_end_time input out actual

/-- The successful nonzero fixture exercises all six actual source-returned observations. -/
theorem actual_nonzero_public_observations :
    ∃ out budget,free_surface.complete_work.check_triad_cell
        (CellRegressions.fixture ⟨96#u64,10000#u64⟩)=ok (.Ok out) ∧
      free_surface.complete_work.WorkCell.impl.input out=ok (CellRegressions.fixture ⟨96#u64,10000#u64⟩) ∧
      free_surface.complete_work.WorkCell.impl.end_time out=ok ⟨73#u64,30#u64⟩ ∧
      free_surface.complete_work.WorkCell.impl.rate out=ok out.rate ∧
      free_surface.complete_work.WorkCell.impl.endpoint out=ok out.endpoint ∧
      free_surface.complete_work.WorkCell.impl.budget out=ok budget ∧
      budgetValue budget=(1088555910938063/113400000000000000:ℚ) ∧
      free_surface.complete_work.WorkCell.impl.accuracy out=ok .BelowTolerance := by
  obtain ⟨out,actual,_,_,endSame,accuracySame⟩ := CellRegressions.actual_nonzero_success
  refine ⟨out,out.budget,actual,actual_input_call _ out actual,?_,rate_call out,endpoint_call out,budget_call out,
    CellRegressions.actual_nonzero_budget _ out actual,?_⟩
  · rw [end_time_call,endSame]
  · rw [accuracy_call,accuracySame]

/-- Negative zero and unreduced raw input survive the public call, while budget zero is canonical. -/
theorem actual_zero_public_observations :
    ∃ out budget,free_surface.complete_work.check_triad_cell CellRegressions.zeroFixture=ok (.Ok out) ∧
      free_surface.complete_work.WorkCell.impl.input out=ok CellRegressions.zeroFixture ∧
      free_surface.complete_work.WorkCell.impl.end_time out=ok ⟨1#u64,2#u64⟩ ∧
      free_surface.complete_work.WorkCell.impl.budget out=ok budget ∧ budgetValue budget=0 ∧
      Kernel.natValue budget.denominator=1 ∧
      free_surface.complete_work.WorkCell.impl.accuracy out=ok .Inconclusive := by
  obtain ⟨out,actual,_,endSame,budgetZero,denOne,accuracySame⟩ :=
    CellRegressions.actual_negative_zero_success_preserves_raw_input
  refine ⟨out,out.budget,actual,actual_input_call _ out actual,?_,budget_call out,budgetZero,denOne,?_⟩
  · rw [end_time_call,endSame]
  · rw [accuracy_call,accuracySame]

theorem actual_equal_tolerance_public_observation :
    ∃ out,free_surface.complete_work.check_triad_cell (CellRegressions.fixture
        ⟨1088555910938063#u64,113400000000000000#u64⟩)=ok (.Ok out) ∧
      free_surface.complete_work.WorkCell.impl.accuracy out=ok .Inconclusive := by
  obtain ⟨out,actual,same⟩ := CellRegressions.actual_equal_tolerance_inconclusive
  exact ⟨out,actual,by rw [accuracy_call,same]⟩

end
end Navier.CompleteWork.CellAccessors
