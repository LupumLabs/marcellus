import Navier.CompleteWork.CellCorrectness

/-! The optional witnesses require an actual accepting base call. This keeps
raw integer accounting at canonical zero and the exact immutable input; a
merely rationally equivalent or forged WorkCell is insufficient. -/
namespace Navier.CompleteWorkWitness.BaseCall
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem output_shape (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base)) :
    ∃ endTime,CellOutput.ValidInput input ∧ base=CellOutput.ofInput input endTime := by
  obtain ⟨valid,endTime,end_call⟩:=CellPrefix.success_prefix input base actual
  have computed:=CellForward.check_of_valid_clock input valid endTime end_call
  have same:=actual.symm.trans computed
  injection same with inner
  injection inner with output_same
  exact ⟨endTime,valid,output_same⟩

theorem raw_budget_numerator (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base)) :
    base.budget.numerator=encodeNat (CellBudget.numerator input) := by
  obtain ⟨endTime,_,same⟩:=output_shape input base actual
  rw [same]
  rfl

theorem valid_input (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base)) : CellOutput.ValidInput input :=
  (output_shape input base actual).choose_spec.1

theorem raw_budget_numerator_value (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base)) :
    Kernel.natValue base.budget.numerator=CellBudget.numerator input := by
  rw [raw_budget_numerator input base actual]
  exact encodeNat_value _ (CellSourceLeaves.below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide))

end
end Navier.CompleteWorkWitness.BaseCall
