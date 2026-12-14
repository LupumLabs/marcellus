import Navier.CompleteWork.CellForward
import Navier.CompleteWork.CellPrefix
import Navier.CompleteWork.CellDenotation

/-! Generic denotation of every actual accepting call. No fixture majorant,
caller-supplied budget, physical trajectory or work test is a premise. -/
namespace Navier.CompleteWork.CellCorrectness

open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem check_triad_cell_denotation (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    Meaning.Denotation input out := by
  obtain ⟨valid,endTime,end_call⟩ := CellPrefix.success_prefix input out actual
  have computed := CellForward.check_of_valid_clock input valid endTime end_call
  have same := actual.symm.trans computed
  injection same with inner
  injection inner with output_same
  rw [output_same]
  exact CellDenotation.ofInput_denotation input valid endTime end_call

theorem success_iff_valid_clock (input : free_surface.complete_work.TriadCellInput) :
    (∃ out,free_surface.complete_work.check_triad_cell input=ok (.Ok out)) ↔
      CellOutput.ValidInput input ∧ InitialLeaves.ClockFits
        (InitialLeaves.normalizedRatio input.start_time) input.duration := by
  constructor
  · rintro ⟨out,actual⟩
    obtain ⟨valid,endTime,end_call⟩ := CellPrefix.success_prefix input out actual
    have clock := InitialLeaves.absolute_end_spec (InitialLeaves.normalizedRatio input.start_time) input.duration
    rw [end_call,spec_ok] at clock
    exact ⟨valid,clock.2.2⟩
  · rintro ⟨valid,fits⟩
    obtain ⟨endTime,end_call,_,_⟩ := InitialLeaves.absolute_end_checked
      (InitialLeaves.normalizedRatio input.start_time) input.duration fits
    exact ⟨CellOutput.ofInput input endTime,CellForward.check_of_valid_clock input valid endTime end_call⟩

theorem below_tolerance_iff (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    out.accuracy=.BelowTolerance ↔ Meaning.returnedBudgetValue out<Meaning.ratioValue input.work_tolerance := by
  rw [(check_triad_cell_denotation input out actual).accuracy]
  split <;> simp_all

theorem equality_is_inconclusive (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (equal : Meaning.returnedBudgetValue out=Meaning.ratioValue input.work_tolerance) :
    out.accuracy=.Inconclusive := by
  rw [(check_triad_cell_denotation input out actual).accuracy,equal]
  simp only [lt_self_iff_false,if_false]

theorem accepted_input_exact (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) : out.input=input :=
  (check_triad_cell_denotation input out actual).input_same

end
end Navier.CompleteWork.CellCorrectness
