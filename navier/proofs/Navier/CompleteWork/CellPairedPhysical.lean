import Navier.CompleteWork.CellWeakPhysical
import Navier.Semantics.FreeSurfacePairedWorkTime

/-! The actual source's raw integral b² becomes half as large only at the
paired Young-budget interpretation. The runtime budget and strict tolerance
decision retain their original meanings. -/
namespace Navier.CompleteWork.CellPairedPhysical

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.Semantics CellPhysical
set_option autoImplicit false
noncomputable section

theorem actual_zero_pressure_budget (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    FreeSurfacePairedWorkTime.upperBudget (initialCoefficients input) (startTime input)
        (duration input) (fun _ => 0)=(Meaning.returnedBudgetValue out:ℝ)/2 := by
  rw [FreeSurfacePairedWorkTime.zero_pressure_budget _ _ _
    (actual_duration_positive input out actual).le,actual_budget_real input out actual]

theorem actual_returned_interval_zero_pressure_budget (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    FreeSurfacePairedWorkTime.upperBudget (initialCoefficients input) (startTime input)
        ((Meaning.ratioValue out.end_time:ℝ)-startTime input) (fun _ => 0)=
      (Meaning.returnedBudgetValue out:ℝ)/2 := by
  rw [actual_end_time input out actual,add_sub_cancel_left]
  exact actual_zero_pressure_budget input out actual

end
end Navier.CompleteWork.CellPairedPhysical
