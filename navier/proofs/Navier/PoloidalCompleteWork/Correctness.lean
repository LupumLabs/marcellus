import Navier.PoloidalCompleteWork.Checker
import Navier.PoloidalCompleteWork.Getters

/-! Physical and observable frontiers for an actual accepting cell. The rate
is fixed at the original input throughout its absolute affine history. -/
namespace Navier.PoloidalCompleteWork.Correctness
open Aeneas Aeneas.Std Result NavierPoloidalCompleteWorkSource
open Meaning Navier.Semantics
set_option autoImplicit false
noncomputable section

theorem actual_call (input : Meaning.Input) (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Ok out)) :
    Denotation input out := Checker.check_poloidal_cell_denotation input out actual

theorem absolute_interval_positive (input : Meaning.Input) (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Ok out)) :
    ratioValue input.start_time < ratioValue input.start_time+ratioValue input.duration := by
  have sound := actual_call input out actual
  exact lt_add_of_pos_right _ (Model.duration_positive_real input sound.valid)

theorem fixed_original_rate_history (input : Meaning.Input) (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Ok out)) (t : ℝ) (i : Fin 4) :
    physicalHistory input t i=initial input i+
      (t-ratioValue input.start_time)*returnedSignedValue (arrayGet out.rate i) := by
  have sound := actual_call input out actual
  rw [sound.rate_value i]
  rfl

theorem physical_raw_work_certificate (input : Meaning.Input) (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Ok out)) :
    returnedBudgetValue out=
      ∫ t in Set.Icc (ratioValue input.start_time) (ratioValue input.start_time+ratioValue input.duration),physicalMajorant input t ∧
    ∀ (t : ℝ) (w : FreeSurfaceWeakPeriodic.WeakField),
      w∈FreeSurfaceWeakIntrinsicTrace.CompatibleWeakFields →
      (FreeSurfacePoloidalTriadWeak.action (physicalHistory input t)
        (FreeSurfacePoloidalTriadAlgebra.rate (initial input)) w)^2≤
        physicalMajorant input t*FreeSurfacePairedWork.dissipation w := by
  exact ⟨(actual_call input out actual).budget_physical,Model.physical_work_bound input⟩

theorem equality_inconclusive (input : Meaning.Input) (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Ok out))
    (equal : returnedBudgetValue out=ratioValue input.work_tolerance) : out.accuracy=.Inconclusive := by
  have sound := actual_call input out actual
  rw [sound.accuracy,equal]
  simp only [lt_self_iff_false,if_false]

theorem actual_getters (input : Meaning.Input) (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Ok out)) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.input out=ok input ∧
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.end_time out=ok out.end_time ∧
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.rate out=ok out.rate ∧
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.endpoint out=ok out.endpoint ∧
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.budget out=ok out.budget ∧
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.accuracy out=ok out.accuracy ∧
    free_surface.complete_work.poloidal.PoloidalWorkCell.generated_wavevectors out=ok free_surface.complete_work.poloidal.WAVES := by
  have sound := actual_call input out actual
  rw [Getters.input_call,sound.input_same]
  exact ⟨rfl,Getters.end_time_call out,Getters.rate_call out,Getters.endpoint_call out,
    Getters.budget_call out,Getters.accuracy_call out,Getters.generated_wavevectors_call out⟩

end
end Navier.PoloidalCompleteWork.Correctness
