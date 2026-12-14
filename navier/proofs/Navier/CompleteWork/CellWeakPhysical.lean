import Navier.CompleteWork.CellPhysical
import Navier.Semantics.FreeSurfaceWeakTimeWork

/-! The actual source budget on the original weak energy-time interface.
Weak fields retain independent derivatives and intrinsic traces; no continuous
jet history or caller-supplied work budget is required. -/
namespace Navier.CompleteWork.CellWeakPhysical

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Set MeasureTheory Navier.Semantics FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace
open CellPhysical
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem actual_majorant_integral (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    (∫ t in Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),
      FreeSurfaceTriadMoments.squaredWorkMajorant (coefficients (initialCoefficients input) (startTime input) t)
        (rate (initialCoefficients input)))=(Meaning.returnedBudgetValue out:ℝ) := by
  rw [actual_end_time input out actual,actual_budget_real input out actual]
  exact FreeSurfaceWeakTimeWork.actual_majorant_integral (initialCoefficients input) (startTime input)
    (duration input) (actual_duration_positive input out actual).le

theorem actual_weak_work_bound (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (w : ℝ → WeakField)
    (bottom : ∀ᵐ t ∂FreeSurfaceWeakTimeWork.cellMeasure (startTime input) (duration input),HasIntrinsicZeroBottom (w t))
    (work_measurable : AEStronglyMeasurable
      (FreeSurfaceWeakTimeWork.workAction (initialCoefficients input) (startTime input) w)
      (FreeSurfaceWeakTimeWork.cellMeasure (startTime input) (duration input)))
    (strain_integrable : Integrable (fun t => FreeSurfaceWeakTimeWork.strainEnergy (w t))
      (FreeSurfaceWeakTimeWork.cellMeasure (startTime input) (duration input))) :
    (∫ t in Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),
      FreeSurfaceWeakTimeWork.workAction (initialCoefficients input) (startTime input) w t)^2 ≤
      (Meaning.returnedBudgetValue out:ℝ)*(∫ t in Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),
        FreeSurfaceWeakTimeWork.strainEnergy (w t)) := by
  rw [actual_end_time input out actual,actual_budget_real input out actual]
  exact FreeSurfaceWeakTimeWork.nonlinear_euler_work_bound (initialCoefficients input) (startTime input)
    (duration input) (actual_duration_positive input out actual).le w bottom work_measurable strain_integrable

theorem actual_compatible_weak_work_bound (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂FreeSurfaceWeakTimeWork.cellMeasure (startTime input) (duration input),
      w t∈CompatibleWeakFields)
    (work_measurable : AEStronglyMeasurable
      (FreeSurfaceWeakTimeWork.workAction (initialCoefficients input) (startTime input) w)
      (FreeSurfaceWeakTimeWork.cellMeasure (startTime input) (duration input)))
    (strain_integrable : Integrable (fun t => FreeSurfaceWeakTimeWork.strainEnergy (w t))
      (FreeSurfaceWeakTimeWork.cellMeasure (startTime input) (duration input))) :
    (∫ t in Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),
      FreeSurfaceWeakTimeWork.workAction (initialCoefficients input) (startTime input) w t)^2 ≤
      (Meaning.returnedBudgetValue out:ℝ)*(∫ t in Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),
        FreeSurfaceWeakTimeWork.strainEnergy (w t)) := by
  apply actual_weak_work_bound input out actual w _ work_measurable strain_integrable
  filter_upwards [compatible] with t ht
  exact ht.1

end
end Navier.CompleteWork.CellWeakPhysical
