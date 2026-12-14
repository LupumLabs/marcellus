import Navier.CompleteWork.CellCorrectness
import Navier.Semantics.FreeSurfaceTriadCellWork

/-! Actual returned work budgets on the existing compatible C1 derivative/trace
closure and its explicit temporal realization. The fixed slab, physical units,
three modes and complete boundary work are unchanged. This is neither a PDE
existence assertion nor an identification with another weak test space. -/
namespace Navier.CompleteWork.CellPhysical

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Set MeasureTheory Navier.Semantics FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def initialCoefficients (input : free_surface.complete_work.TriadCellInput) : Coeff :=
  FreeSurfaceTriadRational.castCoeff (Meaning.initial input)

def startTime (input : free_surface.complete_work.TriadCellInput) : ℝ := Meaning.ratioValue input.start_time
def duration (input : free_surface.complete_work.TriadCellInput) : ℝ := Meaning.ratioValue input.duration

theorem actual_budget_real (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    (Meaning.returnedBudgetValue out:ℝ)=FreeSurfaceTriadPolynomial.cellBudget
      (initialCoefficients input) (rate (initialCoefficients input)) (duration input) := by
  rw [(CellCorrectness.check_triad_cell_denotation input out actual).budget_value,
    FreeSurfaceTriadRational.cellBudget_cast,FreeSurfaceTriadRational.rate_cast]
  rfl

theorem actual_end_time (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    (Meaning.ratioValue out.end_time:ℝ)=startTime input+duration input := by
  unfold startTime duration
  exact_mod_cast (CellCorrectness.check_triad_cell_denotation input out actual).end_value

theorem actual_duration_positive (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) : 0<duration input := by
  have meaning := CellCorrectness.check_triad_cell_denotation input out actual
  unfold duration Meaning.ratioValue
  have positive : (0:ℚ)<(input.duration.numerator.val:ℚ)/(input.duration.denominator.val:ℚ) :=
    div_pos (by exact_mod_cast meaning.duration_positive) (by exact_mod_cast meaning.duration_den_positive)
  exact_mod_cast positive

theorem actual_integrated_work_bound (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out))
    (w : ℝ → Jet) (continuous : Continuous w)
    (compatible : ∀ t∈Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),w t∈CompatibleTestSpace)
    (work_measurable : AEStronglyMeasurable (fun s =>
      physicalWork (coefficients (initialCoefficients input) (startTime input)
        (startTime input+duration input*s)) (rate (initialCoefficients input))
        (w (startTime input+duration input*s))) FreeSurfaceTriadCellWork.timeMeasure) :
    (∫ t in Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),
      physicalWork (coefficients (initialCoefficients input) (startTime input) t)
        (rate (initialCoefficients input)) (w t))^2 ≤
      (Meaning.returnedBudgetValue out:ℝ)*(∫ t in Icc (startTime input) (Meaning.ratioValue out.end_time:ℝ),
        2*period^(-2:ℤ)*‖strainL2 (w t).derivative‖^2) := by
  rw [actual_end_time input out actual] at compatible ⊢
  rw [actual_budget_real input out actual]
  exact FreeSurfaceTriadCellWork.nonlinear_euler_work_bound (initialCoefficients input) (startTime input)
    (duration input) (actual_duration_positive input out actual).le w continuous compatible work_measurable

end
end Navier.CompleteWork.CellPhysical
