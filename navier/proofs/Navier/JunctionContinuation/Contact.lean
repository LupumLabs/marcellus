import Navier.FirstGateTransferSource.AffineFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! First contacts under a common scalar motion. -/

namespace Navier.JunctionContinuation

open Set
open Navier.FirstGateTransferSource (AffineFlow)
open Navier.FirstGateTransferSource.AffineFlow (directed)

noncomputable section

/-- Matching slopes, entrance rates and target offsets give a common directional error. -/
theorem same_error_of_same_motion {a b : AffineFlow} {startA startB targetA targetB : ℝ}
    (slope : a.slope = b.slope) (rate : a.rate startA = b.rate startB)
    (offset : targetA - startA = targetB - startB) (direction : Bool) :
    a.error startA targetA direction = b.error startB targetB direction := by
  funext t
  simp only [AffineFlow.error, AffineFlow.evolve_eq_phi, slope, rate]
  congr 1
  linarith

/-- A time identified by shared affine data is the same contact even in wide root brackets. -/
theorem same_first_contact_of_same_motion {a b : AffineFlow}
    {startA startB targetA targetB timeA timeB : ℝ} {direction : Bool}
    (slope : a.slope = b.slope) (rate : a.rate startA = b.rate startB)
    (offset : targetA - startA = targetB - startB)
    (contactA : a.FirstContact startA targetA direction timeA)
    (contactB : b.FirstContact startB targetB direction timeB) :
    timeA = timeB := by
  have error := same_error_of_same_motion slope rate offset direction
  apply AffineFlow.firstContact_unique contactA
  refine ⟨contactB.time_nonneg, ?_, ?_, ?_⟩
  · simpa only [error] using contactB.at_target
  · simpa only [rate] using contactB.enters_at_zero
  · simpa only [error] using contactB.before_target

/-- A strictly directed mode with the given exact endpoint has its first contact there. -/
theorem first_contact_of_positive_rate {flow : AffineFlow} {start target t : ℝ}
    {direction : Bool} (time : 0 < t) (rate : 0 < directed direction (flow.rate start))
    (endpoint : flow.evolve start t = target) :
    flow.FirstContact start target direction t := by
  have atTarget := (flow.error_eq_zero_iff start target direction t).2 endpoint
  refine ⟨time.le, atTarget, fun _ => rate.le, ?_⟩
  intro s before
  rw [← atTarget]
  exact (AffineFlow.strictMono_error_of_rate_pos rate) before.2

/-- Even identical positive-width dyadic windows can contain two distinct first contacts. -/
theorem identical_windows_can_contain_distinct_first_contacts :
    ∃ a b : AffineFlow,
      a.FirstContact 0 1 true (1 / 2) ∧
      b.FirstContact 0 1 true (3 / 4) ∧
      (1 / 4 : ℝ) < 1 ∧
      (1 / 2 : ℝ) ∈ Icc (1 / 4) 1 ∧ (3 / 4 : ℝ) ∈ Icc (1 / 4) 1 ∧
      (1 / 2 : ℝ) ≠ 3 / 4 := by
  refine ⟨⟨2, 0⟩, ⟨4 / 3, 0⟩, ?_, ?_, ?_⟩
  · apply first_contact_of_positive_rate <;>
      norm_num [AffineFlow.evolve, AffineFlow.rate, directed]
  · apply first_contact_of_positive_rate <;>
      norm_num [AffineFlow.evolve, AffineFlow.rate, directed]
  · norm_num [mem_Icc]

end

end Navier.JunctionContinuation
