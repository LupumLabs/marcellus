import Max.Arithmetic.DirectedRedistributionSchedule
import Mathlib.Algebra.BigOperators.Fin

/-! Exact controls for compressed schedules and explicit word length. -/

namespace Max.DirectedRedistribution.ScheduleControls


private def unit : Network (Fin 2) where
  amount i j := if i = j then 0 else 1
  loopless i := if_pos (Eq.refl i)

private def zero : Fin 2 → ℕ := fun _ => 0
private def one : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0

private def thereAndBack : Schedule (Fin 2) := .append (.fire 0) (.fire 1)

theorem zeroRepeat : unit.checkReservedSchedule zero zero zero (.repeat 0 thereAndBack) = true ∧
    (unit.scheduleSummary (.repeat 0 thereAndBack)).length = 0 ∧
    (∀ i, (unit.scheduleSummary (.repeat 0 thereAndBack)).atVertex i = ⟨0, 0⟩) := by
  decide +kernel

theorem rejectsUnderflowDespiteZeroDisplacement :
    unit.checkReservedSchedule zero zero zero (.repeat 17 thereAndBack) = false := by
  decide +kernel

theorem maySpendReserveAndRefundExactly :
    unit.run (Network.inventory zero one) [0] 0 = 0 ∧
    unit.checkReservedSchedule zero zero one thereAndBack = true := by
  decide +kernel

theorem sameTotalWrongRefundIsRejected :
    unit.checkReservedSchedule zero zero one (.fire 0) = false := by decide +kernel

private def big : ℕ := 2 ^ 80
private def largeWord : Schedule (Fin 2) := .repeat big (.fire 0)
private def source : Fin 2 → ℕ := fun i => if i = 0 then big else 0
private def target : Fin 2 → ℕ := fun i => if i = 1 then big else 0

theorem compactPowerOfTwo :
    unit.checkReservedSchedule source target zero largeWord = true ∧
    (unit.scheduleSummary largeWord).length = big ∧
    (unit.scheduleSummary largeWord).atVertex 0 = ⟨-(big : ℤ), -(big : ℤ)⟩ ∧
    (unit.scheduleSummary largeWord).atVertex 1 = ⟨(big : ℤ), 0⟩ := by
  decide +kernel


private theorem unitWordBound (word : List (Fin 2)) :
    -(word.length : ℤ) ≤ Schedule.wordDisplacement (fun v => unit.displacement v 0) word := by
  have hstep : ∀ v : Fin 2, (-1 : ℤ) ≤ unit.displacement v 0 := by decide +kernel
  induction word with
  | nil => simp [Schedule.wordDisplacement]
  | cons v word ih =>
    have hv := hstep v
    simp only [List.length_cons, Int.natCast_succ, Schedule.wordDisplacement]
    omega

/-- The first coordinate can lose at most one chip per expanded firing. -/
theorem unitTransferLength_lower (n : ℕ) (word : List (Fin 2))
    (h : unit.run (fun i => if i = 0 then (n : ℤ) else 0) word =
      fun i => if i = 1 then (n : ℤ) else 0) : n ≤ word.length := by
  have h₀ := congrFun h 0
  rw [unit.run_apply_eq_wordDisplacement] at h₀
  have hend : (n : ℤ) + Schedule.wordDisplacement (fun v => unit.displacement v 0) word = 0 := by
    simpa using h₀
  have hlength := unitWordBound word
  omega



end Max.DirectedRedistribution.ScheduleControls
