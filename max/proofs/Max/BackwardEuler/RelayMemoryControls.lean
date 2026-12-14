import Max.BackwardEuler.RelayMemory

/-! # Exact three-by-three relay restart controls -/

namespace Max.RelayMemory.Controls

open Staircase

set_option autoImplicit false

def firstHistory : List ℤ := [3, -3, 2, -1, 1, -1, 0]
def secondHistory : List ℤ := [3, -3, 3, -2, 1, -1, 0]

private def firstState : Staircase 3 3 := fromHistory 3 3 firstHistory
private def secondState : Staircase 3 3 := fromHistory 3 3 secondHistory
private def unitWeights : Fin 3 → Fin 3 → ℕ := fun _ _ => 1

/-- The extrema over both logs, their last two extrema, and their neutral endpoints agree. -/
theorem matching_extrema :
    firstHistory.max? = some 3 ∧ secondHistory.max? = some 3 ∧
    firstHistory.min? = some (-3) ∧ secondHistory.min? = some (-3) ∧
    firstHistory.drop 4 = [1, -1, 0] ∧ secondHistory.drop 4 = [1, -1, 0] := by
  decide +kernel

/-- The common neutral magnetization is four. The next rise to two reads six and seven. -/
theorem neutral_readout_and_next_rise :
    List.ofFn firstState.rowLength = [2, 2, 0] ∧
    List.ofFn secondState.rowLength = [2, 1, 1] ∧
    firstState.magnetization unitWeights = 4 ∧ secondState.magnetization unitWeights = 4 ∧
    (firstState.step 2).magnetization unitWeights = 6 ∧
    (secondState.step 2).magnetization unitWeights = 7 := by
  decide +kernel

/-- The second state is reachable through its own log. Replay of the first log rejects it. -/
theorem reachable_checkpoint_can_fail_history_check :
    (∃ history, fromHistory 3 3 history = secondState) ∧
    matchesHistory firstHistory firstState = true ∧
    matchesHistory firstHistory secondState = false := by
  refine ⟨⟨secondHistory, rfl⟩, ?_, ?_⟩ <;> decide +kernel

/-- Erasing the innermost loop of the first history preserves every continuation state. -/
theorem inner_loop_erasure (future : List ℤ) :
    fromHistory 3 3 (firstHistory ++ future) = fromHistory 3 3 ([3, -3, 2, -1] ++ future) := by
  have same : firstState = fromHistory 3 3 [3, -3, 2, -1] := by
    apply Staircase.ext
    funext i
    revert i
    decide +kernel
  change ((empty 3 3).replay (firstHistory ++ future)) =
    ((empty 3 3).replay ([3, -3, 2, -1] ++ future))
  rw [replay_append, replay_append]
  exact congrArg (fun s : Staircase 3 3 => s.replay future) same

theorem three_by_three_card : Nat.card (Staircase 3 3) = 20 := by
  rw [staircase_card]
  decide +kernel

end Max.RelayMemory.Controls
