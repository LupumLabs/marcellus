import Navier.FreeSurfaceResponseResidualSource.TraversalContext

/-! Structural facts about actual emitted step returns. These facts consume an
observed return; they assert neither arithmetic availability nor reachability. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerStepFrame

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
abbrev Receipt := free_surface.response.Receipt
abbrev Status := core.result.Result Unit ResidualTerminal
abbrev Returned := Status × State

private def Framed (before : State) (call : Result Returned) : Prop :=
  ∀ status after, call = ok (status, after) →
    after.terminal = before.terminal ∧ (∀ reason, status = .Err reason → after = before)

private theorem bind_framed {α : Type} (before : State) (input : Result α)
    (next : α → Result Returned) (frame : ∀ value, Framed before (next value)) :
    Framed before (input >>= next) := by
  intro status after called
  obtain ⟨value, _, continued⟩ := TraversalContext.bind_success called
  exact frame value status after continued

private theorem success_framed (before after : State)
    (terminal : after.terminal = before.terminal) : Framed before (ok (.Ok (), after)) := by
  intro status next called
  cases called
  exact ⟨terminal, by intro reason impossible; cases impossible⟩

private theorem refusal_framed (before : State) (reason : ResidualTerminal) :
    Framed before (ok (.Err reason, before)) := by
  intro status next called
  cases called
  exact ⟨rfl, by intro _ _; rfl⟩

private theorem same_framed (before : State) (status : Status) :
    Framed before (ok (status, before)) := by
  intro returned next called
  cases called
  exact ⟨rfl, by intro _ _; rfl⟩

private theorem emitted_frame (receipt : Receipt) (before : State) :
    Framed before (step receipt before) := by
  unfold step
  apply bind_framed
  intro mode
  apply bind_framed
  intro phase
  cases before.stage <;>
    repeat' first
      | exact success_framed before _ rfl
      | exact refusal_framed before _
      | exact same_framed before _
      | (apply bind_framed; intro value; try dsimp! only)
      | split

/-- The source step does not install or clear the public owner's terminal latch. -/
theorem terminal (receipt : Receipt) (before after : State) (status : Status)
    (called : step receipt before = ok (status, after)) :
    after.terminal = before.terminal := (emitted_frame receipt before status after called).1

/-- Every returned source refusal preserves the entire state supplied to step. -/
theorem refused (receipt : Receipt) (before after : State) (reason : ResidualTerminal)
    (called : step receipt before = ok (.Err reason, after)) : after = before :=
  (emitted_frame receipt before (.Err reason) after called).2 reason rfl

theorem terminal_none (receipt : Receipt) (before after : State) (status : Status)
    (unlatched : before.terminal = none) (called : step receipt before = ok (status, after)) :
    after.terminal = none := (terminal receipt before after status called).trans unlatched

end
end Navier.FreeSurfaceResponseResidualSource.OwnerStepFrame
