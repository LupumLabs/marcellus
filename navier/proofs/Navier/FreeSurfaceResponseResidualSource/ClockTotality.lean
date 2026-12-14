import Navier.FreeSurfaceResponseResidualSource.ClockAssembly

/-! The actual recorded-clock arithmetic discharges PreparationStages' explicit
clock-totality premise. No availability premise remains in these owner-step
contracts. Cursor and batch-counter safety remain local StateInv obligations. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ClockTotality

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
abbrev Receipt := free_surface.response.Receipt

theorem step_spec (receipt : Receipt) (state : State)
    (stage : state.stage = .Clocks) (inside : state.index.val < 2)
    (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => PreparationStages.Clocks.StepMeaning receipt state returned ⦄ := by
  exact PreparationStages.Clocks.step_spec receipt state stage inside counter
    (ClockAssembly.clock_total receipt state.index inside)

theorem step_successful (receipt : Receipt) (state next : State)
    (stage : state.stage = .Clocks) (inside : state.index.val < 2)
    (counter : state.completed_batches.val < 18446744073709551615)
    (called : step receipt state = ok (.Ok (), next)) :
    PreparationStages.Clocks.Advanced receipt state next ∧ ∃ defect order,
      clock receipt state.index = ok (.Ok (defect, order)) ∧
      ClockAssembly.Success receipt ⟨state.index.val, inside⟩ defect order := by
  have advanced := PreparationStages.Clocks.step_successful receipt state next stage inside counter called
  obtain ⟨defect, order, clock_call, _, _⟩ := advanced.clock
  have actual := ClockAssembly.clock_spec receipt state.index inside
  rw [clock_call, spec_ok] at actual
  exact ⟨advanced, defect, order, clock_call, actual⟩

theorem step_refused (receipt : Receipt) (state next : State)
    (stage : state.stage = .Clocks) (inside : state.index.val < 2)
    (counter : state.completed_batches.val < 18446744073709551615)
    (refusal : ResidualTerminal) (called : step receipt state = ok (.Err refusal, next)) :
    next = state ∧ refusal = .ArithmeticInvariant .Clocks ∧
      ClockAssembly.Failed receipt ⟨state.index.val, inside⟩ := by
  obtain ⟨same, clock_call⟩ := PreparationStages.Clocks.step_refused receipt state next stage inside counter refusal called
  have actual := ClockAssembly.clock_spec receipt state.index inside
  rw [clock_call, spec_ok] at actual
  exact ⟨same, actual⟩

end
end Navier.FreeSurfaceResponseResidualSource.ClockTotality
