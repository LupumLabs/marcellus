import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantPrepare
import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantWorkspace
import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantMoments
import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantScale
import Navier.FreeSurfaceResponseResidualSource.OwnerStepFrame
import Navier.FreeSurfaceResponseResidualSource.CancellationTrace

/-! Exhaustive preservation of the concrete initialized owner's live invariant.
Actual successful returns supply their counter safety. Refusals preserve the
whole state, and the terminal-latch implication is closed under cancellation. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariant

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger
abbrev Receipt := TraversalContext.Receipt
abbrev CoreInv := OwnerInvariantDefs.CoreInv
abbrev StateInv := OwnerInvariantDefs.StateInv

noncomputable section

theorem core_successful (receipt : Receipt) (before after : State) (invariant : CoreInv receipt before)
    (called : step receipt before = ok (.Ok (), after)) : CoreInv receipt after := by
  cases invariant with
  | admission history => exact OwnerInvariantPrepare.admission_successful receipt _ before after history called
  | clocks setup stage inside visit accumulator seed canonical =>
    exact OwnerInvariantPrepare.clocks_successful setup before after stage inside visit accumulator seed canonical called
  | factors setup visits invariant stage index even =>
    exact OwnerInvariantPrepare.factors_successful setup visits before after invariant stage index even called
  | reconstruction setup visits invariant stage inside =>
    exact OwnerInvariantWorkspace.reconstruction_successful setup visits before after invariant stage inside called
  | residual setup visits base kind invariant stage inside =>
    exact OwnerInvariantWorkspace.residual_successful setup visits base kind before after invariant stage inside called
  | moments setup visits base invariant =>
    exact OwnerInvariantMoments.successful setup visits base before after invariant called
  | scale setup visits entry invariant =>
    exact OwnerInvariantScale.successful setup visits entry before after invariant called
  | combine setup visits accumulator stage =>
    exact OwnerInvariantScale.combine_successful setup visits before after accumulator stage called
  | complete setup visits complete =>
    obtain ⟨_, frame⟩ := OwnerStepFacts.complete_successful receipt before after complete.stage called
    refine OwnerInvariantDefs.CoreInv.complete setup visits ⟨?_, ?_, ?_, ?_⟩
    · rw [frame]
      exact complete.accumulator
    · rw [frame]
      exact complete.stage
    · rw [frame]
      exact complete.total
    · rw [frame]
      exact complete.denominator

theorem step_preserves (receipt : Receipt) (before after : State)
    (status : core.result.Result Unit ResidualTerminal) (invariant : StateInv receipt before)
    (called : step receipt before = ok (status, after)) : StateInv receipt after := by
  intro unlatched
  have prior := invariant ((OwnerStepFrame.terminal receipt before after status called).symm.trans unlatched)
  cases status with
  | Err reason =>
    rw [OwnerStepFrame.refused receipt before after reason called]
    exact prior
  | Ok resultUnit =>
    cases resultUnit
    exact core_successful receipt before after prior called

theorem stepPreserves (receipt : Receipt) : CancellationTrace.StepPreserves receipt (StateInv receipt) := by
  intro before status after invariant called
  exact step_preserves receipt before after status invariant called

theorem latchClosed (receipt : Receipt) : CancellationTrace.LatchClosed (StateInv receipt) :=
  OwnerInvariantDefs.latch_closed receipt

theorem initial (receipt : Receipt) : StateInv receipt (Initialization.initial receipt).state :=
  OwnerInvariantDefs.initial receipt

theorem begin_spec (receipt : Receipt) :
    begin receipt ⦃ assessment => assessment.receipt = receipt ∧ StateInv receipt assessment.state ⦄ := by
  rw [Initialization.begin_call, spec_ok]
  exact ⟨rfl, initial receipt⟩

theorem core_complete (receipt : Receipt) (state : State) (invariant : CoreInv receipt state)
    (stage : state.stage = .Complete) :
    ∃ setup : SetupWitness receipt, ∃ visits : Visits setup 6, ChargeTraversal.Complete visits state := by
  cases invariant with
  | admission history =>
    have guard := (AdmissionPrefix.history_prefix receipt _ state history).stage
    rw [stage] at guard
    split_ifs at guard
  | clocks setup current inside visit accumulator seed canonical => rw [stage] at current; cases current
  | factors setup visits invariant current index even => rw [stage] at current; cases current
  | reconstruction setup visits invariant current inside => rw [stage] at current; cases current
  | residual setup visits base kind invariant current inside =>
    rw [stage] at current
    unfold ResidualPrefix.stage at current
    split_ifs at current
  | moments setup visits base invariant =>
    have current := invariant.invariant.traversal.stage
    rw [stage] at current
    cases current
  | scale setup visits entry invariant =>
    have current := invariant.stage
    rw [stage] at current
    cases current
  | combine setup visits accumulator current => rw [stage] at current; cases current
  | complete setup visits complete => exact ⟨setup, visits, complete⟩

theorem completed (receipt : Receipt) (state : State) (invariant : StateInv receipt state)
    (unlatched : state.terminal = none) (stage : state.stage = .Complete) :
    ∃ setup : SetupWitness receipt, ∃ visits : Visits setup 6, ChargeTraversal.Complete visits state :=
  core_complete receipt state (invariant unlatched) stage

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariant
