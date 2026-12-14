import Navier.FreeSurfaceResponseResidualSource.OwnerInvariant
import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFinish

/-! The public producer history starts at the actual initialized owner and
extends only by actual public advance returns. Successful finish extracts its
six-visit ledger internally and identifies the returned rational readouts. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseResidualSource.OwnerHistory

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger
abbrev Receipt := TraversalContext.Receipt
abbrev Budget := free_surface.response.Budget

noncomputable section

inductive History (receipt : Receipt) : ResidualAssessment → Prop where
  | initial : History receipt (Initialization.initial receipt)
  | advance {self : ResidualAssessment} (previous : History receipt self)
      (quota : Usize) (budget : Budget) {status : CancellationTrace.Status}
      {after : ResidualAssessment} {next : Budget}
      (called : ResidualAssessment.advance self quota budget = ok (status, after, next)) : History receipt after

theorem begin_history (receipt : Receipt) (self : ResidualAssessment) (called : begin receipt = ok self) :
    History receipt self := by
  rw [Initialization.begin_call] at called
  cases called
  exact History.initial

theorem public_advance (self : ResidualAssessment) (quota : Usize) (budget : Budget)
    (returned : CancellationTrace.PublicReturned) (prior : OwnerInvariant.StateInv self.receipt self.state)
    (called : ResidualAssessment.advance self quota budget = ok returned) :
    OwnerInvariant.StateInv self.receipt returned.2.1.state ∧ returned.2.1.receipt = self.receipt ∧
      returned.2.2.remaining.val ≤ budget.remaining.val ∧ returned.2.2.cancellation = budget.cancellation ∧
      ∃ events steps, CancellationTrace.PublicRun self quota budget events steps returned ∧
        steps ≤ quota.val ∧ events.length ≤ quota.val := by
  obtain ⟨events, steps, run⟩ := CancellationTrace.public_advance_trace self quota budget returned called
  obtain ⟨valid, receipt, below, frame, step_bound, event_bound⟩ :=
    CancellationTrace.public_run_preserves self (OwnerInvariant.StateInv self.receipt)
      (OwnerInvariant.stepPreserves self.receipt) (OwnerInvariant.latchClosed self.receipt)
      quota budget events steps returned run prior
  exact ⟨valid, receipt, below, frame, events, steps, run, step_bound, event_bound⟩

theorem invariant (receipt : Receipt) (self : ResidualAssessment) (history : History receipt self) :
    self.receipt = receipt ∧ OwnerInvariant.StateInv receipt self.state := by
  induction history with
  | initial => exact ⟨rfl, OwnerInvariant.initial receipt⟩
  | @advance self previous quota budget status after next called inherited =>
    have current : OwnerInvariant.StateInv self.receipt self.state := by
      simpa only [inherited.1] using inherited.2
    obtain ⟨valid, same, _, _, _⟩ := public_advance self quota budget (status, after, next) current called
    exact ⟨same.trans inherited.1, by simpa only [inherited.1] using valid⟩

structure Finished {receipt : Receipt} (setup : SetupWitness receipt) (visits : Visits setup 6)
    (owner : ResidualAssessment) (charge : SquaredResidualCharge) : Prop where
  complete : ChargeTraversal.Complete visits owner.state
  receipt : charge.receipt = receipt
  denominator : charge.denominator = setup.denominator
  positive : 0 < denote charge.denominator
  components : ∀ channel : Fin 3, (denote (Readouts.component charge channel) : ℤ) = visits.total channel
  total : (denote charge.total : ℤ) = ChargeTraversal.ledgerTotal visits
  component_ratios : ∀ channel : Fin 3,
    Readouts.componentQ charge channel = (visits.total channel : ℚ) / (denote setup.denominator : ℚ)
  total_ratio : Readouts.totalQ charge = (ChargeTraversal.ledgerTotal visits : ℚ) / (denote setup.denominator : ℚ)

theorem finish_successful (receipt : Receipt) (self : ResidualAssessment) (charge : SquaredResidualCharge)
    (history : History receipt self) (called : ResidualAssessment.finish self = ok (.Complete charge)) :
    ∃ setup : SetupWitness receipt, ∃ visits : Visits setup 6, Finished setup visits self charge := by
  obtain ⟨same_receipt, valid⟩ := invariant receipt self history
  obtain ⟨unlatched, stage, stored, charge_receipt, charge_components, charge_total, _⟩ :=
    OwnerInvariantFinish.successful self charge called
  obtain ⟨setup, visits, complete⟩ := OwnerInvariant.completed receipt self.state valid unlatched stage
  obtain ⟨positive, installed, original, positive_value⟩ := complete.denominator
  have denominator_same : charge.denominator = positive := Option.some.inj (stored.symm.trans installed)
  have denominator : charge.denominator = setup.denominator := denominator_same.trans original
  have components : ∀ channel : Fin 3, (denote (Readouts.component charge channel) : ℤ) = visits.total channel := by
    intro channel
    rw [charge_components]
    have sign := ScaleAssembly.canonical_nonnegative_sign _
      (complete.accumulator.canonical (channelWord channel) channel.isLt)
      (complete.accumulator.nonnegative (channelWord channel) channel.isLt)
    have unsigned : SignedArithmetic.denote (ScaleAssembly.charge self.state.workspace (channelWord channel) channel.isLt) =
        (denote (ScaleAssembly.charge self.state.workspace (channelWord channel) channel.isLt).magnitude : ℤ) := by
      unfold SignedArithmetic.denote
      rw [sign]
      rfl
    rw [← unsigned]
    exact complete.accumulator.sums channel
  have total : (denote charge.total : ℤ) = ChargeTraversal.ledgerTotal visits := by
    rw [charge_total]
    exact complete.total
  refine ⟨setup, visits, complete, charge_receipt.trans same_receipt, denominator, ?_, components, total, ?_, ?_⟩
  · rw [denominator_same]
    exact positive_value
  · intro channel
    unfold Readouts.componentQ
    rw [denominator]
    have cast : (denote (Readouts.component charge channel) : ℚ) = (visits.total channel : ℚ) := by
      exact_mod_cast components channel
    rw [cast]
  · unfold Readouts.totalQ
    rw [denominator]
    have cast : (denote charge.total : ℚ) = (ChargeTraversal.ledgerTotal visits : ℚ) := by exact_mod_cast total
    rw [cast]

theorem finished_total_readout {receipt : Receipt} {setup : SetupWitness receipt} {visits : Visits setup 6}
    {self : ResidualAssessment} {charge : SquaredResidualCharge} (finished : Finished setup visits self charge) :
    (SquaredResidualCharge.impl.total charge >>= fun ratio => ok (Readouts.ratioQ ratio)) =
      ok ((ChargeTraversal.ledgerTotal visits : ℚ) / (denote setup.denominator : ℚ)) := by
  rw [Readouts.total_rational, finished.total_ratio]

end
end Navier.FreeSurfaceResponseResidualSource.OwnerHistory
