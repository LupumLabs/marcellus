import Navier.Verification.GuardedRunExecution.Loop

/-! Lift the complete generated loop result through the actual `run_admitted`
wrapper, including its represented callback applied to its actual outcome. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def runFrame (self : GuardedRun) (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (guards : CellGuardBudget) : Frame :=
  { back := fun state remaining radius elapsed ordinal packet =>
      (state, remaining, radius, elapsed, ordinal, packet),
    polygon, capture, guards, pending := self.pending, fuel := self.fuel, instruction := 0#usize }

abbrev WrapperFields := GuardedRunOutcome × (GuardedRunOutcome → GuardedRun) ×
  PolygonBudget × PolygonCaptureBudget × CellGuardBudget

def OutcomeLedger (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) (totals : Totals) : GuardedRunOutcome → Prop
  | .Ready prepared fuel => ReadyLedger staged manifest request issued prepared fuel totals
  | .Pending run _ => ChargedHistory staged manifest request issued run.pending run.fuel totals
  | .Refused run _ => ChargedHistory staged manifest request issued run.pending run.fuel totals

def outcomeFuel : GuardedRunOutcome → Fuel
  | .Ready _ fuel => fuel
  | .Pending run _ => run.fuel
  | .Refused run _ => run.fuel

def OutcomeReadyEvidence (staged : StagedEpisodeDelay) (manifest : Manifest) : GuardedRunOutcome → Prop
  | .Ready prepared _ => Nonempty (ReadyEvidence staged manifest prepared)
  | _ => True

def WrapperPost (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (issued : Fuel) (self : GuardedRun) (initial : Budgets) (prior : Totals)
    (returned : WrapperFields) : Prop :=
  let (outcome, back, polygon, capture, guards) := returned
  ∃ totals,
    OutcomeLedger staged manifest request issued totals outcome ∧
    Accounting issued (outcomeFuel outcome) totals manifest ∧
    OutcomeReadyEvidence staged manifest outcome ∧
    WorkBalance initial prior ⟨polygon, capture, guards⟩ totals ∧
    back outcome = self

/-- Direct wrapper reduction is available for a terminal loop result, with no
admission premise for instructions that the generated loop did not reach. -/
theorem run_admitted_from_loop (self : GuardedRun)
    (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (outcome : GuardedRunOutcome)
    (loopBack : GuardedRunOutcome → Retained)
    (actual : runLoop instructions count (runFrame self polygon capture guards) =
      ok (outcome, afterPolygon, afterCapture, afterGuards, loopBack))
    (custody : loopBack outcome = (runFrame self polygon capture guards).retainedCallback) :
    ∃ back,
      GuardedRun.run_admitted self instructions count polygon capture guards =
        ok (outcome, back, afterPolygon, afterCapture, afterGuards) ∧ back outcome = self := by
  simp only [runLoop, runFrame] at actual
  simp only [GuardedRun.run_admitted, actual, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  change loopBack outcome =
    (self.pending.staged.prepared.prepared.state, self.pending.staged.prepared.prepared.remaining,
      self.pending.staged.radius, self.pending.staged.elapsed, self.pending.staged.ordinal,
      self.pending.staged.packet) at custody
  rw [custody]

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- Complete normal totality of the actual generated wrapper, with retained
ledger/accounting at its forward owner and actual work budgets, and restoration
of the represented input value by its callback at its actual returned outcome. -/
theorem run_admitted_total (self : GuardedRun)
    (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (issued : Fuel) (initialTotals : Totals) (count_bounded : count.val ≤ 256)
    (prior : ChargedHistory staged manifest request issued self.pending self.fuel initialTotals)
    (inputs : FuelReachableInputs instructions count (runFrame self polygon capture guards)) :
    ∃ returned,
      GuardedRun.run_admitted self instructions count polygon capture guards = ok returned ∧
      WrapperPost staged manifest request issued self ⟨polygon, capture, guards⟩ initialTotals returned := by
  obtain ⟨returned, actual, post⟩ := loop_total owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced instructions count
    (runFrame self polygon capture guards) issued initialTotals count_bounded prior inputs
  rcases returned with ⟨outcome, afterPolygon, afterCapture, afterGuards, loopBack⟩
  obtain ⟨totals, ledger, counted, ready, custody, balance⟩ := post
  obtain ⟨back, wrapper, restored⟩ := run_admitted_from_loop self instructions count polygon afterPolygon
    capture afterCapture guards afterGuards outcome loopBack actual custody
  cases outcome <;> exact ⟨_, wrapper, totals, ledger, counted, ready, balance, restored⟩

end Produced

end Navier.Verification.GuardedRunExecution
