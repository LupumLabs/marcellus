import Navier.Verification.GuardedRunExecution.Copy
import Navier.Verification.GuardedRunExecution.Wrapper

/-! Lift the accepted finite loop through the emitted public borrowed-slice entry. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.GuardedRunReplacementTotality (SlabsValid)
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting
open Navier.Verification.EpisodeProducer (StageReturned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- This sufficient admission contract covers every position initial fuel could reach. -/
def SliceFuelReachableInputs (instructions : Slice GuardedRunInstruction) (fuel : Fuel) : Prop :=
  ∀ index slabs, index.val < instructions.val.length → index.val < fuel.remaining.val →
    Slice.index_usize instructions index = ok (.ReplaceAnalysis slabs) → SlabsValid slabs

/-- Public size refusal needs no manifest or numerical admission of the bypassed batch. -/
def PublicRunAdmission (manifest : Manifest) (instructions : Slice GuardedRunInstruction)
    (fuel : Fuel) : Prop :=
  instructions.val.length ≤ 256 →
    manifest.count.val ≤ 64 ∧ SliceFuelReachableInputs instructions fuel

theorem slice_inputs_zero_fuel (instructions : Slice GuardedRunInstruction) (fuel : Fuel)
    (empty : fuel.remaining = 0#usize) : SliceFuelReachableInputs instructions fuel := by
  intro index slabs inside reachable selected
  have zero : fuel.remaining.val = 0 := by rw [empty]; rfl
  omega

theorem fuel_reachable_inputs_of_slice (instructions : Slice GuardedRunInstruction)
    (array : Array GuardedRunInstruction 256#usize) (self : GuardedRun)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (bounded : instructions.val.length ≤ 256)
    (copied : copy_instructions instructions instructions.len = ok array)
    (inputs : SliceFuelReachableInputs instructions self.fuel) :
    FuelReachableInputs array instructions.len (runFrame self polygon capture guards) := by
  intro index slabs lower active reachable selected
  have inside : index.val < instructions.val.length := active
  have credit : index.val < self.fuel.remaining.val := by
    simpa only [runFrame, show (0#usize).val = 0 from rfl, Nat.sub_zero] using reachable
  apply inputs index slabs inside credit
  rw [← copied_index instructions instructions.len array rfl bounded copied index inside]
  exact selected

/-- Apply both represented callbacks only to the actual returned outcome. -/
theorem run_from_admitted (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (array : Array GuardedRunInstruction 256#usize)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (outcome : GuardedRunOutcome)
    (admittedBack : GuardedRunOutcome → GuardedRun)
    (bounded : instructions.val.length ≤ 256)
    (copied : copy_instructions instructions instructions.len = ok array)
    (actual : GuardedRun.run_admitted self array instructions.len polygon capture guards =
      ok (outcome, admittedBack, afterPolygon, afterCapture, afterGuards))
    (custody : admittedBack outcome = self) :
    ∃ back,
      GuardedRun.run self instructions polygon capture guards =
        ok (outcome, back, afterPolygon, afterCapture, afterGuards) ∧ back outcome = self := by
  have small : ¬ instructions.len > MAX_INSTRUCTIONS := by
    simp only [MAX_INSTRUCTIONS]
    scalar_tac
  simp only [GuardedRun.run, small, ↓reduceIte, copied, bind_tc_ok]
  simp only [actual, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [custody]

theorem run_from_loop (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (array : Array GuardedRunInstruction 256#usize)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (guards afterGuards : CellGuardBudget) (outcome : GuardedRunOutcome)
    (loopBack : GuardedRunOutcome → Retained)
    (bounded : instructions.val.length ≤ 256)
    (copied : copy_instructions instructions instructions.len = ok array)
    (actual : runLoop array instructions.len (runFrame self polygon capture guards) =
      ok (outcome, afterPolygon, afterCapture, afterGuards, loopBack))
    (custody : loopBack outcome = (runFrame self polygon capture guards).retainedCallback) :
    ∃ back,
      GuardedRun.run self instructions polygon capture guards =
        ok (outcome, back, afterPolygon, afterCapture, afterGuards) ∧ back outcome = self := by
  obtain ⟨back, admitted, restored⟩ := run_admitted_from_loop self array instructions.len
    polygon afterPolygon capture afterCapture guards afterGuards outcome loopBack actual custody
  exact run_from_admitted self instructions array polygon afterPolygon capture afterCapture
    guards afterGuards outcome back bounded copied admitted restored

/-- Oversized admission returns actual custody and all work budgets before any charged call. -/
theorem run_oversized (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (oversized : 256 < instructions.val.length) :
    ∃ back,
      GuardedRun.run self instructions polygon capture guards =
        ok (.Refused self (.Size instructions.len), back, polygon, capture, guards) ∧
      back (.Refused self (.Size instructions.len)) = self := by
  have large : instructions.len > MAX_INSTRUCTIONS := by
    simp only [MAX_INSTRUCTIONS]
    scalar_tac
  simp only [GuardedRun.run, large, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

section Produced

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner)
variable (manifest : Manifest) (request : DelayRequest) (bounded : manifest.count.val ≤ 64)
variable (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
include bounded produced

/-- Public normal totality retains the existing ledger, work accounting, ready evidence and actual custody. -/
theorem run_total (self : GuardedRun) (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (issued : Fuel) (initialTotals : Totals) (count_bounded : instructions.val.length ≤ 256)
    (prior : ChargedHistory staged manifest request issued self.pending self.fuel initialTotals)
    (inputs : SliceFuelReachableInputs instructions self.fuel) :
    ∃ returned,
      GuardedRun.run self instructions polygon capture guards = ok returned ∧
      WrapperPost staged manifest request issued self ⟨polygon, capture, guards⟩ initialTotals returned := by
  obtain ⟨array, copied, contents⟩ := copy_instructions_total instructions instructions.len rfl count_bounded
  have admittedInputs := fuel_reachable_inputs_of_slice instructions array self polygon capture guards
    count_bounded copied inputs
  obtain ⟨returned, actual, post⟩ := run_admitted_total owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request bounded produced self array instructions.len polygon capture guards
    issued initialTotals count_bounded prior admittedInputs
  rcases returned with ⟨outcome, admittedBack, afterPolygon, afterCapture, afterGuards⟩
  obtain ⟨totals, ledger, counted, ready, balance, custody⟩ := post
  obtain ⟨back, publicRun, restored⟩ := run_from_admitted self instructions array polygon afterPolygon
    capture afterCapture guards afterGuards outcome admittedBack count_bounded copied actual custody
  exact ⟨_, publicRun, totals, ledger, counted, ready, balance, restored⟩

end Produced

end Navier.Verification.GuardedRunExecution
