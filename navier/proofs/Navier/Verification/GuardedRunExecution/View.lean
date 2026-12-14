import Navier.GuardedRunSource.Funs

/-! A typed view of the emitted fields. `body` only applies the generated body;
there is no replacement dispatcher. Returned callbacks remain represented. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result ControlFlow
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Retained := State × Std.U64 × reference.history.AmountRadius ×
  reference.history.ElapsedTime × Std.U64 × EpisodePacketStatus

abbrev Callback := State → Std.U64 → reference.history.AmountRadius →
  reference.history.ElapsedTime → Std.U64 → EpisodePacketStatus → Retained

abbrev LoopFields := Callback × PolygonBudget × PolygonCaptureBudget × CellGuardBudget ×
  State × Std.U64 × State × Acceptance ×
  reference.transport.periodic.audit.endpoint.EndpointReport ×
  reference.history.AmountRadius × reference.history.ElapsedTime × Std.U64 ×
  EpisodePacketStatus × NextDelayLedger × EpisodeSnapshot × EpisodeSnapshot ×
  Manifest × DelayRequest × PendingPhase × Fuel × Std.Usize

abbrev DoneFields := GuardedRunOutcome × PolygonBudget × PolygonCaptureBudget ×
  CellGuardBudget × (GuardedRunOutcome → Retained)

abbrev StepResult := ControlFlow LoopFields DoneFields

structure Frame where
  back : Callback
  polygon : PolygonBudget
  capture : PolygonCaptureBudget
  guards : CellGuardBudget
  pending : PendingGuardedDelay
  fuel : Fuel
  instruction : Std.Usize

def Frame.encode (frame : Frame) : LoopFields :=
  (frame.back, frame.polygon, frame.capture, frame.guards,
    frame.pending.staged.prepared.prepared.state,
    frame.pending.staged.prepared.prepared.remaining,
    frame.pending.staged.prepared.prepared.candidate,
    frame.pending.staged.prepared.prepared.acceptance,
    frame.pending.staged.prepared.assessment, frame.pending.staged.radius,
    frame.pending.staged.elapsed, frame.pending.staged.ordinal, frame.pending.staged.packet,
    frame.pending.staged.next, frame.pending.staged.source, frame.pending.staged.snapshot,
    frame.pending.manifest, frame.pending.request, frame.pending.phase, frame.fuel,
    frame.instruction)

def Frame.decode (fields : LoopFields) : Frame :=
  let (back, polygon, capture, guards, state, remaining, candidate, acceptance,
    assessment, radius, elapsed, ordinal, packet, next, source, snapshot, manifest,
    request, phase, fuel, instruction) := fields
  { back, polygon, capture, guards, fuel, instruction,
    pending := {
      staged := {
        prepared := { prepared := { state, remaining, candidate, acceptance }, assessment },
        radius, elapsed, ordinal, packet, next, source, snapshot },
      manifest, request, phase } }

theorem Frame.decode_encode (frame : Frame) : Frame.decode frame.encode = frame := rfl

theorem Frame.encode_decode (fields : LoopFields) : (Frame.decode fields).encode = fields := rfl

/-- Definitional application of the exact joined generated body. -/
def body (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (frame : Frame) : Result StepResult :=
  GuardedRun.run_admitted_loop.body instructions count frame.back frame.polygon frame.capture
    frame.guards frame.pending.staged.prepared.prepared.state
    frame.pending.staged.prepared.prepared.remaining
    frame.pending.staged.prepared.prepared.candidate
    frame.pending.staged.prepared.prepared.acceptance
    frame.pending.staged.prepared.assessment frame.pending.staged.radius
    frame.pending.staged.elapsed frame.pending.staged.ordinal frame.pending.staged.packet
    frame.pending.staged.next frame.pending.staged.source frame.pending.staged.snapshot
    frame.pending.manifest frame.pending.request frame.pending.phase frame.fuel frame.instruction

/-- Reconstruction agrees with the actual flattened entry point. -/
theorem body_flattened (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize)
    (fields : LoopFields) :
    body instructions count (Frame.decode fields) =
      (let (back, polygon, capture, guards, state, remaining, candidate, acceptance,
        assessment, radius, elapsed, ordinal, packet, next, source, snapshot, manifest,
        request, phase, fuel, instruction) := fields
       GuardedRun.run_admitted_loop.body instructions count back polygon capture guards state
         remaining candidate acceptance assessment radius elapsed ordinal packet next source
         snapshot manifest request phase fuel instruction) := rfl

/-- Active iterations fit the physical array and have an exact safe successor. -/
theorem active_index_and_successor (instructions : Array GuardedRunInstruction 256#usize)
    (count instruction : Std.Usize) (bounded : count.val ≤ 256)
    (active : instruction.val < count.val) :
    ∃ selected next,
      Array.index_usize instructions instruction = ok selected ∧
      instruction + 1#usize = ok next ∧ next.val = instruction.val + 1 ∧
      next.val ≤ count.val := by
  obtain ⟨selected, read, _⟩ := WP.spec_imp_exists
    (Array.index_usize_spec instructions instruction (by scalar_tac))
  obtain ⟨next, added, exact_value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := instruction) (y := 1#usize) (by scalar_tac))
  refine ⟨selected, next, read, added, ?_, ?_⟩
  · scalar_tac
  · scalar_tac

end Navier.Verification.GuardedRunExecution
