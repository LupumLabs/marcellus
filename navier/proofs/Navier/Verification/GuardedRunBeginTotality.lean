import Navier.Verification.EpisodeDelayTotality
import Navier.Verification.GuardedRunBegin

/-! Public begin normality from honest owner admission and reached native leaf
returns. Constructor provenance and native numerical adequacy remain external. -/
namespace Navier.Verification.GuardedRunBeginTotality

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.Arithmetic
open Navier.Verification.EpisodeProducer
open Navier.Verification.GuardedRunBegin

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable [NavierSource.PublicTypes]

def physicalOwner (owner : GuardedEpisode) : AuditedDelayOwner :=
  ⟨owner.episode.simulation.state, owner.episode.simulation.budget, owner.episode.simulation.model,
    owner.episode.simulation.initial_inventory, owner.episode.simulation.tolerance⟩

/-- Stored safety inputs; these are not inferred merely from the generated Rust type. -/
structure OwnerInputs (owner : GuardedEpisode) (limit : EndpointLimit) : Prop where
  marking_nonempty : 0 < owner.episode.simulation.gate.state.marking.val.length
  bounded : owner.episode.origin.cells.val ≤ 64
  source_shape : owner.episode.origin.cells.val ≤ owner.episode.simulation.state.dissolved.val.length
  motion : Navier.Verification.PacketDelayTotality.MotionInputs owner.episode.motion
  limit_valid : EndpointLimits.Valid limit

def OwnerAdmission (owner : GuardedEpisode) (limit : EndpointLimit) (fuel : Fuel) : Prop :=
  fuel.remaining ≠ 0#usize → U64.checked_add owner.episode.ordinal 1#u64 ≠ none → OwnerInputs owner limit

variable [NavierSource.PublicOperations]

/-- Native leaves are required only after public fuel and ordinal admission. -/
def NativeAdmission (owner : GuardedEpisode) (target : F64) (fuel : Fuel) : Prop :=
  fuel.remaining ≠ 0#usize → U64.checked_add owner.episode.ordinal 1#u64 ≠ none →
    Navier.Verification.EpisodeDelayTotality.NativeReturns (physicalOwner owner) target

def BeginInputs (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit) (fuel : Fuel) : Prop :=
  OwnerAdmission owner limit fuel ∧ NativeAdmission owner target fuel

/-- Public source projection is total before private staging from these exact view bounds. -/
theorem stage_delay_total (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (staging : U64.checked_add owner.episode.ordinal 1#u64 ≠ none →
      OwnerInputs owner limit ∧ Navier.Verification.EpisodeDelayTotality.NativeReturns (physicalOwner owner) target)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    ∃ returned, ReferenceEpisode.stage_delay owner.episode target limit rhs endpoint = ok returned := by
  cases ordinal : U64.checked_add owner.episode.ordinal 1#u64 with
  | none => exact ⟨_, stage_delay_ordinal owner.episode target limit rhs endpoint ordinal⟩
  | some next =>
    obtain ⟨inputs, native⟩ := staging (by rw [ordinal]; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
    obtain ⟨marking, read, _⟩ := spec_imp_exists (Slice.index_usize_spec
      (alloc.vec.Vec.deref owner.episode.simulation.gate.state.marking) 0#usize
      (by change 0 < owner.episode.simulation.gate.state.marking.val.length; exact inputs.marking_nonempty))
    let supplied := projectedOwner owner.episode next owner.episode.simulation.gate.state.remaining marking
    have privateInputs : Navier.Verification.EpisodeDelayTotality.Inputs supplied :=
      ⟨inputs.bounded, inputs.source_shape, inputs.motion⟩
    obtain ⟨⟨decision, back, afterRhs, afterEndpoint⟩, called⟩ :=
      Navier.Verification.EpisodeDelayTotality.stage_total supplied target limit privateInputs inputs.limit_valid
        native rhs endpoint
    simp! only [ReferenceEpisode.stage_delay, StageOrdinal.new, ordinal, lift, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      remaining_actions_projection, marking_projection, read]
    change ∃ returned, (do
      let (decision, stageBack, nextRhs, nextEndpoint) ← EpisodeDelayOwner.stage supplied target limit rhs endpoint
      _) = ok returned
    rw [called, bind_tc_ok]
    exact ⟨_, rfl⟩

theorem guarded_begin_total (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (staging : U64.checked_add owner.episode.ordinal 1#u64 ≠ none →
      OwnerInputs owner limit ∧ Navier.Verification.EpisodeDelayTotality.NativeReturns (physicalOwner owner) target)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    ∃ returned, GuardedEpisode.begin_until_guarded owner target limit rhs endpoint = ok returned := by
  obtain ⟨⟨decision, back, afterRhs, afterEndpoint⟩, called⟩ := stage_delay_total owner target limit staging rhs endpoint
  simp! only [GuardedEpisode.begin_until_guarded, called, bind_tc_ok]
  cases decision with
  | Err error => exact ⟨_, rfl⟩
  | Ok staged =>
    simp! only [manifest_clone, PendingGuardedDelay.from_staged, bind_tc_ok]
    exact ⟨_, rfl⟩

/-- The actual public result may be success or any typed refusal. -/
theorem begin_total (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit) (fuel : Fuel)
    (inputs : BeginInputs owner target limit fuel)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    ∃ returned back afterRhs afterEndpoint, GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint) := by
  by_cases empty : fuel.remaining = 0#usize
  · exact ⟨_, _, _, _, begin_zero_fuel owner target limit fuel rhs endpoint empty⟩
  obtain ⟨issued, charged, _⟩ := Navier.Verification.GuardedRun.charge_positive fuel empty
  obtain ⟨⟨decision, back, afterRhs, afterEndpoint⟩, called⟩ := guarded_begin_total owner target limit
    (fun ordinal => ⟨inputs.1 empty ordinal, inputs.2 empty ordinal⟩) rhs endpoint
  simp! only [GuardedRun.begin, charged, called, bind_tc_ok, ↓reduceIte]
  cases decision with
  | Err error => exact ⟨_, _, _, _, rfl⟩
  | Ok pending =>
    simp! only [GuardedRun.from_pending, bind_tc_ok]
    exact ⟨_, _, _, _, rfl⟩

end Navier.Verification.GuardedRunBeginTotality
