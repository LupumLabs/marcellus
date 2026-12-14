import Navier.EpisodeProducerSource.Funs
import Navier.Arithmetic.GuardedInterval
import Navier.Preparation

/-! Custody and loan transport of the actual concrete episode-delay producers.
Native duration and builder effects remain parameters; these results do not
assert floating arithmetic, FFT accuracy, physical coverage, or native Drop.
-/

namespace Navier.Verification.EpisodeProducer

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.Arithmetic.GuardedInterval (NextSnapshotCoherent)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

private theorem index_returned {α : Type} (slice : Slice α) (cell : Std.Usize) (value : α)
    (actual : Slice.index_usize slice cell = ok value) : cell.val < slice.val.length := by
  by_contra outside
  simp [Slice.index_usize, outside] at actual

private theorem update_returned {α : Type} {width : Std.Usize}
    (field updated : Array α width) (cell : Std.Usize) (value : α)
    (actual : Array.update field cell value = ok updated) : cell.val < width.val := by
  by_contra outside
  have beyond : ¬ cell.val < field.val.length := by simpa only [Array.length_eq] using outside
  have missing : field.val[cell.val]? = none := by
    simp only [List.getElem?_eq_none_iff]
    omega
  simp only [Array.update, Array.getElem?_Usize_eq, missing] at actual
  cases actual

def FieldCopied (state : State) (count : Nat) (field : Array Std.U64 64#usize) : Prop :=
  ∀ index, index < count → field.val[index]! = state.dissolved.val[index]!.bits

def ZeroTail (count : Nat) (field : Array Std.U64 64#usize) : Prop :=
  ∀ index, count ≤ index → index < 64 → field.val[index]! = 0#u64

private theorem field_set (state : State) (field : Array Std.U64 64#usize)
    (cell : Std.Usize) (inside : cell.val < 64) (prior : FieldCopied state cell.val field) :
    FieldCopied state (cell.val + 1) (field.set cell state.dissolved.val[cell.val]!.bits) := by
  intro index before
  by_cases earlier : index < cell.val
  · have same := Array.getElem!_Nat_set_ne field cell index
      state.dissolved.val[cell.val]!.bits (by omega)
    simp! only [Array.getElem!_Nat_eq] at same
    rw [same]
    exact prior index earlier
  · have same : index = cell.val := by omega
    subst index
    have written := Array.getElem!_Nat_set_eq field cell cell.val
      state.dissolved.val[cell.val]!.bits ⟨rfl, by simpa using inside⟩
    simpa only [Array.getElem!_Nat_eq] using written

private theorem tail_set (state : State) (field : Array Std.U64 64#usize)
    (cell : Std.Usize) (prior : ZeroTail cell.val field) :
    ZeroTail (cell.val + 1) (field.set cell state.dissolved.val[cell.val]!.bits) := by
  intro index after inside
  have same := Array.getElem!_Nat_set_ne field cell index
    state.dissolved.val[cell.val]!.bits (by omega)
  simp! only [Array.getElem!_Nat_eq] at same
  exact same.trans (prior index (by omega) inside)

/-- The actual loop copies absolute source slots and leaves the unused suffix zero. -/
theorem capture_loop_spec (state : State) (origin : EpisodeOrigin)
    (bounded : origin.cells.val ≤ 64) (shape : origin.cells.val ≤ state.dissolved.val.length) :
    EpisodeCut.capture_loop state origin (Array.repeat 64#usize 0#u64) 0#usize
      ⦃ returned => ∃ field,
        returned = (origin.field, origin.cells, origin.time, origin.length, origin.velocity,
          origin.rates, origin.packet, field) ∧
        FieldCopied state origin.cells.val field ∧ ZeroTail origin.cells.val field ⦄ := by
  unfold EpisodeCut.capture_loop
  apply loop.spec_decr_nat
    (measure := fun (current : Array Std.U64 64#usize × Std.Usize) =>
      origin.cells.val - current.2.val)
    (inv := fun (current : Array Std.U64 64#usize × Std.Usize) =>
      current.2.val ≤ origin.cells.val ∧ FieldCopied state current.2.val current.1 ∧
        ZeroTail current.2.val current.1)
    (post := fun returned => ∃ field,
      returned = (origin.field, origin.cells, origin.time, origin.length, origin.velocity,
        origin.rates, origin.packet, field) ∧
      FieldCopied state origin.cells.val field ∧ ZeroTail origin.cells.val field)
    (body := fun (current : Array Std.U64 64#usize × Std.Usize) =>
      EpisodeCut.capture_loop.body state origin current.1 current.2)
    (x := (Array.repeat 64#usize 0#u64, 0#usize))
  · rintro ⟨field, cell⟩ ⟨count, copied, untouched⟩
    dsimp! only at count copied untouched ⊢
    by_cases active : cell < origin.cells
    · have inside : cell.val < origin.cells.val := by scalar_tac
      obtain ⟨value, read, value_at⟩ := spec_imp_exists
        (Slice.index_usize_spec (alloc.vec.Vec.deref state.dissolved) cell
          (by simpa only [alloc.vec.Vec.deref] using show cell.val < state.dissolved.val.length by omega))
      have digit : value = state.dissolved.val[cell.val]! := by
        simpa only [alloc.vec.Vec.deref, getElem!_pos state.dissolved.val cell.val (by omega)]
          using value_at
      obtain ⟨updated, written, updated_eq⟩ := spec_imp_exists
        (Array.update_spec field cell value.bits (by scalar_tac))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = cell.val + 1 := by scalar_tac
      simp! only [EpisodeCut.capture_loop.body, if_pos active, State.impl.dissolved,
        bind_tc_ok, read, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
        written, advanced, spec_ok]
      rw [digit, next_count]
      exact ⟨⟨by omega, field_set state field cell (by omega) copied,
        tail_set state field cell untouched⟩, by omega⟩
    · have final_count : cell.val = origin.cells.val := by scalar_tac
      simp! only [EpisodeCut.capture_loop.body, if_neg active, spec_ok]
      exact ⟨field, rfl, by simpa only [final_count] using copied,
        by simpa only [final_count] using untouched⟩
  · refine ⟨by scalar_tac, ?_, ?_⟩
    · intro index inside
      scalar_tac
    · intro index after inside
      have width : (64#usize : Std.Usize).val = 64 := by scalar_tac
      simpa only [Array.repeat_val, width] using List.getElem!_replicate (0#u64) inside

private abbrev LoopCut :=
  (Array Std.U64 64#usize) × Std.Usize × Std.U64 × Std.U64 × Std.U64 ×
    (Array Std.U64 2#usize) × (Option (Std.U64 × Std.U64)) × (Array Std.U64 64#usize)

/-- The cursor's safe prefix is preserved by every successful actual loop step. -/
theorem capture_loop_returned_shape (state : State) (origin : EpisodeOrigin)
    (field : Array Std.U64 64#usize) (cell : Std.Usize) (returned : LoopCut)
    (cursor_bound : cell.val ≤ 64) (cursor_shape : cell.val ≤ state.dissolved.val.length)
    (actual : EpisodeCut.capture_loop state origin field cell = ok returned) :
    origin.cells.val ≤ 64 ∧ origin.cells.val ≤ state.dissolved.val.length := by
  have invariant :
      ∀ current : Array Std.U64 64#usize × Std.Usize,
        current.2.val ≤ 64 → current.2.val ≤ state.dissolved.val.length →
        ∀ result : LoopCut,
          loop (fun current => EpisodeCut.capture_loop.body state origin current.1 current.2)
            current = ok result →
          origin.cells.val ≤ 64 ∧ origin.cells.val ≤ state.dissolved.val.length := by
    apply loop.fixpoint_induct
      (body := fun current => EpisodeCut.capture_loop.body state origin current.1 current.2)
      (motive := fun (recursive : (Array Std.U64 64#usize × Std.Usize) → Result LoopCut) =>
        ∀ current : Array Std.U64 64#usize × Std.Usize,
          current.2.val ≤ 64 → current.2.val ≤ state.dissolved.val.length →
          ∀ result : LoopCut, recursive current = ok result →
            origin.cells.val ≤ 64 ∧ origin.cells.val ≤ state.dissolved.val.length)
    · apply Lean.Order.admissible_pi
      intro current
      apply Lean.Order.admissible_pi
      intro _
      apply Lean.Order.admissible_pi
      intro _
      apply Lean.Order.admissible_pi
      intro result
      apply Lean.Order.admissible_apply
        (P := fun (_ : Array Std.U64 64#usize × Std.Usize) (outcome : Result LoopCut) =>
          outcome = ok result → origin.cells.val ≤ 64 ∧
            origin.cells.val ≤ state.dissolved.val.length) current
      apply Lean.Order.admissible_flatOrder
      simp
    · intro recursive hypothesis current inside enough result called
      rcases current with ⟨prior, cursor⟩
      dsimp only at inside enough called
      cases body_call : EpisodeCut.capture_loop.body state origin prior cursor with
      | fail error => simp only [body_call] at called; cases called
      | div => simp only [body_call] at called; cases called
      | ok flow =>
        simp only [body_call] at called
        by_cases active : cursor < origin.cells
        · simp only [EpisodeCut.capture_loop.body, if_pos active, State.impl.dissolved,
            bind_tc_ok] at body_call
          obtain ⟨value, read, body_call⟩ := bind_returned _ _ _ body_call
          have read_inside : cursor.val < state.dissolved.val.length := by
            simpa only [alloc.vec.Vec.deref] using index_returned _ _ _ read
          simp only [core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
            bind_tc_ok] at body_call
          obtain ⟨updated, written, body_call⟩ := bind_returned _ _ _ body_call
          have written_inside : cursor.val < 64 := by
            simpa using update_returned _ _ _ _ written
          obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
          have next_count : next.val = cursor.val + 1 := by scalar_tac
          simp only [advanced, bind_tc_ok, Result.ok.injEq] at body_call
          subst flow
          exact hypothesis (updated, next) (by dsimp; omega) (by dsimp; omega)
            result called
        · have stopped : origin.cells.val ≤ cursor.val := by scalar_tac
          exact ⟨by omega, by omega⟩
  exact invariant (field, cell) cursor_bound cursor_shape returned actual

private theorem array_clone {width : Std.Usize} (value : Array Std.U64 width) :
    core.array.CloneArray.clone core.clone.CloneU64 value = ok value := by
  obtain ⟨cloned, called, same⟩ := spec_imp_exists
    (core.array.CloneArray.clone_spec core.clone.CloneU64 value (by intros; rfl))
  simpa only [same] using called

private theorem register_clone {width : Std.Usize} (value : reference.Register width) :
    reference.Register.Insts.CoreCloneClone.clone value = ok value := by
  simp! only [reference.Register.Insts.CoreCloneClone.clone, array_clone, bind_tc_ok]

private theorem amount_clone (value : reference.history.AmountRadius) :
    reference.history.AmountRadius.Insts.CoreCloneClone.clone value = ok value := by
  simp! only [reference.history.AmountRadius.Insts.CoreCloneClone.clone, register_clone, bind_tc_ok]

private theorem elapsed_clone (value : reference.history.ElapsedTime) :
    reference.history.ElapsedTime.Insts.CoreCloneClone.clone value = ok value := by
  simp! only [reference.history.ElapsedTime.Insts.CoreCloneClone.clone, register_clone, bind_tc_ok]

private theorem status_clone (value : EpisodePacketStatus) :
    EpisodePacketStatus.Insts.CoreCloneClone.clone value = ok value := by
  cases value <;> simp! only [EpisodePacketStatus.Insts.CoreCloneClone.clone,
    reference.history.PositionRadius.Insts.CoreCloneClone.clone, register_clone,
    elapsed_clone, core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

private theorem origin_clone (value : EpisodeOrigin) :
    EpisodeOrigin.Insts.CoreCloneClone.clone value = ok value := by
  cases value with
  | mk field cells time length velocity rates packet =>
    cases packet <;> simp! only [EpisodeOrigin.Insts.CoreCloneClone.clone, array_clone,
      core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU64.clone, lift,
      core.option.Option.Insts.CoreCloneClone.clone, bind_tc_ok, BuiltinClone]

def particleWords (state : State) : Option (Std.U64 × Std.U64) :=
  state.particle.map (fun particle => (particle.position.bits, particle.salt_amount.bits))

private theorem particle_map (state : State) :
    core.option.Option.map
      EpisodeCut.capture.closure.Insts.CoreOpsFunctionFnOnceTupleParticlePairU64U64
      state.particle () = ok (particleWords state) := by
  cases selected : state.particle <;> simp! only [core.option.Option.map,
    EpisodeCut.capture.closure.Insts.CoreOpsFunctionFnOnceTupleParticlePairU64U64.call_once,
    core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, bind_tc_ok,
    particleWords, selected, Option.map]
  all_goals rfl

structure Captured (cut : EpisodeCut) (snapshot : EpisodeSnapshot) : Prop where
  origin : snapshot.origin = cut.origin
  field : FieldCopied cut.state cut.origin.cells.val snapshot.field
  unused : ZeroTail cut.origin.cells.val snapshot.field
  time : snapshot.time = cut.state.time.bits
  packet : snapshot.packet = particleWords cut.state
  radius : snapshot.radius = cut.radius
  elapsed : snapshot.elapsed = cut.elapsed
  ordinal : snapshot.ordinal = cut.ordinal
  status : snapshot.status = cut.packet
  delays : snapshot.delays = cut.delays
  actions : snapshot.actions = cut.actions
  marking : snapshot.marking = cut.marking

/-- View bounds enable total capture; native bit interpretation remains external. -/
theorem capture_spec (cut : EpisodeCut) (bounded : cut.origin.cells.val ≤ 64)
    (shape : cut.origin.cells.val ≤ cut.state.dissolved.val.length) :
    EpisodeCut.capture cut ⦃ snapshot => Captured cut snapshot ⦄ := by
  obtain ⟨returned, called, field, same, copied, unused⟩ :=
    spec_imp_exists (capture_loop_spec cut.state cut.origin bounded shape)
  subst returned
  unfold EpisodeCut.capture
  simp! only [called, bind_tc_ok, origin_clone, State.impl.time, State.impl.particle,
    core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, particle_map,
    amount_clone, elapsed_clone, status_clone]
  exact ⟨rfl, copied, unused, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Normal capture supplies both indexing bounds and exact source-word custody. -/
theorem capture_returned (cut : EpisodeCut) (snapshot : EpisodeSnapshot)
    (actual : EpisodeCut.capture cut = ok snapshot) :
    cut.origin.cells.val ≤ 64 ∧
      cut.origin.cells.val ≤ cut.state.dissolved.val.length ∧ Captured cut snapshot := by
  have loop_call := actual
  unfold EpisodeCut.capture at loop_call
  obtain ⟨returned, loop_call, _⟩ := bind_returned _ _ _ loop_call
  obtain ⟨bounded, shape⟩ := capture_loop_returned_shape cut.state cut.origin
    (Array.repeat 64#usize 0#u64) 0#usize returned (by scalar_tac) (by scalar_tac) loop_call
  have captured := capture_spec cut bounded shape
  simp only [actual, spec_ok] at captured
  exact ⟨bounded, shape, captured⟩

/-- Even an arbitrary successful cut preserves all borrowed ledger and resource values. -/
theorem capture_ledger_returned (cut : EpisodeCut) (snapshot : EpisodeSnapshot)
    (actual : EpisodeCut.capture cut = ok snapshot) :
    snapshot.radius = cut.radius ∧ snapshot.elapsed = cut.elapsed ∧
      snapshot.ordinal = cut.ordinal ∧ snapshot.status = cut.packet ∧
      snapshot.delays = cut.delays ∧ snapshot.actions = cut.actions ∧ snapshot.marking = cut.marking := by
  unfold EpisodeCut.capture at actual
  obtain ⟨returned, _, actual⟩ := bind_returned _ _ _ actual
  rcases returned with ⟨field, cells, time, length, velocity, rates, packet, captured⟩
  simp! only [origin_clone, State.impl.time, State.impl.particle,
    core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, particle_map,
    amount_clone, elapsed_clone, status_clone, bind_tc_ok, Result.ok.injEq] at actual
  subst snapshot
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem next_snapshot_spec (next : NextDelayLedger) (origin : EpisodeOrigin) (candidate : State)
    (delays : DelayBudget) (actions marking : Std.U64) (bounded : origin.cells.val ≤ 64)
    (shape : origin.cells.val ≤ candidate.dissolved.val.length) :
    NextDelayLedger.snapshot next origin candidate delays actions marking
      ⦃ snapshot => Captured ⟨candidate, origin, next.radius, next.elapsed, next.ordinal,
        next.packet, delays, actions, marking⟩ snapshot ⦄ := by
  exact capture_spec _ bounded shape

theorem next_snapshot_coherent (next : NextDelayLedger) (origin : EpisodeOrigin) (candidate : State)
    (delays : DelayBudget) (actions marking : Std.U64) (snapshot : EpisodeSnapshot)
    (actual : NextDelayLedger.snapshot next origin candidate delays actions marking = ok snapshot) :
    next.radius = snapshot.radius ∧ next.elapsed = snapshot.elapsed ∧
      next.ordinal = snapshot.ordinal ∧ next.packet = snapshot.status ∧
      snapshot.delays = delays ∧ snapshot.actions = actions ∧ snapshot.marking = marking := by
  obtain ⟨radius, elapsed, ordinal, packet, resources, actions, marking⟩ :=
    capture_ledger_returned _ _ actual
  exact ⟨radius.symm, elapsed.symm, ordinal.symm, packet.symm, resources, actions, marking⟩

abbrev AuditedReturned := core.result.Result PreparedAuditedDelay AuditedDelayError
abbrev PreparationReturned := core.result.Result (PreparedDelay State Acceptance)
  (preparation.PreparationError HybridError)

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

abbrev Build := AuditedDelayOwner.prepare_until_audited.closure.Insts.CoreOpsFunctionFnOnceTupleSharedStateResultPairStateAcceptanceHybridError

def resumeAudited (owner : AuditedDelayOwner) (prepared : PreparedDelay State Acceptance)
    (prepareBack : PreparationReturned → State × DelayBudget)
    (auditBack : AuditedReturned → PreparedDelay State Acceptance) (returned : AuditedReturned) :
    AuditedDelayOwner :=
  let physical := prepareBack (.Ok {
    prepared with
    state := (auditBack returned).state,
    remaining := (auditBack returned).remaining
  })
  { owner with state := physical.1, budget := physical.2 }

structure AuditedExecution (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : AuditedReturned → AuditedDelayOwner) where
  interval : hybrid.interval.DelayInterval
  duration : reference.duration.Duration
  prepared : PreparedDelay State Acceptance
  prepareBack : PreparationReturned → State × DelayBudget
  auditBack : AuditedReturned → PreparedDelay State Acceptance
  interval_call : hybrid.interval.DelayInterval.new owner.state.time target = ok (.Ok interval)
  duration_call : reference.duration.Duration.from_bits interval.duration.bits = ok (.Ok duration)
  bounded : ¬owner.model.cells > 64#usize
  preparation_call : preparation.prepare_delay Build owner.state owner.budget
    (owner.model, owner.initial_inventory, owner.tolerance, interval) = ok (.Ok prepared, prepareBack)
  assessment_call : assess_prepared prepared owner.model duration limit rhs endpoint =
    ok (.Ok pending, auditBack, afterRhs, afterEndpoint)
  backward : back = resumeAudited owner prepared prepareBack auditBack

/-- Success witnesses every actual admission, preparation and assessment call in order. -/
theorem audited_returned (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : AuditedReturned → AuditedDelayOwner)
    (actual : AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint =
      ok (.Ok pending, back, afterRhs, afterEndpoint)) :
    Nonempty (AuditedExecution owner target limit rhs afterRhs endpoint afterEndpoint pending back) := by
  unfold AuditedDelayOwner.prepare_until_audited at actual
  cases interval_call : hybrid.interval.DelayInterval.new owner.state.time target with
  | fail error => simp! only [interval_call, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [interval_call, bind_tc_div, reduceCtorEq] at actual
  | ok result =>
    cases result with
    | Err error => simp! only [interval_call, bind_tc_ok, reduceCtorEq, Result.ok.injEq,
        Prod.mk.injEq, false_and] at actual
    | Ok span =>
      simp! only [interval_call, bind_tc_ok, hybrid.interval.DelayInterval.impl.duration,
        core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits] at actual
      cases duration_call : reference.duration.Duration.from_bits span.duration.bits with
      | fail error => simp! only [duration_call, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [duration_call, bind_tc_div, reduceCtorEq] at actual
      | ok result =>
        cases result with
        | Err error => simp! only [duration_call, bind_tc_ok, reduceCtorEq, Result.ok.injEq,
            Prod.mk.injEq, false_and] at actual
        | Ok duration =>
          simp! only [duration_call, bind_tc_ok, periodic.PeriodicTransport.impl.cells] at actual
          by_cases high : owner.model.cells > 64#usize
          · rw [if_pos high] at actual
            cases actual
          rw [if_neg high] at actual
          cases preparation_call : preparation.prepare_delay Build owner.state owner.budget
              (owner.model, owner.initial_inventory, owner.tolerance, span) with
          | fail error => simp! only [preparation_call, bind_tc_fail, reduceCtorEq] at actual
          | div => simp! only [preparation_call, bind_tc_div, reduceCtorEq] at actual
          | ok pair =>
            obtain ⟨result, prepareBack⟩ := pair
            cases result with
            | Err error =>
              simp! only [preparation_call, bind_tc_ok] at actual
              cases converted : HybridError.Insts.CoreConvertFromPreparationErrorHybridError.from error <;>
                simp! only [converted, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq,
                  Result.ok.injEq, Prod.mk.injEq, false_and] at actual
            | Ok prepared =>
              simp! only [preparation_call, bind_tc_ok] at actual
              cases assessment_call : assess_prepared prepared owner.model duration limit rhs endpoint with
              | fail error => simp! only [assessment_call, bind_tc_fail, reduceCtorEq] at actual
              | div => simp! only [assessment_call, bind_tc_div, reduceCtorEq] at actual
              | ok tuple =>
                obtain ⟨result, auditBack, nextRhs, nextEndpoint⟩ := tuple
                cases result with
                | Err error => simp! only [assessment_call, bind_tc_ok, reduceCtorEq,
                    Result.ok.injEq, Prod.mk.injEq, false_and] at actual
                | Ok retained =>
                  simp! only [assessment_call, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
                    core.result.Result.Ok.injEq] at actual
                  obtain ⟨rfl, backward, rfl, rfl⟩ := actual
                  exact ⟨⟨span, duration, prepared, prepareBack, auditBack, interval_call,
                    duration_call, high, preparation_call, assessment_call, backward.symm⟩⟩

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
private theorem preparation_shared {X Report E Builder : Type}
    (call : core.ops.function.FnOnce Builder X (core.result.Result (X × Report) E)) :
    preparation.prepare_delay call = NavierSource.hybrid.preparation.prepare_delay call := rfl

def restoreAssessment (prepared : PreparedDelay State Acceptance) (returned : AuditedReturned) :
    PreparedDelay State Acceptance :=
  match returned with
  | .Err _ => prepared
  | .Ok supplied => { prepared with state := supplied.prepared.state, remaining := supplied.prepared.remaining }

omit [NavierSource.PublicOperations] in
/-- The short actual assessment body retains the prepared candidate and forwards only its loans. -/
theorem assessment_returned (prepared : PreparedDelay State Acceptance) (model : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : AuditedReturned → PreparedDelay State Acceptance)
    (actual : assess_prepared prepared model duration limit rhs endpoint =
      ok (.Ok pending, back, afterRhs, afterEndpoint)) :
    pending.prepared = prepared ∧ back = restoreAssessment prepared ∧
      periodic.PeriodicTransport.assess_endpoint model (alloc.vec.Vec.deref prepared.state.dissolved)
        (alloc.vec.Vec.deref prepared.candidate.dissolved) duration limit rhs endpoint =
          ok (.Ok pending.assessment, afterRhs, afterEndpoint) := by
  cases call : periodic.PeriodicTransport.assess_endpoint model
      (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
      duration limit rhs endpoint with
  | fail error => simp! only [assess_prepared, call, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [assess_prepared, call, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨result, nextRhs, nextEndpoint⟩ := tuple
    cases result with
    | Err error => simp! only [assess_prepared, call, bind_tc_ok, reduceCtorEq,
        Result.ok.injEq, Prod.mk.injEq, false_and] at actual
    | Ok report =>
      simp! only [assess_prepared, call, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at actual
      obtain ⟨rfl, backward, rfl, rfl⟩ := actual
      refine ⟨rfl, ?_, rfl⟩
      rw [← backward]
      funext argument
      cases argument with
      | Err error => rfl
      | Ok supplied =>
        cases supplied with
        | mk pd assessment => cases pd; rfl

theorem preparation_returned (owner : AuditedDelayOwner) (span : hybrid.interval.DelayInterval)
    (prepared : PreparedDelay State Acceptance) (back : PreparationReturned → State × DelayBudget)
    (actual : preparation.prepare_delay Build owner.state owner.budget
      (owner.model, owner.initial_inventory, owner.tolerance, span) = ok (.Ok prepared, back)) :
    ∃ work : Std.U64, work.val + 1 = owner.budget.attempts.val ∧
      0 < owner.budget.accepted.val ∧ prepared.state = owner.state ∧
      prepared.remaining = owner.budget.accepted ∧
      delay.DelayBuilder.build ⟨owner.model, owner.initial_inventory, owner.tolerance, span⟩ owner.state =
        ok (.Ok (prepared.candidate, prepared.acceptance)) ∧
      back = Navier.SourceProofs.Preparation.restore owner.state { owner.budget with attempts := work } := by
  rw [preparation_shared] at actual
  by_cases empty : owner.budget.accepted = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_delays _ _ _ _ empty] at actual
    cases actual
  by_cases exhausted : owner.budget.attempts = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_attempts _ _ _ _ empty exhausted] at actual
    cases actual
  have accepted : 0 < owner.budget.accepted.val := by scalar_tac
  have attempts : 0 < owner.budget.attempts.val := by scalar_tac
  let builder := (owner.model, owner.initial_inventory, owner.tolerance, span)
  cases built : Build.call_once builder owner.state with
  | fail error =>
    rw [Navier.SourceProofs.Preparation.build_failure _ _ _ _ accepted attempts error built] at actual
    cases actual
  | div =>
    rw [Navier.SourceProofs.Preparation.build_divergence _ _ _ _ accepted attempts built] at actual
    cases actual
  | ok result =>
    cases result with
    | Err error =>
      obtain ⟨_, _, refused⟩ := Navier.SourceProofs.Preparation.build_refusal _ _ _ _ accepted attempts error built
      rw [refused] at actual
      cases actual
    | Ok pair =>
      obtain ⟨candidate, receipt⟩ := pair
      obtain ⟨work, count, successful⟩ := Navier.SourceProofs.Preparation.build_success
        _ _ _ _ accepted attempts candidate receipt built
      rw [successful] at actual
      simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      exact ⟨work, count, accepted, rfl, rfl, built, rfl⟩

def restoreAudited (owner : AuditedDelayOwner) (work : Std.U64) (returned : AuditedReturned) :
    AuditedDelayOwner :=
  match returned with
  | .Err _ => { owner with budget := { owner.budget with attempts := work } }
  | .Ok supplied => {
      owner with
      state := supplied.prepared.state,
      budget := ⟨work, supplied.prepared.remaining⟩
    }

/-- Neither positive success credit nor the spent attempt is an external premise. -/
theorem audited_success_custody (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PreparedAuditedDelay) (back : AuditedReturned → AuditedDelayOwner)
    (actual : AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint =
      ok (.Ok pending, back, afterRhs, afterEndpoint)) :
    ∃ work : Std.U64, work.val + 1 = owner.budget.attempts.val ∧
      0 < pending.prepared.remaining.val ∧ pending.prepared.state = owner.state ∧
      pending.prepared.remaining = owner.budget.accepted ∧
      back = restoreAudited owner work ∧
      ∃ span duration,
        hybrid.interval.DelayInterval.new owner.state.time target = ok (.Ok span) ∧
        reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration) ∧
        delay.DelayBuilder.build ⟨owner.model, owner.initial_inventory, owner.tolerance, span⟩ owner.state =
          ok (.Ok (pending.prepared.candidate, pending.prepared.acceptance)) ∧
        periodic.PeriodicTransport.assess_endpoint owner.model
          (alloc.vec.Vec.deref owner.state.dissolved)
          (alloc.vec.Vec.deref pending.prepared.candidate.dissolved) duration limit rhs endpoint =
            ok (.Ok pending.assessment, afterRhs, afterEndpoint) := by
  obtain ⟨run⟩ := audited_returned owner target limit rhs afterRhs endpoint afterEndpoint pending back actual
  obtain ⟨work, paid, positive, state, remaining, built, prepareBack⟩ :=
    preparation_returned owner run.interval run.prepared run.prepareBack run.preparation_call
  obtain ⟨retained, auditBack, audited⟩ := assessment_returned
    run.prepared owner.model run.duration limit rhs afterRhs endpoint afterEndpoint pending run.auditBack
    run.assessment_call
  refine ⟨work, paid, by simpa only [retained, remaining] using positive,
    by simpa only [retained] using state, by simpa only [retained] using remaining, ?_,
    run.interval, run.duration, run.interval_call, run.duration_call, ?_, ?_⟩
  · rw [run.backward, prepareBack, auditBack]
    funext returned
    cases returned with
    | Err error => simp! only [resumeAudited, Navier.SourceProofs.Preparation.restore,
        restoreAssessment, restoreAudited, state, remaining]
    | Ok supplied => rfl
  · simpa only [retained] using built
  · simpa only [retained, state] using audited

abbrev StageReturned := core.result.Result StagedEpisodeDelay EpisodeError

def resumeStage (owner : EpisodeDelayOwner) (prepared : PreparedAuditedDelay)
    (prepareBack : AuditedReturned → AuditedDelayOwner) (returned : StageReturned) : EpisodeDelayOwner :=
  let (state, remaining, radius, elapsed, ordinal, packet) := match returned with
    | .Ok supplied => (supplied.prepared.prepared.state, supplied.prepared.prepared.remaining,
        supplied.radius, supplied.elapsed, supplied.ordinal, supplied.packet)
    | .Err _ => (prepared.prepared.state, prepared.prepared.remaining,
        owner.radius, owner.elapsed, owner.ordinal.current, owner.packet)
  let physical := prepareBack (.Ok { prepared with
    prepared := { prepared.prepared with state, remaining } })
  {
    owner with
    physical := { owner.physical with state := physical.state, budget := physical.budget },
    radius, elapsed, ordinal := { owner.ordinal with current := ordinal }, packet
  }

/-- The actual packet branch names its stock checks and position-history call. -/
inductive PacketProgress (owner : EpisodeDelayOwner) (prepared : PreparedAuditedDelay) :
    EpisodePacketStatus → Prop where
  | present (old updated : reference.history.PositionRadius) (source candidate : Particle)
      (initial stock : Std.U64)
      (status : owner.packet = .Present old)
      (source_packet : owner.physical.state.particle = some source)
      (candidate_packet : prepared.prepared.candidate.particle = some candidate)
      (origin_packet : owner.origin.packet = some (initial, stock))
      (source_stock : source.salt_amount.bits = stock)
      (candidate_stock : candidate.salt_amount.bits = stock)
      (position_call : reference.history.PositionRadius.after_delay old owner.motion
        source.position.bits candidate.position.bits prepared.assessment.duration = ok (.Ok updated)) :
      PacketProgress owner prepared (.Present updated)
  | released (elapsed : reference.history.ElapsedTime) (ordinal : Std.U64)
      (status : owner.packet = .Released elapsed ordinal)
      (source_packet : owner.physical.state.particle = none)
      (candidate_packet : prepared.prepared.candidate.particle = none) :
      PacketProgress owner prepared (.Released elapsed ordinal)
  | absent (status : owner.packet = .InitiallyAbsent)
      (source_packet : owner.physical.state.particle = none)
      (candidate_packet : prepared.prepared.candidate.particle = none) :
      PacketProgress owner prepared .InitiallyAbsent

structure StageExecution (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner) where
  source : EpisodeSnapshot
  prepareBack : AuditedReturned → AuditedDelayOwner
  attempts : Std.U64
  accepted : Std.U64
  source_call : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius,
    owner.elapsed, owner.ordinal.current, owner.packet, owner.physical.budget,
    owner.actions, owner.marking⟩ = ok source
  preparation_call : AuditedDelayOwner.prepare_until_audited owner.physical target limit rhs endpoint =
    ok (.Ok staged.prepared, prepareBack, afterRhs, afterEndpoint)
  radius_call : reference.history.delay.AmountRadius.after_delay owner.radius staged.prepared.assessment.numerator =
    ok (.Ok staged.next.radius)
  elapsed_call : reference.history.delay.ElapsedTime.after_delay owner.elapsed staged.prepared.assessment.duration =
    ok (.Ok staged.next.elapsed)
  attempt_call : source.delays.attempts - 1#u64 = ok attempts
  accepted_call : PreparedAuditedDelay.committed_delays staged.prepared = ok accepted
  snapshot_call : NextDelayLedger.snapshot staged.next owner.origin staged.prepared.prepared.candidate
    ⟨attempts, accepted⟩ source.actions source.marking = ok staged.snapshot
  source_retained : staged.source = source
  borrowed : staged.radius = owner.radius ∧ staged.elapsed = owner.elapsed ∧
    staged.ordinal = owner.ordinal.current ∧ staged.packet = owner.packet
  next_ordinal : staged.next.ordinal = owner.ordinal.next
  packet_progress : PacketProgress owner staged.prepared staged.next.packet
  backward : back = resumeStage owner staged.prepared prepareBack

/-- Actual staging success retains the capture, audited preparation, histories and packet checks. -/
theorem stage_returned (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    Nonempty (StageExecution owner target limit rhs afterRhs endpoint afterEndpoint staged back) := by
  unfold EpisodeDelayOwner.stage at actual
  obtain ⟨source, source_call, actual⟩ := bind_returned _ _ _ actual
  simp! only [State.impl.particle, bind_tc_ok] at actual
  obtain ⟨returned, preparation_call, actual⟩ := bind_returned _ _ _ actual
  rcases returned with ⟨result, prepareBack, nextRhs, nextEndpoint⟩
  cases result with
  | Err error => cases actual
  | Ok prepared =>
    simp! only [PreparedAuditedDelay.impl.assessment, EndpointReport.impl.duration,
      EndpointReport.impl.numerator, bind_tc_ok] at actual
    obtain ⟨radius_result, radius_call, actual⟩ := bind_returned _ _ _ actual
    cases radius_result with
    | Err error => cases actual
    | Ok radius =>
      obtain ⟨elapsed_result, elapsed_call, actual⟩ := bind_returned _ _ _ actual
      cases elapsed_result with
      | Err error => cases actual
      | Ok elapsed =>
        simp! only [PreparedAuditedDelay.candidate, PreparedDelay.impl.candidate,
          State.impl.particle, bind_tc_ok] at actual
        cases status : owner.packet with
        | Present position =>
          simp! only [status] at actual
          cases source_packet : owner.physical.state.particle with
          | none => simp! only [source_packet] at actual; cases actual
          | some physicalSource =>
            simp! only [source_packet] at actual
            cases candidate_packet : prepared.prepared.candidate.particle with
            | none => simp! only [candidate_packet] at actual; cases actual
            | some candidate =>
              simp! only [candidate_packet] at actual
              cases origin_packet : owner.origin.packet with
              | none => simp! only [origin_packet] at actual; cases actual
              | some pair =>
                obtain ⟨initial, stock⟩ := pair
                simp! only [origin_packet, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
                  bind_tc_ok] at actual
                by_cases source_stock : physicalSource.salt_amount.bits = stock
                · simp! only [source_stock, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at actual
                  by_cases candidate_stock : candidate.salt_amount.bits = stock
                  · simp! only [candidate_stock, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at actual
                    obtain ⟨position_result, position_call, actual⟩ := bind_returned _ _ _ actual
                    cases position_result with
                    | Err error => cases actual
                    | Ok updated =>
                      obtain ⟨attempts, attempt_call, actual⟩ := bind_returned _ _ _ actual
                      obtain ⟨accepted, accepted_call, actual⟩ := bind_returned _ _ _ actual
                      obtain ⟨snapshot, snapshot_call, actual⟩ := bind_returned _ _ _ actual
                      simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
                      refine ⟨{
                        source, prepareBack, attempts, accepted, source_call,
                        preparation_call, radius_call, elapsed_call, attempt_call, accepted_call,
                        snapshot_call, source_retained := rfl, borrowed := ⟨rfl, rfl, rfl, status.symm⟩,
                        next_ordinal := rfl,
                        packet_progress := .present position updated physicalSource candidate initial stock
                          status source_packet candidate_packet origin_packet source_stock candidate_stock position_call,
                        backward := ?_ }⟩
                      funext argument
                      cases argument with
                      | Err error => simp! only [resumeStage, status]
                      | Ok supplied =>
                        cases supplied with
                        | mk pad oldRadius oldElapsed oldOrdinal oldPacket next captured prospective =>
                          cases pad with
                          | mk pd assessment => cases pd; rfl
                  · have changed : (candidate.salt_amount.bits != stock) = true := by simp [candidate_stock]
                    simp! only [changed, ↓reduceIte] at actual
                    cases actual
                · have changed : (physicalSource.salt_amount.bits != stock) = true := by simp [source_stock]
                  simp! only [changed, ↓reduceIte] at actual
                  cases actual
        | Released releasedElapsed releasedOrdinal =>
          simp! only [status] at actual
          cases source_packet : owner.physical.state.particle with
          | some physicalSource => simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual; cases actual
          | none =>
            simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual
            cases candidate_packet : prepared.prepared.candidate.particle with
            | some candidate => simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual; cases actual
            | none =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte,
                status_clone, elapsed_clone, core.clone.impls.CloneU64.clone, lift, bind_tc_ok] at actual
              obtain ⟨attempts, attempt_call, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨accepted, accepted_call, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨snapshot, snapshot_call, actual⟩ := bind_returned _ _ _ actual
              simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
              obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
              refine ⟨{
                source, prepareBack, attempts, accepted, source_call,
                preparation_call, radius_call, elapsed_call, attempt_call, accepted_call,
                snapshot_call, source_retained := rfl, borrowed := ⟨rfl, rfl, rfl, status.symm⟩,
                next_ordinal := rfl,
                packet_progress := .released releasedElapsed releasedOrdinal status source_packet candidate_packet,
                backward := ?_ }⟩
              funext argument
              cases argument with
              | Err error => simp! only [resumeStage, status]
              | Ok supplied =>
                cases supplied with
                | mk pad oldRadius oldElapsed oldOrdinal oldPacket next captured prospective =>
                  cases pad with
                  | mk pd assessment => cases pd; rfl
        | InitiallyAbsent =>
          simp! only [status] at actual
          cases source_packet : owner.physical.state.particle with
          | some physicalSource => simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual; cases actual
          | none =>
            simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual
            cases candidate_packet : prepared.prepared.candidate.particle with
            | some candidate => simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual; cases actual
            | none =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte, status_clone, bind_tc_ok] at actual
              obtain ⟨attempts, attempt_call, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨accepted, accepted_call, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨snapshot, snapshot_call, actual⟩ := bind_returned _ _ _ actual
              simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
              obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
              refine ⟨{
                source, prepareBack, attempts, accepted, source_call,
                preparation_call, radius_call, elapsed_call, attempt_call, accepted_call,
                snapshot_call, source_retained := rfl, borrowed := ⟨rfl, rfl, rfl, status.symm⟩,
                next_ordinal := rfl,
                packet_progress := .absent status source_packet candidate_packet,
                backward := ?_ }⟩
              funext argument
              cases argument with
              | Err error => simp! only [resumeStage, status]
              | Ok supplied =>
                cases supplied with
                | mk pad oldRadius oldElapsed oldOrdinal oldPacket next captured prospective =>
                  cases pad with
                  | mk pd assessment => cases pd; rfl

def restoreEpisode (owner : EpisodeDelayOwner) (work : Std.U64) (returned : StageReturned) :
    EpisodeDelayOwner :=
  match returned with
  | .Err _ => {
      owner with
      physical := { owner.physical with budget := { owner.physical.budget with attempts := work } }
    }
  | .Ok supplied => {
      owner with
      physical := {
        owner.physical with
        state := supplied.prepared.prepared.state,
        budget := ⟨work, supplied.prepared.prepared.remaining⟩
      },
      radius := supplied.radius, elapsed := supplied.elapsed,
      ordinal := { owner.ordinal with current := supplied.ordinal }, packet := supplied.packet
    }

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
private theorem subtract_one_value (before after : Std.U64) (positive : 0 < before.val)
    (actual : before - 1#u64 = ok after) : after.val + 1 = before.val := by
  have arithmetic := Std.U64.sub_spec (x := before) (y := 1#u64) (by scalar_tac)
  simp! only [actual, spec_ok] at arithmetic
  scalar_tac

/-- Coherence, commit credit and prospective resource accounting follow from actual staging. -/
theorem stage_success_custody (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    ∃ work : Std.U64, work.val + 1 = owner.physical.budget.attempts.val ∧
      0 < staged.prepared.prepared.remaining.val ∧ NextSnapshotCoherent staged ∧
      staged.prepared.prepared.state = owner.physical.state ∧
      staged.prepared.prepared.remaining = owner.physical.budget.accepted ∧
      staged.source.delays = owner.physical.budget ∧
      staged.snapshot.delays.attempts.val + 1 = staged.source.delays.attempts.val ∧
      staged.snapshot.delays.accepted.val + 1 = staged.prepared.prepared.remaining.val ∧
      staged.snapshot.actions = owner.actions ∧ staged.snapshot.marking = owner.marking ∧
      back = restoreEpisode owner work := by
  obtain ⟨run⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨work, paid, positive, state, allowance, auditBack, rest⟩ :=
    audited_success_custody owner.physical target limit rhs afterRhs endpoint afterEndpoint
      staged.prepared run.prepareBack run.preparation_call
  obtain ⟨oldRadius, oldElapsed, oldOrdinal, oldPacket, oldDelays, oldActions, oldMarking⟩ :=
    capture_ledger_returned _ _ run.source_call
  obtain ⟨radius, elapsed, ordinal, packet, delays, actions, marking⟩ :=
    next_snapshot_coherent staged.next owner.origin staged.prepared.prepared.candidate
      ⟨run.attempts, run.accepted⟩ run.source.actions run.source.marking staged.snapshot run.snapshot_call
  have sourceDelays : staged.source.delays = owner.physical.budget := by
    rw [run.source_retained]
    exact oldDelays
  have sourcePositive : 0 < run.source.delays.attempts.val := by
    rw [oldDelays]
    change 0 < owner.physical.budget.attempts.val
    omega
  have attemptPaid := subtract_one_value run.source.delays.attempts run.attempts sourcePositive run.attempt_call
  have acceptedPaid := subtract_one_value staged.prepared.prepared.remaining run.accepted positive run.accepted_call
  refine ⟨work, paid, positive, ⟨radius, elapsed, ordinal, packet⟩, state, allowance,
    sourceDelays, ?_, ?_, actions.trans oldActions, marking.trans oldMarking, ?_⟩
  · rw [delays, run.source_retained]
    exact attemptPaid
  · rw [delays]
    exact acceptedPaid
  · rw [run.backward, auditBack]
    funext argument
    cases argument with
    | Err error => simp! only [resumeStage, restoreAudited, restoreEpisode, state, allowance]
    | Ok supplied => rfl

/-- The actual six-loan continuation preserves spent work and immutable view fields. -/
theorem producer_backward_transport (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    ∃ work : Std.U64, work.val + 1 = owner.physical.budget.attempts.val ∧
      (∀ argument, back argument = restoreEpisode owner work argument) ∧
      back (.Ok staged) = restoreEpisode owner work (.Err .Ordinal) := by
  obtain ⟨work, paid, positive, coherent, state, allowance, source, attempts, accepted,
    actions, marking, backward⟩ := stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨run⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  refine ⟨work, paid, fun argument => congrFun backward argument, ?_⟩
  rw [backward]
  rcases run.borrowed with ⟨radius, elapsed, ordinal, packet⟩
  simp! only [restoreEpisode, state, allowance, radius, elapsed, ordinal, packet]

/-- Both actual capture calls in a successful stage supply their own shape bounds. -/
theorem stage_returned_shape (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    owner.origin.cells.val ≤ 64 ∧
      owner.origin.cells.val ≤ owner.physical.state.dissolved.val.length ∧
      owner.origin.cells.val ≤ staged.prepared.prepared.candidate.dissolved.val.length := by
  obtain ⟨run⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨bounded, source_shape, _⟩ := capture_returned _ _ run.source_call
  have candidate_call := run.snapshot_call
  unfold NextDelayLedger.snapshot at candidate_call
  obtain ⟨_, candidate_shape, _⟩ := capture_returned _ _ candidate_call
  exact ⟨bounded, source_shape, candidate_shape⟩

/-- Source-word custody needs no externally supplied shape hypothesis after actual success. -/
theorem staged_source_capture (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    Captured ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ staged.source := by
  obtain ⟨run⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨_, _, captured⟩ := capture_returned _ _ run.source_call
  simpa only [run.source_retained] using captured

/-- Candidate custody likewise follows from the actual next-ledger capture call. -/
theorem staged_candidate_capture (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    ∃ attempts accepted,
      Captured ⟨staged.prepared.prepared.candidate, owner.origin, staged.next.radius,
        staged.next.elapsed, staged.next.ordinal, staged.next.packet,
        ⟨attempts, accepted⟩, staged.source.actions, staged.source.marking⟩ staged.snapshot := by
  obtain ⟨run⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  have candidate_call := run.snapshot_call
  unfold NextDelayLedger.snapshot at candidate_call
  obtain ⟨_, _, captured⟩ := capture_returned _ _ candidate_call
  exact ⟨run.attempts, run.accepted, by simpa only [run.source_retained] using captured⟩

open Navier.SourceProofs.Arithmetic.GuardedInterval
open hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
/-- Both canonical lowerings retain the same owning checker call graph. -/
theorem check_staged_shared (staged : StagedEpisodeDelay) (manifest : Manifest)
    (slabs : Slice PolygonSlab) (polygon : PolygonBudget) (guard : CellGuardBudget) :
    NavierEpisodeProducerSource.hybrid.reference_episode.guarded.PreparedGuardedDelay.check_staged
      staged manifest slabs polygon guard =
    NavierArithmeticSource.hybrid.reference_episode.guarded.PreparedGuardedDelay.check_staged
      staged manifest slabs polygon guard := by
  -- Canonical partial fixpoints are irreducible; their defining terms are identical.
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
/-- Both canonical lowerings retain the same nested commit call graph. -/
theorem guarded_commit_shared (prepared : PreparedGuardedDelay) :
    NavierEpisodeProducerSource.hybrid.reference_episode.guarded.PreparedGuardedDelay.commit prepared =
    NavierArithmeticSource.hybrid.reference_episode.guarded.PreparedGuardedDelay.commit prepared := by
  rfl

/-- The newly extracted owning checker/commit receives producer-derived credit and coherence. -/
theorem produced_checked_commit (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (producerBack : StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon updated : PolygonBudget) (guard final : CellGuardBudget)
    (prepared : PreparedGuardedDelay) (checkerBack : StagedReturned → StagedEpisodeDelay)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, producerBack, afterRhs, afterEndpoint))
    (admitted : Admitted (stagedView staged manifest) slabs)
    (checked : NavierEpisodeProducerSource.hybrid.reference_episode.guarded.PreparedGuardedDelay.check_staged
      staged manifest slabs polygon guard = ok (.Ok prepared, checkerBack, updated, final)) :
    ∃ remaining,
      NavierEpisodeProducerSource.hybrid.reference_episode.guarded.PreparedGuardedDelay.commit prepared =
        ok (committedReceipt prepared, committedPrepared prepared remaining) ∧
      prepared.staged = staged ∧ remaining.val + 1 = staged.prepared.prepared.remaining.val ∧
      (producerBack (.Ok (checkerBack (.Ok (committedPrepared prepared remaining))))).physical.budget =
        staged.snapshot.delays ∧
      (producerBack (.Ok (checkerBack (.Ok (committedPrepared prepared remaining))))).physical.state =
        staged.prepared.prepared.candidate ∧
      (producerBack (.Ok (checkerBack (.Ok (committedPrepared prepared remaining))))).radius = staged.snapshot.radius ∧
      (producerBack (.Ok (checkerBack (.Ok (committedPrepared prepared remaining))))).elapsed = staged.snapshot.elapsed ∧
      (producerBack (.Ok (checkerBack (.Ok (committedPrepared prepared remaining))))).ordinal.current = staged.snapshot.ordinal ∧
      (producerBack (.Ok (checkerBack (.Ok (committedPrepared prepared remaining))))).packet = staged.snapshot.status ∧
      ∃ capture model bound expected elapsed,
        SuccessMeaning (stagedView staged manifest) slabs polygon updated guard final
          prepared.interval capture model bound expected elapsed := by
  obtain ⟨work, attemptPaid, positive, coherent, state, allowance, sourceDelays,
    snapshotAttemptPaid, snapshotAcceptedPaid, actions, marking, backward⟩ :=
    stage_success_custody owner target limit rhs afterRhs endpoint afterEndpoint staged producerBack produced
  rw [check_staged_shared] at checked
  obtain ⟨remaining, committed, same, acceptedPaid, transported, meaning⟩ :=
    checked_commit_preserves_certified_interval staged manifest slabs polygon updated guard final
      prepared checkerBack admitted positive checked
  have sameWork : work = staged.snapshot.delays.attempts := by
    have paid : staged.snapshot.delays.attempts.val + 1 = owner.physical.budget.attempts.val := by
      simpa only [sourceDelays] using snapshotAttemptPaid
    scalar_tac
  have sameAccepted : remaining = staged.snapshot.delays.accepted := by scalar_tac
  have committedActual :
      NavierEpisodeProducerSource.hybrid.reference_episode.guarded.PreparedGuardedDelay.commit prepared =
        ok (committedReceipt prepared, committedPrepared prepared remaining) := by
    rw [guarded_commit_shared]
    exact committed
  refine ⟨remaining, committedActual, same, acceptedPaid, ?_, ?_, ?_, ?_, ?_, ?_, meaning⟩
  all_goals rw [transported, backward]
  · simp! only [restoreEpisode, committedStaged, sameWork, sameAccepted]
  · rfl
  · exact coherent.radius
  · exact coherent.elapsed
  · exact coherent.ordinal
  · exact coherent.packet

end Navier.Verification.EpisodeProducer

/-- info: 'Navier.Verification.EpisodeProducer.capture_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.capture_loop_spec

/-- info: 'Navier.Verification.EpisodeProducer.capture_loop_returned_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.capture_loop_returned_shape

/-- info: 'Navier.Verification.EpisodeProducer.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.capture_spec

/-- info: 'Navier.Verification.EpisodeProducer.capture_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.capture_returned

/-- info: 'Navier.Verification.EpisodeProducer.capture_ledger_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.capture_ledger_returned

/-- info: 'Navier.Verification.EpisodeProducer.next_snapshot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.next_snapshot_spec

/-- info: 'Navier.Verification.EpisodeProducer.next_snapshot_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.next_snapshot_coherent

/-- info: 'Navier.Verification.EpisodeProducer.audited_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.audited_returned

/-- info: 'Navier.Verification.EpisodeProducer.assessment_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.assessment_returned

/-- info: 'Navier.Verification.EpisodeProducer.preparation_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.preparation_returned

/-- info: 'Navier.Verification.EpisodeProducer.audited_success_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.audited_success_custody

/-- info: 'Navier.Verification.EpisodeProducer.stage_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.stage_returned

/-- info: 'Navier.Verification.EpisodeProducer.stage_success_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.stage_success_custody

/-- info: 'Navier.Verification.EpisodeProducer.producer_backward_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.producer_backward_transport

/-- info: 'Navier.Verification.EpisodeProducer.stage_returned_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.stage_returned_shape

/-- info: 'Navier.Verification.EpisodeProducer.staged_source_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.staged_source_capture

/-- info: 'Navier.Verification.EpisodeProducer.staged_candidate_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.staged_candidate_capture

/-- info: 'Navier.Verification.EpisodeProducer.check_staged_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.check_staged_shared

/-- info: 'Navier.Verification.EpisodeProducer.guarded_commit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.guarded_commit_shared

/-- info: 'Navier.Verification.EpisodeProducer.produced_checked_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeProducer.produced_checked_commit
