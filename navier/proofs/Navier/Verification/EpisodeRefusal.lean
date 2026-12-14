import Navier.Verification.EpisodeProducer

/-! Normal private stage refusals retain their actual constant backward function.
Only an actual charged preparation changes the attempt word. External budgets
remain the actual returned values. Early refusal supplies no operator admission.
Outer failures, native Drop and public construction remain outside this boundary.
-/

namespace Navier.Verification.EpisodeRefusal

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.Verification.EpisodeProducer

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

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

private theorem preparation_shared : preparation.prepare_delay Build =
    NavierSource.hybrid.preparation.prepare_delay Build := rfl

private theorem preparation_refused_custody (owner : AuditedDelayOwner)
    (span : hybrid.interval.DelayInterval) (error : preparation.PreparationError HybridError)
    (back : PreparationReturned → State × DelayBudget)
    (actual : preparation.prepare_delay Build owner.state owner.budget
      (owner.model, owner.initial_inventory, owner.tolerance, span) = ok (.Err error, back)) :
    ∃ charge : Nat, charge ≤ 1 ∧ ∃ work : Std.U64,
      work.val + charge = owner.budget.attempts.val ∧
      ∀ argument, back argument = (owner.state, { owner.budget with attempts := work }) := by
  rw [preparation_shared] at actual
  by_cases empty : owner.budget.accepted = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_delays _ _ _ _ empty] at actual
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
    obtain ⟨_, rfl⟩ := actual
    exact ⟨0, by omega, owner.budget.attempts, by omega, fun _ => rfl⟩
  by_cases exhausted : owner.budget.attempts = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_attempts _ _ _ _ empty exhausted] at actual
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
    obtain ⟨_, rfl⟩ := actual
    exact ⟨0, by omega, owner.budget.attempts, by omega, fun _ => rfl⟩
  have accepted : 0 < owner.budget.accepted.val := by scalar_tac
  have attempts : 0 < owner.budget.attempts.val := by scalar_tac
  let builder := (owner.model, owner.initial_inventory, owner.tolerance, span)
  cases built : Build.call_once builder owner.state with
  | fail failed =>
    rw [Navier.SourceProofs.Preparation.build_failure _ _ _ _ accepted attempts failed built] at actual
    cases actual
  | div =>
    rw [Navier.SourceProofs.Preparation.build_divergence _ _ _ _ accepted attempts built] at actual
    cases actual
  | ok result =>
    cases result with
    | Ok pair =>
      obtain ⟨candidate, receipt⟩ := pair
      obtain ⟨_, _, successful⟩ := Navier.SourceProofs.Preparation.build_success
        _ _ _ _ accepted attempts candidate receipt built
      rw [successful] at actual
      cases actual
    | Err refused =>
      obtain ⟨work, paid, refusal⟩ := Navier.SourceProofs.Preparation.build_refusal
        _ _ _ _ accepted attempts refused built
      rw [refusal] at actual
      simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
      obtain ⟨_, rfl⟩ := actual
      exact ⟨1, by omega, work, paid, fun _ => rfl⟩

omit [NavierSource.PublicOperations] in
private theorem assessment_refused_back (prepared : PreparedDelay State Acceptance)
    (model : periodic.PeriodicTransport) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (error : AuditedDelayError) (back : AuditedReturned → PreparedDelay State Acceptance)
    (actual : assess_prepared prepared model duration limit rhs endpoint =
      ok (.Err error, back, afterRhs, afterEndpoint)) : back = fun _ => prepared := by
  cases called : periodic.PeriodicTransport.assess_endpoint model
      (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
      duration limit rhs endpoint with
  | fail failed => simp! only [assess_prepared, called, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [assess_prepared, called, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨result, nextRhs, nextEndpoint⟩ := tuple
    cases result with
    | Ok report => simp! only [assess_prepared, called, bind_tc_ok, reduceCtorEq,
        Result.ok.injEq, Prod.mk.injEq, false_and] at actual
    | Err refused =>
      simp! only [assess_prepared, called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
        core.result.Result.Err.injEq] at actual
      exact actual.2.1.symm

/-- A normal audited refusal derives its debit and restores the whole physical owner. -/
theorem audited_refused_custody (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (error : AuditedDelayError) (back : AuditedReturned → AuditedDelayOwner)
    (actual : AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint =
      ok (.Err error, back, afterRhs, afterEndpoint)) :
    ∃ charge : Nat, charge ≤ 1 ∧ ∃ work : Std.U64,
      work.val + charge = owner.budget.attempts.val ∧
      ∀ argument, back argument = { owner with budget := { owner.budget with attempts := work } } := by
  unfold AuditedDelayOwner.prepare_until_audited at actual
  cases interval_call : hybrid.interval.DelayInterval.new owner.state.time target with
  | fail failed => simp! only [interval_call, bind_tc_fail, reduceCtorEq] at actual
  | div => simp! only [interval_call, bind_tc_div, reduceCtorEq] at actual
  | ok result =>
    cases result with
    | Err refused =>
      simp! only [interval_call, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
        core.result.Result.Err.injEq] at actual
      obtain ⟨_, rfl, _, _⟩ := actual
      exact ⟨0, by omega, owner.budget.attempts, by omega, fun _ => rfl⟩
    | Ok span =>
      simp! only [interval_call, bind_tc_ok, hybrid.interval.DelayInterval.impl.duration,
        core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits] at actual
      cases duration_call : reference.duration.Duration.from_bits span.duration.bits with
      | fail failed => simp! only [duration_call, bind_tc_fail, reduceCtorEq] at actual
      | div => simp! only [duration_call, bind_tc_div, reduceCtorEq] at actual
      | ok result =>
        cases result with
        | Err refused =>
          simp! only [duration_call, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
            core.result.Result.Err.injEq] at actual
          obtain ⟨_, rfl, _, _⟩ := actual
          exact ⟨0, by omega, owner.budget.attempts, by omega, fun _ => rfl⟩
        | Ok duration =>
          simp! only [duration_call, bind_tc_ok, periodic.PeriodicTransport.impl.cells] at actual
          by_cases high : owner.model.cells > 64#usize
          · rw [if_pos high] at actual
            dsimp only [core.convert.IntoFrom.into,
              AuditedDelayError.Insts.CoreConvertFromEndpointAssessmentError.from,
              bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
            obtain ⟨_, rfl, _, _⟩ := actual
            exact ⟨0, by omega, owner.budget.attempts, by omega, fun _ => rfl⟩
          rw [if_neg high] at actual
          cases preparation_call : preparation.prepare_delay Build owner.state owner.budget
              (owner.model, owner.initial_inventory, owner.tolerance, span) with
          | fail failed => simp! only [preparation_call, bind_tc_fail, reduceCtorEq] at actual
          | div => simp! only [preparation_call, bind_tc_div, reduceCtorEq] at actual
          | ok pair =>
            obtain ⟨result, prepareBack⟩ := pair
            cases result with
            | Err refused =>
              simp! only [preparation_call, bind_tc_ok] at actual
              obtain ⟨charge, bounded, work, paid, restored⟩ :=
                preparation_refused_custody owner span refused prepareBack preparation_call
              obtain ⟨converted, _, actual⟩ := bind_returned _ _ _ actual
              simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
              obtain ⟨_, rfl, _, _⟩ := actual
              exact ⟨charge, bounded, work, paid, fun _ => by rw [restored]⟩
            | Ok prepared =>
              simp! only [preparation_call, bind_tc_ok] at actual
              obtain ⟨work, paid, _, state, remaining, _, prepareBack_eq⟩ :=
                preparation_returned owner span prepared prepareBack preparation_call
              cases assessment_call : assess_prepared prepared owner.model duration limit rhs endpoint with
              | fail failed => simp! only [assessment_call, bind_tc_fail, reduceCtorEq] at actual
              | div => simp! only [assessment_call, bind_tc_div, reduceCtorEq] at actual
              | ok tuple =>
                obtain ⟨result, auditBack, nextRhs, nextEndpoint⟩ := tuple
                cases result with
                | Ok pending => simp! only [assessment_call, bind_tc_ok, Result.ok.injEq,
                    Prod.mk.injEq, reduceCtorEq, false_and] at actual
                | Err refused =>
                  have auditBack_eq := assessment_refused_back prepared owner.model duration limit
                    rhs nextRhs endpoint nextEndpoint refused auditBack assessment_call
                  simp! only [assessment_call, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq,
                    core.result.Result.Err.injEq] at actual
                  obtain ⟨_, rfl, _, _⟩ := actual
                  refine ⟨1, by omega, work, paid, ?_⟩
                  intro argument
                  simp! only [auditBack_eq, prepareBack_eq, Navier.SourceProofs.Preparation.restore,
                    state, remaining]

def restorePhysical (owner : EpisodeDelayOwner) (physical : AuditedDelayOwner) : EpisodeDelayOwner :=
  { owner with physical := { owner.physical with state := physical.state, budget := physical.budget } }

/-- The actual captured source and audited return underlying a forward refusal. -/
structure RefusalAuditReturn (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (back : StageReturned → EpisodeDelayOwner) where
  source : EpisodeSnapshot
  returned : AuditedReturned
  auditBack : AuditedReturned → AuditedDelayOwner
  source_call : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius,
    owner.elapsed, owner.ordinal.current, owner.packet, owner.physical.budget,
    owner.actions, owner.marking⟩ = ok source
  audited_call : AuditedDelayOwner.prepare_until_audited owner.physical target limit rhs endpoint =
    ok (returned, auditBack, afterRhs, afterEndpoint)
  backward : back = fun _ => restorePhysical owner (auditBack returned)

/-- Every normal forward error emits the same constant audited restoration. -/
theorem stage_refused_returned (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (error : EpisodeError) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Err error, back, afterRhs, afterEndpoint)) :
    Nonempty (RefusalAuditReturn owner target limit rhs afterRhs endpoint afterEndpoint back) := by
  unfold EpisodeDelayOwner.stage at actual
  obtain ⟨source, source_call, actual⟩ := bind_returned _ _ _ actual
  simp! only [State.impl.particle, bind_tc_ok] at actual
  obtain ⟨returned, audited_call, actual⟩ := bind_returned _ _ _ actual
  rcases returned with ⟨result, auditBack, nextRhs, nextEndpoint⟩
  have finish (failure : EpisodeError)
      (constant : ok ((.Err failure : StageReturned), fun _ : StageReturned => restorePhysical owner (auditBack result),
        nextRhs, nextEndpoint) = ok ((.Err error : StageReturned), back, afterRhs, afterEndpoint)) :
      Nonempty (RefusalAuditReturn owner target limit rhs afterRhs endpoint afterEndpoint back) := by
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at constant
    obtain ⟨_, backward, rfl, rfl⟩ := constant
    exact ⟨⟨source, result, auditBack, source_call, audited_call, backward.symm⟩⟩
  cases result with
  | Err refused => exact finish _ actual
  | Ok prepared =>
    simp! only [PreparedAuditedDelay.impl.assessment,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.numerator, bind_tc_ok] at actual
    obtain ⟨radius_result, _, actual⟩ := bind_returned _ _ _ actual
    cases radius_result with
    | Err refused => exact finish _ actual
    | Ok radius =>
      obtain ⟨elapsed_result, _, actual⟩ := bind_returned _ _ _ actual
      cases elapsed_result with
      | Err refused => exact finish _ actual
      | Ok elapsed =>
        simp! only [PreparedAuditedDelay.candidate, PreparedDelay.impl.candidate,
          State.impl.particle, bind_tc_ok] at actual
        cases status : owner.packet with
        | Present position =>
          simp! only [status] at actual
          cases source_packet : owner.physical.state.particle with
          | none =>
            simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual
            exact finish .Packet (by simpa only [restorePhysical, status] using actual)
          | some physicalSource =>
            simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual
            cases candidate_packet : prepared.prepared.candidate.particle with
            | none =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual
              exact finish .Packet (by simpa only [restorePhysical, status] using actual)
            | some candidate =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual
              cases origin_packet : owner.origin.packet with
              | none =>
                simp! only [origin_packet] at actual
                exact finish .Packet (by simpa only [restorePhysical, status] using actual)
              | some pair =>
                obtain ⟨initial, stock⟩ := pair
                simp! only [origin_packet, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
                  bind_tc_ok] at actual
                by_cases source_stock : physicalSource.salt_amount.bits = stock
                · simp! only [source_stock, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at actual
                  by_cases candidate_stock : candidate.salt_amount.bits = stock
                  · simp! only [candidate_stock, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at actual
                    obtain ⟨position_result, _, actual⟩ := bind_returned _ _ _ actual
                    cases position_result with
                    | Err refused => exact finish (.History refused) (by simpa only [restorePhysical, status] using actual)
                    | Ok updated =>
                      obtain ⟨attempts, _, actual⟩ := bind_returned _ _ _ actual
                      obtain ⟨accepted, _, actual⟩ := bind_returned _ _ _ actual
                      obtain ⟨snapshot, _, actual⟩ := bind_returned _ _ _ actual
                      cases actual
                  · have changed : (candidate.salt_amount.bits != stock) = true := by simp [candidate_stock]
                    simp! only [changed, ↓reduceIte] at actual
                    exact finish .Packet (by simpa only [restorePhysical, status] using actual)
                · have changed : (physicalSource.salt_amount.bits != stock) = true := by simp [source_stock]
                  simp! only [changed, ↓reduceIte] at actual
                  exact finish .Packet (by simpa only [restorePhysical, status] using actual)
        | Released atTime position =>
          simp! only [status] at actual
          cases source_packet : owner.physical.state.particle with
          | some physicalSource =>
            simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual
            exact finish .Packet (by simpa only [restorePhysical, status] using actual)
          | none =>
            simp! only [source_packet, core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at actual
            cases candidate_packet : prepared.prepared.candidate.particle with
            | some candidate =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual
              exact finish .Packet (by simpa only [restorePhysical, status] using actual)
            | none =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual
              obtain ⟨packet, _, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨attempts, _, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨accepted, _, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨snapshot, _, actual⟩ := bind_returned _ _ _ actual
              cases actual
        | InitiallyAbsent =>
          simp! only [status] at actual
          cases source_packet : owner.physical.state.particle with
          | some physicalSource =>
            simp! only [source_packet, core.option.Option.is_some, ↓reduceIte] at actual
            exact finish .Packet (by simpa only [restorePhysical, status] using actual)
          | none =>
            simp! only [source_packet, core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at actual
            cases candidate_packet : prepared.prepared.candidate.particle with
            | some candidate =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual
              exact finish .Packet (by simpa only [restorePhysical, status] using actual)
            | none =>
              simp! only [candidate_packet, core.option.Option.is_some, ↓reduceIte] at actual
              obtain ⟨attempts, _, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨accepted, _, actual⟩ := bind_returned _ _ _ actual
              obtain ⟨snapshot, _, actual⟩ := bind_returned _ _ _ actual
              cases actual

/-- Forward error custody follows from the issued audited value and its actual continuation. -/
theorem stage_refused_custody (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (error : EpisodeError) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Err error, back, afterRhs, afterEndpoint)) :
    ∃ charge : Nat, charge ≤ 1 ∧ ∃ work : Std.U64,
      work.val + charge = owner.physical.budget.attempts.val ∧
      ∀ argument, back argument = { owner with
        physical := { owner.physical with budget := { owner.physical.budget with attempts := work } } } := by
  obtain ⟨run⟩ := stage_refused_returned owner target limit rhs afterRhs endpoint afterEndpoint error back actual
  cases issued : run.returned with
  | Err refused =>
    have called := run.audited_call
    rw [issued] at called
    obtain ⟨charge, bounded, work, paid, restored⟩ := audited_refused_custody owner.physical target limit
      rhs afterRhs endpoint afterEndpoint refused run.auditBack called
    refine ⟨charge, bounded, work, paid, ?_⟩
    intro argument
    rw [run.backward, issued, restored]
    rfl
  | Ok pending =>
    have called := run.audited_call
    rw [issued] at called
    obtain ⟨work, paid, _, state, remaining, backward, _⟩ := audited_success_custody owner.physical target limit
      rhs afterRhs endpoint afterEndpoint pending run.auditBack called
    refine ⟨1, by omega, work, paid, ?_⟩
    intro argument
    rw [run.backward, issued, backward]
    simp only [restorePhysical, restoreAudited, state, remaining]

/-- A normal refusal retains its issued error, actual budgets and generated backward function. -/
structure RefusedStage (owner : EpisodeDelayOwner) where
  target : F64
  limit : EndpointLimit
  rhs : reference.rhs.AuditBudget
  afterRhs : reference.rhs.AuditBudget
  endpoint : EndpointBudget
  afterEndpoint : EndpointBudget
  error : EpisodeError
  back : StageReturned → EpisodeDelayOwner
  produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
    ok (.Err error, back, afterRhs, afterEndpoint)

def RefusedStage.next {owner : EpisodeDelayOwner} (stage : RefusedStage owner) : EpisodeDelayOwner :=
  stage.back (.Err stage.error)

/-- The debit is computed from the actual returned attempt word. -/
def RefusedStage.charge {owner : EpisodeDelayOwner} (stage : RefusedStage owner) : Nat :=
  owner.physical.budget.attempts.val - stage.next.physical.budget.attempts.val

/-- The work word and complete constant frame are derived from the normal stage equation. -/
theorem RefusedStage.restored {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    ∃ work : Std.U64, work.val + stage.charge = owner.physical.budget.attempts.val ∧
      stage.charge ≤ 1 ∧ ∀ argument, stage.back argument = { owner with
        physical := { owner.physical with budget := { owner.physical.budget with attempts := work } } } := by
  obtain ⟨charge, bounded, work, paid, restored⟩ := stage_refused_custody owner stage.target stage.limit
    stage.rhs stage.afterRhs stage.endpoint stage.afterEndpoint stage.error stage.back stage.produced
  have next : stage.next = { owner with
      physical := { owner.physical with budget := { owner.physical.budget with attempts := work } } } :=
    restored (.Err stage.error)
  have debit : stage.charge = charge := by
    simp only [RefusedStage.charge, next]
    omega
  exact ⟨work, by simpa only [debit] using paid, by simpa only [debit] using bounded, restored⟩

theorem RefusedStage.constant_back {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) : stage.back argument = stage.next := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  exact (restored argument).trans (restored (.Err stage.error)).symm

theorem RefusedStage.returned_frame {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next = { owner with physical := { owner.physical with budget := {
      owner.physical.budget with attempts := stage.next.physical.budget.attempts } } } := by
  obtain ⟨work, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.backward_frame {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (argument : StageReturned) : stage.back argument = { owner with
      physical := { owner.physical with budget := { owner.physical.budget with
        attempts := stage.next.physical.budget.attempts } } } := by
  rw [stage.constant_back, stage.returned_frame]

theorem RefusedStage.attempt_account {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.physical.budget.attempts.val + stage.charge = owner.physical.budget.attempts.val := by
  obtain ⟨work, paid, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  simpa only [next] using paid

theorem RefusedStage.charge_le_one {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.charge ≤ 1 := by
  obtain ⟨_, _, bounded, _⟩ := stage.restored
  exact bounded

theorem RefusedStage.charge_cases {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.charge = 0 ∨ stage.charge = 1 := by
  have bounded := stage.charge_le_one
  omega

theorem RefusedStage.attempts_not_increased {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.physical.budget.attempts.val ≤ owner.physical.budget.attempts.val := by
  have paid := stage.attempt_account
  omega

theorem RefusedStage.free_restores_owner {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (free : stage.charge = 0) : stage.next = owner := by
  obtain ⟨work, paid, _, restored⟩ := stage.restored
  have same : work = owner.physical.budget.attempts := by scalar_tac
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  simpa only [same] using next

theorem RefusedStage.charged_attempt_paid {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (charged : stage.charge = 1) :
    stage.next.physical.budget.attempts.val + 1 = owner.physical.budget.attempts.val := by
  simpa only [charged] using stage.attempt_account

theorem RefusedStage.state_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.physical.state = owner.physical.state := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.model_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.physical.model = owner.physical.model := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.radius_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.radius = owner.radius := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.elapsed_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.elapsed = owner.elapsed := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.ordinal_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.ordinal = owner.ordinal := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.packet_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.packet = owner.packet := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.actions_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.actions = owner.actions := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.marking_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.marking = owner.marking := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

theorem RefusedStage.accepted_retained {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    stage.next.physical.budget.accepted = owner.physical.budget.accepted := by
  obtain ⟨_, _, _, restored⟩ := stage.restored
  have next := restored (.Err stage.error)
  change stage.next = _ at next
  rw [next]

/-- Even early normal refusal retains the actual capture and its bounded source prefix. -/
theorem RefusedStage.source_captured {owner : EpisodeDelayOwner} (stage : RefusedStage owner) :
    ∃ snapshot, Captured ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ snapshot := by
  obtain ⟨run⟩ := stage_refused_returned owner stage.target stage.limit stage.rhs stage.afterRhs
    stage.endpoint stage.afterEndpoint stage.error stage.back stage.produced
  exact ⟨run.source, (capture_returned _ _ run.source_call).2.2⟩

/-- An actual interval refusal occurs before preparation and retains both external budgets. -/
theorem interval_refusal_return (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (snapshot : EpisodeSnapshot)
    (error : HybridError)
    (captured : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ = ok snapshot)
    (refused : hybrid.interval.DelayInterval.new owner.physical.state.time target = ok (.Err error)) :
    EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Err (.Delay (.Preparation error)), fun _ => owner, rhs, endpoint) := by
  have audited : AuditedDelayOwner.prepare_until_audited owner.physical target limit rhs endpoint =
      ok (.Err (.Preparation error), fun _ => owner.physical, rhs, endpoint) := by
    simp only [AuditedDelayOwner.prepare_until_audited, refused, bind_tc_ok]
  simp! only [EpisodeDelayOwner.stage, captured, State.impl.particle, audited, bind_tc_ok]

def RefusedStage.of_interval_refusal (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (snapshot : EpisodeSnapshot)
    (error : HybridError)
    (captured : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ = ok snapshot)
    (refused : hybrid.interval.DelayInterval.new owner.physical.state.time target = ok (.Err error)) :
    RefusedStage owner :=
  ⟨target, limit, rhs, rhs, endpoint, endpoint, .Delay (.Preparation error), fun _ => owner,
    interval_refusal_return owner target limit rhs endpoint snapshot error captured refused⟩

theorem interval_refusal_free (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (snapshot : EpisodeSnapshot)
    (error : HybridError)
    (captured : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ = ok snapshot)
    (refused : hybrid.interval.DelayInterval.new owner.physical.state.time target = ok (.Err error)) :
    (RefusedStage.of_interval_refusal owner target limit rhs endpoint snapshot error captured refused).charge = 0 := by
  simp only [RefusedStage.charge, RefusedStage.next, RefusedStage.of_interval_refusal, Nat.sub_self]

/-- Explicit admitted calls and a normal builder error derive one debit and unchanged external budgets. -/
theorem build_refusal_return (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) (snapshot : EpisodeSnapshot)
    (span : hybrid.interval.DelayInterval) (duration : reference.duration.Duration) (error : HybridError)
    (captured : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ = ok snapshot)
    (interval_call : hybrid.interval.DelayInterval.new owner.physical.state.time target = ok (.Ok span))
    (duration_call : reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration))
    (bounded : ¬owner.physical.model.cells > 64#usize)
    (accepted : 0 < owner.physical.budget.accepted.val) (attempts : 0 < owner.physical.budget.attempts.val)
    (built : Build.call_once (owner.physical.model, owner.physical.initial_inventory,
      owner.physical.tolerance, span) owner.physical.state = ok (.Err error)) :
    ∃ work : Std.U64, work.val + 1 = owner.physical.budget.attempts.val ∧
      EpisodeDelayOwner.stage owner target limit rhs endpoint =
        ok (.Err (.Delay (.Preparation error)), fun _ => { owner with physical := {
          owner.physical with budget := { owner.physical.budget with attempts := work } } }, rhs, endpoint) := by
  obtain ⟨work, paid, preparation_call⟩ := Navier.SourceProofs.Preparation.build_refusal Build
    owner.physical.state owner.physical.budget
    (owner.physical.model, owner.physical.initial_inventory, owner.physical.tolerance, span)
    accepted attempts error built
  have preparation_call : preparation.prepare_delay Build owner.physical.state owner.physical.budget
      (owner.physical.model, owner.physical.initial_inventory, owner.physical.tolerance, span) =
      ok (.Err (.Build error), fun _ => (owner.physical.state,
        { owner.physical.budget with attempts := work })) := preparation_call
  have audited : AuditedDelayOwner.prepare_until_audited owner.physical target limit rhs endpoint =
      ok (.Err (.Preparation error), fun _ => { owner.physical with budget := {
        owner.physical.budget with attempts := work } }, rhs, endpoint) := by
    simp! only [AuditedDelayOwner.prepare_until_audited, interval_call,
      hybrid.interval.DelayInterval.impl.duration, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
      duration_call, periodic.PeriodicTransport.impl.cells, bounded, ↓reduceIte, preparation_call,
      HybridError.Insts.CoreConvertFromPreparationErrorHybridError.from, bind_tc_ok]
  refine ⟨work, paid, ?_⟩
  simp! only [EpisodeDelayOwner.stage, captured, State.impl.particle, audited, bind_tc_ok]

/-- The actual interval branch supplies zero debit and exact returned external budgets. -/
theorem RefusedStage.free_of_interval_refusal {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (snapshot : EpisodeSnapshot) (error : HybridError)
    (captured : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ = ok snapshot)
    (refused : hybrid.interval.DelayInterval.new owner.physical.state.time stage.target = ok (.Err error)) :
    stage.error = .Delay (.Preparation error) ∧ stage.charge = 0 ∧ stage.afterRhs = stage.rhs ∧
      stage.afterEndpoint = stage.endpoint ∧ stage.next = owner := by
  have called := interval_refusal_return owner stage.target stage.limit stage.rhs stage.endpoint
    snapshot error captured refused
  have same := called.symm.trans stage.produced
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at same
  obtain ⟨tag, backward, rhs, endpoint⟩ := same
  have next : stage.next = owner := by
    simp only [RefusedStage.next, ← backward]
  refine ⟨tag.symm, ?_, rhs.symm, endpoint.symm, next⟩
  simp only [RefusedStage.charge, next, Nat.sub_self]

/-- A charged builder control retains the actual error association and unchanged external budgets. -/
theorem RefusedStage.charged_of_build_refusal {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (snapshot : EpisodeSnapshot) (span : hybrid.interval.DelayInterval)
    (duration : reference.duration.Duration) (error : HybridError)
    (captured : EpisodeCut.capture ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed,
      owner.ordinal.current, owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ = ok snapshot)
    (interval_call : hybrid.interval.DelayInterval.new owner.physical.state.time stage.target = ok (.Ok span))
    (duration_call : reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration))
    (bounded : ¬owner.physical.model.cells > 64#usize)
    (accepted : 0 < owner.physical.budget.accepted.val) (attempts : 0 < owner.physical.budget.attempts.val)
    (built : Build.call_once (owner.physical.model, owner.physical.initial_inventory,
      owner.physical.tolerance, span) owner.physical.state = ok (.Err error)) :
    stage.error = .Delay (.Preparation error) ∧ stage.charge = 1 ∧
      stage.afterRhs = stage.rhs ∧ stage.afterEndpoint = stage.endpoint := by
  obtain ⟨work, paid, called⟩ := build_refusal_return owner stage.target stage.limit stage.rhs stage.endpoint
    snapshot span duration error captured interval_call duration_call bounded accepted attempts built
  have same := called.symm.trans stage.produced
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at same
  obtain ⟨tag, backward, rhs, endpoint⟩ := same
  have next : stage.next.physical.budget.attempts = work := by
    simp only [RefusedStage.next, ← backward]
  have account := stage.attempt_account
  rw [next] at account
  exact ⟨tag.symm, by omega, rhs.symm, endpoint.symm⟩

/-- A later forward refusal retains the attempt spent by its actual successful audited preparation. -/
theorem RefusedStage.charged_of_audited_success {owner : EpisodeDelayOwner} (stage : RefusedStage owner)
    (pending : PreparedAuditedDelay) (auditBack : AuditedReturned → AuditedDelayOwner)
    (audited : AuditedDelayOwner.prepare_until_audited owner.physical stage.target stage.limit
      stage.rhs stage.endpoint = ok (.Ok pending, auditBack, stage.afterRhs, stage.afterEndpoint)) :
    stage.charge = 1 := by
  obtain ⟨run⟩ := stage_refused_returned owner stage.target stage.limit stage.rhs stage.afterRhs
    stage.endpoint stage.afterEndpoint stage.error stage.back stage.produced
  have same := run.audited_call.symm.trans audited
  simp only [Result.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨issued, backward, _, _⟩ := same
  obtain ⟨work, paid, _, _, _, restored, _⟩ := audited_success_custody owner.physical stage.target stage.limit
    stage.rhs stage.afterRhs stage.endpoint stage.afterEndpoint pending auditBack audited
  have next : stage.next.physical.budget.attempts = work := by
    simp only [RefusedStage.next, run.backward, issued, backward, restored, restorePhysical, restoreAudited]
  have account := stage.attempt_account
  rw [next] at account
  omega

end Navier.Verification.EpisodeRefusal

/-- info: 'Navier.Verification.EpisodeRefusal.audited_refused_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.audited_refused_custody

/-- info: 'Navier.Verification.EpisodeRefusal.stage_refused_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.stage_refused_returned

/-- info: 'Navier.Verification.EpisodeRefusal.stage_refused_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.stage_refused_custody

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.restored

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.constant_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.constant_back

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.returned_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.returned_frame

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.backward_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.backward_frame

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.attempt_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.attempt_account

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.charge_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.charge_le_one

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.charge_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.charge_cases

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.attempts_not_increased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.attempts_not_increased

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.free_restores_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.free_restores_owner

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.charged_attempt_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.charged_attempt_paid

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.state_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.state_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.model_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.model_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.radius_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.radius_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.elapsed_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.elapsed_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.ordinal_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.ordinal_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.packet_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.packet_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.actions_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.actions_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.marking_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.marking_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.accepted_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.accepted_retained

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.source_captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.source_captured

/-- info: 'Navier.Verification.EpisodeRefusal.interval_refusal_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.interval_refusal_return

/-- info: 'Navier.Verification.EpisodeRefusal.interval_refusal_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.interval_refusal_free

/-- info: 'Navier.Verification.EpisodeRefusal.build_refusal_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.build_refusal_return

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.free_of_interval_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.free_of_interval_refusal

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.charged_of_build_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.charged_of_build_refusal

/-- info: 'Navier.Verification.EpisodeRefusal.RefusedStage.charged_of_audited_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeRefusal.RefusedStage.charged_of_audited_success
