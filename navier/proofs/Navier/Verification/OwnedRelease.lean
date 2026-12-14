import Navier.OwnedReleaseSource.Funs
import Navier.Verification.ReleaseHistory

/-! The owned native dispatcher supplies the audit frame used by release histories. -/

namespace Navier.Verification.OwnedRelease

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs
open ReleaseHistory (Call History Event Receipt AuditError)

variable [PublicTypes] [PublicOperations] [ProgramOperations] [NavierReleaseCallerSource.Operations]

abbrev Owner := NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner
abbrev Dispatch := NavierOwnedReleaseSource.hybrid.program.audited.AuditedDispatch
abbrev ReleaseResult := core.result.Result Receipt AuditError
abbrev release := NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release
abbrev dispatch {C : Type} :=
  NavierOwnedReleaseSource.hybrid.program.audited.Program.execute_then_audited_release (T0 := C)

def project (owner : Owner) : ReleaseHistory.Owner := ⟨owner.control, owner.audit⟩

def releaseEvent : ReleaseResult → Event
  | .Ok receipt => .released receipt
  | .Err error => .refused error

variable {C : Type} (cancel : core.ops.function.FnMut C Unit Bool) (policy : InventoryPolicy)

theorem release_returned (source target : Owner) (result : ReleaseResult)
    (actual : release source = ok (result, target)) :
    Nonempty (Call cancel policy (project source) (releaseEvent result) (project target)) := by
  cases prepared : NavierReleaseCallerSource.hybrid.audit.Simulation.prepare_release_audited source.control.simulation source.audit with
  | fail error =>
    simp! only [release, NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.release_audited,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited,
      prepared, bind_tc_fail, reduceCtorEq] at actual
  | div =>
    simp! only [release, NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.release_audited,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited,
      prepared, bind_tc_div, reduceCtorEq] at actual
  | ok triple =>
    obtain ⟨outcome, back, next⟩ := triple
    cases outcome with
    | Err error =>
      simp! only [release, NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.release_audited,
        NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited,
        prepared, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      exact ⟨.refused (project source) error back next prepared⟩
    | Ok pending =>
      obtain ⟨remaining, _, _, committed, _⟩ := PublicRelease.commit_returns_owner _ _ _ _ _ prepared
      have returned : release source = ok (.Ok (source.control.simulation.state, pending.prepared.acceptance, pending.audit),
          ⟨{ source.control with simulation := back (.Ok (AuditedRelease.installedAudit pending remaining)) }, next⟩) := by
        simp! only [release, NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.release_audited,
          NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited,
          prepared, bind_tc_ok,
          NavierOwnedReleaseSource.hybrid.audit.PreparedAuditedRelease.commit, committed]
        rfl
      have same := Result.ok.inj (returned.symm.trans actual)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨.released (project source) pending _ back next _ prepared committed⟩

/-- Every ordinary result names the actual sender call; only completion invokes release. -/
inductive Returned (instructions : program.Program) (cancelled : C) (source : Owner) : Dispatch → Prop where
  | allocation (error : alloc.collections.TryReserveError) (sender : program.Owner)
      (called : program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (.Err error, sender.simulation, sender.checks, sender.fuel)) :
      Returned instructions cancelled source ⟨.Err error, ⟨sender, source.audit⟩⟩
  | stopped (steps : alloc.vec.Vec program.Step) (termination : program.Termination Unit)
      (mapped : program.Termination ReleaseResult) (sender : program.Owner)
      (cause : (∃ next, termination = .Cancelled next ∧ mapped = .Cancelled next) ∨
        (∃ next, termination = .FuelExhausted next ∧ mapped = .FuelExhausted next) ∨
        (∃ instruction error, termination = .Refused instruction error ∧ mapped = .Refused instruction error))
      (called : program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (.Ok ⟨steps, termination⟩, sender.simulation, sender.checks, sender.fuel)) :
      Returned instructions cancelled source ⟨.Ok ⟨steps, mapped⟩, ⟨sender, source.audit⟩⟩
  | completed (steps : alloc.vec.Vec program.Step) (sender : program.Owner)
      (result : ReleaseResult) (target : Owner)
      (called : program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, sender.simulation, sender.checks, sender.fuel))
      (released : release ⟨sender, source.audit⟩ = ok (result, target)) :
      Returned instructions cancelled source ⟨.Ok ⟨steps, .Completed result⟩, target⟩

theorem dispatch_returned (instructions : program.Program) (cancelled : C) (source : Owner)
    (target : Dispatch) (actual : dispatch cancel instructions source policy cancelled = ok target) :
    Returned cancel policy instructions cancelled source target := by
  unfold dispatch NavierOwnedReleaseSource.hybrid.program.audited.Program.execute_then_audited_release
    NavierOwnedReleaseSource.hybrid.program.Program.execute at actual
  cases called : program.Program.execute cancel instructions source.control.simulation policy
      source.control.checks source.control.fuel cancelled with
  | fail error => simp only [called, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [called, bind_tc_div, reduceCtorEq] at actual
  | ok tuple =>
    obtain ⟨result, simulation, checks, fuel⟩ := tuple
    simp only [called, bind_tc_ok] at actual
    cases result with
    | Err error =>
      cases actual
      exact .allocation error ⟨simulation, checks, fuel⟩ called
    | Ok execution =>
      obtain ⟨steps, termination⟩ := execution
      cases termination with
      | Cancelled next =>
        cases actual
        exact .stopped steps (.Cancelled next) (.Cancelled next) ⟨simulation, checks, fuel⟩
          (.inl ⟨next, rfl, rfl⟩) called
      | FuelExhausted next =>
        cases actual
        exact .stopped steps (.FuelExhausted next) (.FuelExhausted next) ⟨simulation, checks, fuel⟩
          (.inr (.inl ⟨next, rfl, rfl⟩)) called
      | Refused instruction error =>
        cases actual
        exact .stopped steps (.Refused instruction error) (.Refused instruction error) ⟨simulation, checks, fuel⟩
          (.inr (.inr ⟨instruction, error, rfl, rfl⟩)) called
      | Completed done =>
        cases done
        cases released : NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release ⟨⟨simulation, checks, fuel⟩, source.audit⟩ with
        | fail error => simp! only [released, bind_tc_fail, reduceCtorEq] at actual
        | div => simp! only [released, bind_tc_div, reduceCtorEq] at actual
        | ok pair =>
          obtain ⟨result, owner⟩ := pair
          simp! only [released, bind_tc_ok, Result.ok.injEq] at actual
          subst target
          exact .completed steps ⟨simulation, checks, fuel⟩ result owner called released


def events (sender : core.result.Result (program.Execution Unit) alloc.collections.TryReserveError)
    (result : core.result.Result (program.Execution ReleaseResult) alloc.collections.TryReserveError) : List Event :=
  .executed sender :: match result with
    | .Ok ⟨_, .Completed releaseResult⟩ => [releaseEvent releaseResult]
    | _ => []

theorem returned_history (instructions : program.Program) (cancelled : C) (source : Owner)
    (target : Dispatch) (actual : dispatch cancel instructions source policy cancelled = ok target) :
    ∃ result, ∃ sender : program.Owner,
      program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (result, sender.simulation, sender.checks, sender.fuel) ∧
      ∃ history : History cancel policy (project source) (project target.owner),
        history.events = events result target.execution := by
  cases dispatch_returned cancel policy instructions cancelled source target actual with
  | allocation error sender called =>
    exact ⟨.Err error, sender, called,
      .cons (.executed (project source) instructions cancelled (.Err error) sender called) (.nil _), rfl⟩
  | stopped steps termination mapped sender cause called =>
    refine ⟨.Ok ⟨steps, termination⟩, sender, called,
      .cons (.executed (project source) instructions cancelled (.Ok ⟨steps, termination⟩) sender called) (.nil _), ?_⟩
    rcases cause with ⟨next, rfl, rfl⟩ | ⟨next, rfl, rfl⟩ | ⟨instruction, error, rfl, rfl⟩ <;> rfl
  | completed steps sender result target called released =>
    obtain ⟨releaseCall⟩ := release_returned cancel policy ⟨sender, source.audit⟩ target result released
    exact ⟨.Ok ⟨steps, .Completed ()⟩, sender, called,
      .cons (.executed (project source) instructions cancelled (.Ok ⟨steps, .Completed ()⟩) sender called)
        (.cons releaseCall (.nil _)), rfl⟩

/-- Composition retains the prior event prefix and the concrete dispatch's actual final owner. -/
theorem append_history {start : ReleaseHistory.Owner} (source : Owner)
    (prior : History cancel policy start (project source))
    (instructions : program.Program) (cancelled : C) (target : Dispatch)
    (actual : dispatch cancel instructions source policy cancelled = ok target) :
    ∃ result, ∃ sender : program.Owner,
      program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (result, sender.simulation, sender.checks, sender.fuel) ∧
      ∃ history : History cancel policy start (project target.owner),
        history.events = prior.events ++ events result target.execution ∧
        (ReleaseHistory.system cancel policy).Path
          (prior.events ++ events result target.execution) start (project target.owner) := by
  obtain ⟨result, sender, called, suffix, same⟩ := returned_history cancel policy instructions cancelled source target actual
  let history := prior.append suffix
  have joined : history.events = prior.events ++ events result target.execution := by
    simp only [history, History.append_events, same]
  exact ⟨result, sender, called, history, joined, joined ▸ history.path⟩

theorem completed_calls (instructions : program.Program) (cancelled : C) (source target : Owner)
    (steps : alloc.vec.Vec program.Step) (result : ReleaseResult)
    (actual : dispatch cancel instructions source policy cancelled = ok ⟨.Ok ⟨steps, .Completed result⟩, target⟩) :
    ∃ sender : program.Owner,
      program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, sender.simulation, sender.checks, sender.fuel) ∧
      release ⟨sender, source.audit⟩ = ok (result, target) := by
  cases dispatch_returned cancel policy instructions cancelled source _ actual with
  | stopped _ _ _ _ cause _ =>
    rcases cause with ⟨_, _, impossible⟩ | ⟨_, _, impossible⟩ | ⟨_, _, _, impossible⟩ <;> cases impossible
  | completed _ sender _ _ called released => exact ⟨sender, called, released⟩

include cancel policy in
theorem installed_evidence (source target : Owner) (receipt : Receipt)
    (actual : release source = ok (.Ok receipt, target)) :
    receipt.1 = source.control.simulation.state ∧
    target.audit.remaining.val + 1 = source.audit.remaining.val ∧
    target.control.simulation.gate.state.remaining.val + 1 = source.control.simulation.gate.state.remaining.val ∧
    target.control.checks = source.control.checks ∧ target.control.fuel = source.control.fuel ∧
    target.control.simulation.budget = source.control.simulation.budget ∧
    target.control.simulation.model = source.control.simulation.model ∧
    ReleaseHistory.Faces source.control.simulation target.control.simulation receipt.2.2 := by
  obtain ⟨called⟩ := release_returned cancel policy source target (.Ok receipt) actual
  exact called.release_evidence

include cancel policy in
theorem refused_credit (source target : Owner) (error : AuditError)
    (actual : release source = ok (.Err error, target)) :
    target.audit = source.audit ∨ target.audit.remaining.val + 1 = source.audit.remaining.val := by
  obtain ⟨called⟩ := release_returned cancel policy source target (.Err error) actual
  exact called.refusal_budget

theorem dispatch_failure (instructions : program.Program) (cancelled : C) (source : Owner) (error : Error)
    (failed : program.Program.execute cancel instructions source.control.simulation policy
      source.control.checks source.control.fuel cancelled = fail error) :
    dispatch cancel instructions source policy cancelled = fail error := by
  simp only [dispatch, NavierOwnedReleaseSource.hybrid.program.audited.Program.execute_then_audited_release,
    NavierOwnedReleaseSource.hybrid.program.Program.execute, failed, bind_tc_fail]

theorem dispatch_divergence (instructions : program.Program) (cancelled : C) (source : Owner)
    (diverged : program.Program.execute cancel instructions source.control.simulation policy
      source.control.checks source.control.fuel cancelled = div) :
    dispatch cancel instructions source policy cancelled = div := by
  simp only [dispatch, NavierOwnedReleaseSource.hybrid.program.audited.Program.execute_then_audited_release,
    NavierOwnedReleaseSource.hybrid.program.Program.execute, diverged, bind_tc_div]


theorem stopped_credit (instructions : program.Program) (cancelled : C) (source : Owner)
    (target : Dispatch) (actual : dispatch cancel instructions source policy cancelled = ok target)
    (stopped : ∀ steps result, target.execution ≠ .Ok ⟨steps, .Completed result⟩) :
    target.owner.audit = source.audit := by
  cases dispatch_returned cancel policy instructions cancelled source target actual with
  | allocation => rfl
  | stopped => rfl
  | completed steps sender result owner _ _ => exact False.elim (stopped steps result rfl)

theorem allocation_owner (instructions : program.Program) (cancelled : C) (source target : Owner)
    (error : alloc.collections.TryReserveError)
    (actual : dispatch cancel instructions source policy cancelled = ok ⟨.Err error, target⟩) :
    target = source := by
  cases dispatch_returned cancel policy instructions cancelled source _ actual with
  | allocation error sender called =>
    rcases Program.execute_returned _ called with ⟨_, _, same⟩ | ⟨_, _, _, impossible⟩
    · simp only [Prod.mk.injEq] at same
      obtain ⟨_, simulation, checks, fuel⟩ := same
      cases source
      cases sender
      simp_all only
    · cases impossible

/-- Successful installation retains the checked program's fuel accounting and the release's face evidence. -/
theorem completed_installation (instructions : program.Program) (cancelled : C) (source target : Owner)
    (steps : alloc.vec.Vec program.Step) (receipt : Receipt)
    (actual : dispatch cancel instructions source policy cancelled = ok ⟨.Ok ⟨steps, .Completed (.Ok receipt)⟩, target⟩) :
    ∃ sender : program.Owner,
      program.Program.execute cancel instructions source.control.simulation policy
        source.control.checks source.control.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, sender.simulation, sender.checks, sender.fuel) ∧
      release ⟨sender, source.audit⟩ = ok (.Ok receipt, target) ∧
      receipt.1 = sender.simulation.state ∧
      target.audit.remaining.val + 1 = source.audit.remaining.val ∧
      target.control.fuel.remaining.val + steps.val.length = source.control.fuel.remaining.val ∧
      target.control.checks = sender.checks ∧
      target.control.simulation.gate.state.remaining.val + 1 = source.control.simulation.gate.state.remaining.val ∧
      ReleaseHistory.Faces sender.simulation target.control.simulation receipt.2.2 := by
  obtain ⟨sender, called, released⟩ := completed_calls cancel policy instructions cancelled source target steps (.Ok receipt) actual
  obtain ⟨retired, audit, firing, checks, fuel, _, _, faces⟩ := installed_evidence cancel policy _ _ _ released
  have accounting := Program.execute_accounting _ _ _ _ called
  refine ⟨sender, called, released, retired, audit, ?_, checks, ?_, faces⟩
  · simpa only [fuel, Program.refusalCost, Nat.add_zero] using accounting.1
  · simpa only [accounting.2.1] using firing

/-- The admitted program prefix keeps instruction alignment; release remains a separate event. -/
theorem completed_checked_history (admitted : Policy.AdmittedPolicy) (instructions : program.Program)
    (cancelled : C) (source target : Owner) (steps : alloc.vec.Vec program.Step) (result : ReleaseResult)
    (actual : dispatch cancel instructions source admitted.val cancelled = ok ⟨.Ok ⟨steps, .Completed result⟩, target⟩) :
    ∃ sender : program.Owner,
      release ⟨sender, source.audit⟩ = ok (result, target) ∧
      ∃ checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build
          source.control.simulation.model.cells admitted
          (PublicReturn.project (source.control.simulation, source.control.checks))
          (PublicReturn.project (sender.simulation, sender.checks)),
        steps.val.map program.Step.receipt = checked.values.map Prod.snd ∧
        ProgramHistory.stoppedError checked = none ∧
        Nonempty (ProgramHistory.Aligned instructions.instructions source.control.simulation.model.cells admitted
          (Program.initial instructions source.control.simulation source.control.checks source.control.fuel cancelled)
          (sender.simulation, sender.checks, sender.fuel.remaining, steps, .Completed ()) checked) := by
  obtain ⟨sender, called, released⟩ := completed_calls cancel admitted.val instructions cancelled source target steps result actual
  exact ⟨sender, released, ProgramHistory.execute_history _ _ _ _ _ _ _ _ _ called⟩

/-- Completion retains the sender word; release refusal remains a separate outcome. -/
theorem completed_occurrence_word (admitted : Policy.AdmittedPolicy) (instructions : program.Program)
    (cancelled : C) (source target : Owner) (steps : alloc.vec.Vec program.Step) (result : ReleaseResult)
    (actual : dispatch cancel instructions source admitted.val cancelled = ok ⟨.Ok ⟨steps, .Completed result⟩, target⟩) :
    ∃ sender : program.Owner,
      program.Program.execute cancel instructions source.control.simulation admitted.val
        source.control.checks source.control.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, sender.simulation, sender.checks, sender.fuel) ∧
      release ⟨sender, source.audit⟩ = ok (result, target) ∧
      ∃ checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build
          source.control.simulation.model.cells admitted
          (PublicReturn.project (source.control.simulation, source.control.checks))
          (PublicReturn.project (sender.simulation, sender.checks)),
        ∃ aligned : ProgramHistory.Aligned instructions.instructions source.control.simulation.model.cells admitted
            (Program.initial instructions source.control.simulation source.control.checks source.control.fuel cancelled)
            (sender.simulation, sender.checks, sender.fuel.remaining, steps, .Completed ()) checked,
          steps.val = aligned.word ∧
          aligned.word.map program.Step.receipt = checked.values.map Prod.snd ∧
          ProgramHistory.stoppedError checked = none := by
  obtain ⟨sender, called, released⟩ := completed_calls cancel admitted.val instructions cancelled source target steps result actual
  exact ⟨sender, called, released, ProgramHistory.execute_occurrence_word _ _ _ _ _ _ _ _ _ called⟩

omit [PublicOperations] [ProgramOperations] in
theorem release_failure (source : Owner) (error : Error)
    (failed : ReleaseHistory.acquire source.control.simulation source.audit = fail error) :
    release source = fail error := by
  simp only [ReleaseHistory.acquire] at failed
  simp only [release, NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.release_audited,
    NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited, failed, bind_tc_fail]

omit [PublicOperations] [ProgramOperations] in
theorem release_divergence (source : Owner)
    (diverged : ReleaseHistory.acquire source.control.simulation source.audit = div) :
    release source = div := by
  simp only [ReleaseHistory.acquire] at diverged
  simp only [release, NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release,
      NavierOwnedReleaseSource.hybrid.audit.Simulation.release_audited,
    NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited, diverged, bind_tc_div]

end Navier.Verification.OwnedRelease

/-- info: 'Navier.Verification.OwnedRelease.Owner' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.Owner

/-- info: 'Navier.Verification.OwnedRelease.Dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.Dispatch

/-- info: 'Navier.Verification.OwnedRelease.ReleaseResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.ReleaseResult

/-- info: 'Navier.Verification.OwnedRelease.release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.release

/-- info: 'Navier.Verification.OwnedRelease.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.dispatch

/-- info: 'Navier.Verification.OwnedRelease.project' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.project

/-- info: 'Navier.Verification.OwnedRelease.releaseEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.releaseEvent

/-- info: 'Navier.Verification.OwnedRelease.release_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.release_returned

/-- info: 'Navier.Verification.OwnedRelease.Returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.Returned

/-- info: 'Navier.Verification.OwnedRelease.dispatch_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.dispatch_returned

/-- info: 'Navier.Verification.OwnedRelease.events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.events

/-- info: 'Navier.Verification.OwnedRelease.returned_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.returned_history

/-- info: 'Navier.Verification.OwnedRelease.append_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.append_history

/-- info: 'Navier.Verification.OwnedRelease.completed_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.completed_calls

/-- info: 'Navier.Verification.OwnedRelease.installed_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.installed_evidence

/-- info: 'Navier.Verification.OwnedRelease.refused_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.refused_credit

/-- info: 'Navier.Verification.OwnedRelease.dispatch_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.dispatch_failure

/-- info: 'Navier.Verification.OwnedRelease.dispatch_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.dispatch_divergence

/-- info: 'Navier.Verification.OwnedRelease.stopped_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.stopped_credit

/-- info: 'Navier.Verification.OwnedRelease.allocation_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.allocation_owner

/-- info: 'Navier.Verification.OwnedRelease.completed_installation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.completed_installation

/-- info: 'Navier.Verification.OwnedRelease.completed_checked_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.completed_checked_history

/-- info: 'Navier.Verification.OwnedRelease.completed_occurrence_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.completed_occurrence_word

/-- info: 'Navier.Verification.OwnedRelease.release_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.release_failure

/-- info: 'Navier.Verification.OwnedRelease.release_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.OwnedRelease.release_divergence

/-- info: 'NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierOwnedReleaseSource.hybrid.program.audited.AuditedOwner.release

/-- info: 'NavierOwnedReleaseSource.hybrid.program.audited.Program.execute_then_audited_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierOwnedReleaseSource.hybrid.program.audited.Program.execute_then_audited_release

/-- info: 'NavierOwnedReleaseSource.hybrid.program.Program.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NavierOwnedReleaseSource.hybrid.program.Program.execute

/-- info: 'NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierOwnedReleaseSource.hybrid.audit.Simulation.prepare_release_audited

/-- info: 'NavierOwnedReleaseSource.hybrid.audit.PreparedAuditedRelease.commit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NavierOwnedReleaseSource.hybrid.audit.PreparedAuditedRelease.commit
