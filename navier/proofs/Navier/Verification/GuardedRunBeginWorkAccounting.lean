import Navier.Verification.GuardedRunBegin

/-! Exact work debits of normal returns of the emitted begin bodies. This module
does not assert that native duration conversion or construction returns normally. -/
namespace Navier.Verification.GuardedRunBeginWorkAccounting

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.Verification.EpisodeProducer
open Navier.Verification.GuardedRunBegin

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Successful charges form a prefix of derivative, affine and endpoint work. -/
inductive Spend where
  | none
  | derivative
  | affine
  | endpoint
  deriving DecidableEq

def Spend.rhs : Spend → Nat
  | .none => 0
  | .derivative => 1
  | .affine | .endpoint => 2

def Spend.endpointCredits : Spend → Nat
  | .endpoint => 1
  | _ => 0

structure Balance (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (spent : Spend) : Prop where
  rhs_paid : afterRhs.remaining.val + spent.rhs = rhs.remaining.val
  endpoint_paid : afterEndpoint.remaining.val + spent.endpointCredits = endpoint.remaining.val

theorem Spend.bounds (spent : Spend) : spent.rhs ≤ 2 ∧ spent.endpointCredits ≤ 1 := by
  cases spent <;> decide

theorem Spend.endpoint_requires_rhs (spent : Spend) (paid : spent.endpointCredits = 1) :
    spent.rhs = 2 := by
  cases spent <;> simp_all only [Spend.endpointCredits, Spend.rhs, reduceCtorEq]

theorem Balance.unique (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (first second : Spend)
    (left : Balance rhs afterRhs endpoint afterEndpoint first)
    (right : Balance rhs afterRhs endpoint afterEndpoint second) : first = second := by
  have rhs_eq : first.rhs = second.rhs := by have := left.rhs_paid; have := right.rhs_paid; omega
  have endpoint_eq : first.endpointCredits = second.endpointCredits := by
    have := left.endpoint_paid; have := right.endpoint_paid; omega
  cases first <;> cases second <;> simp_all only [Spend.rhs, Spend.endpointCredits, reduceCtorEq] <;> omega

private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

def Succeeded {α ε : Type} : core.result.Result α ε → Prop
  | .Ok _ => True
  | .Err _ => False

private theorem rhs_charge (budget updated : reference.rhs.AuditBudget)
    (returned : core.result.Result reference.rhs.AuditAttempt reference.rhs.AuditError)
    (actual : reference.rhs.AuditBudget.charge budget = ok (returned, updated)) :
    ∃ debit : Nat, debit ≤ 1 ∧ updated.remaining.val + debit = budget.remaining.val ∧
      (Succeeded returned → debit = 1) ∧ (¬Succeeded returned → debit = 0) := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [reference.rhs.AuditBudget.charge, empty, ↓reduceIte, Result.ok.injEq,
      Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨0, by omega, by omega, by simp only [Succeeded, false_implies], fun _ => rfl⟩
  · obtain ⟨remaining, subtracted, paid⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
    simp only [reference.rhs.AuditBudget.charge, empty, ↓reduceIte, subtracted, bind_tc_ok,
      Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨1, by omega, by scalar_tac, fun _ => rfl, by simp only [Succeeded, not_true_eq_false, false_implies]⟩

private theorem endpoint_charge (budget updated : EndpointBudget)
    (returned : core.result.Result EndpointAttempt EndpointError)
    (actual : EndpointBudget.charge budget = ok (returned, updated)) :
    ∃ debit : Nat, debit ≤ 1 ∧ updated.remaining.val + debit = budget.remaining.val ∧
      (Succeeded returned → debit = 1) ∧ (¬Succeeded returned → debit = 0) := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [EndpointBudget.charge, empty, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨0, by omega, by omega, by simp only [Succeeded, false_implies], fun _ => rfl⟩
  · obtain ⟨remaining, subtracted, paid⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
    simp only [EndpointBudget.charge, empty, ↓reduceIte, subtracted, bind_tc_ok,
      Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨1, by omega, by scalar_tac, fun _ => rfl, by simp only [Succeeded, not_true_eq_false, false_implies]⟩

/-- The derivative retains its actual charge even when assembly or auditing refuses. -/
theorem derivative_work (model : reference.transport.periodic.Periodic)
    (budget updated : reference.rhs.AuditBudget)
    (returned : core.result.Result AuditedDerivative AuditedError)
    (actual : reference.transport.periodic.Periodic.evaluate_audited model budget = ok (returned, updated)) :
    ∃ debit : Nat, debit ≤ 1 ∧ updated.remaining.val + debit = budget.remaining.val ∧
      (Succeeded returned → debit = 1) := by
  unfold reference.transport.periodic.Periodic.evaluate_audited reference.transport.periodic.audit.evaluate at actual
  obtain ⟨charged, called, actual⟩ := bind_returned _ _ _ actual
  rcases charged with ⟨charged, reached⟩
  obtain ⟨debit, bounded, paid, accepted, refused⟩ := rhs_charge budget reached charged called
  cases charged with
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨debit, bounded, paid, by simp only [Succeeded, false_implies]⟩
  | Ok attempt =>
    have debit_eq := accepted trivial
    obtain ⟨assembled, _, actual⟩ := bind_returned _ _ _ actual
    cases assembled with
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      rcases actual with ⟨rfl, rfl⟩
      exact ⟨debit, bounded, paid, fun _ => debit_eq⟩
    | Ok values =>
      obtain ⟨field, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨words, _, actual⟩ := bind_returned _ _ _ actual
      rcases words with ⟨source, derivative⟩
      obtain ⟨right, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨left, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨sourceSlice, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨derivativeSlice, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨checked, _, actual⟩ := bind_returned _ _ _ actual
      cases checked with
      | Err error =>
        simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl⟩
        exact ⟨debit, bounded, paid, fun _ => debit_eq⟩
      | Ok residual =>
        obtain ⟨numerator, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨copied, _, actual⟩ := bind_returned _ _ _ actual
        simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl⟩
        exact ⟨debit, bounded, paid, fun _ => debit_eq⟩

/-- Affine refusal retains its charge; successful affine work always paid one. -/
theorem affine_work (audit : Audit) (budget updated : reference.rhs.AuditBudget)
    (returned : core.result.Result affine.AffineResidual reference.rhs.AuditError)
    (actual : Audit.affine audit budget = ok (returned, updated)) :
    ∃ debit : Nat, debit ≤ 1 ∧ updated.remaining.val + debit = budget.remaining.val ∧
      (Succeeded returned → debit = 1) := by
  unfold Audit.affine affine.evaluate at actual
  obtain ⟨charged, called, actual⟩ := bind_returned _ _ _ actual
  rcases charged with ⟨charged, reached⟩
  obtain ⟨debit, bounded, paid, accepted, refused⟩ := rhs_charge budget reached charged called
  cases charged with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨debit, bounded, paid, by simp only [Succeeded, false_implies]⟩
  | Ok attempt =>
    have debit_eq := accepted trivial
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
    obtain ⟨words, _, actual⟩ := bind_returned _ _ _ actual
    obtain ⟨zeros, _, actual⟩ := bind_returned _ _ _ actual
    obtain ⟨checked, _, actual⟩ := bind_returned _ _ _ actual
    cases checked with
    | Err error =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, Result.ok.injEq, Prod.mk.injEq] at actual
      rcases actual with ⟨rfl, rfl⟩
      exact ⟨debit, bounded, paid, fun _ => debit_eq⟩
    | Ok residual =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
      obtain ⟨numerator, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨copied, _, actual⟩ := bind_returned _ _ _ actual
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      rcases actual with ⟨rfl, rfl⟩
      exact ⟨debit, bounded, paid, fun _ => debit_eq⟩

theorem endpoint_work (bound : AffineBound) (candidate : Slice Std.U64)
    (budget updated : EndpointBudget) (returned : core.result.Result EndpointBound EndpointError)
    (actual : AffineBound.audit_endpoint bound candidate budget = ok (returned, updated)) :
    ∃ debit : Nat, debit ≤ 1 ∧ updated.remaining.val + debit = budget.remaining.val ∧
      (Succeeded returned → debit = 1) := by
  unfold AffineBound.audit_endpoint at actual
  obtain ⟨charged, called, actual⟩ := bind_returned _ _ _ actual
  rcases charged with ⟨charged, reached⟩
  obtain ⟨debit, bounded, paid, accepted, refused⟩ := endpoint_charge budget reached charged called
  cases charged with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨debit, bounded, paid, by simp only [Succeeded, false_implies]⟩
  | Ok attempt =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
    obtain ⟨checked, _, actual⟩ := bind_returned _ _ _ actual
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨debit, bounded, paid, fun _ => accepted trivial⟩

/-- The witness is derived from the call; successful reports require all three charges. -/
def Work {α ε : Type} (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (returned : core.result.Result α ε) : Prop :=
  ∃ spent, Balance rhs afterRhs endpoint afterEndpoint spent ∧
    (Succeeded returned → spent = .endpoint)

private theorem no_work {α ε : Type} (rhs : reference.rhs.AuditBudget)
    (endpoint : EndpointBudget) (error : ε) :
    Work rhs rhs endpoint endpoint (.Err error : core.result.Result α ε) :=
  ⟨.none, ⟨by simp only [Spend.rhs, Nat.add_zero], by simp only [Spend.endpointCredits, Nat.add_zero]⟩,
    fun impossible => False.elim impossible⟩

private theorem no_work_returned {α ε : Type} (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (error : ε) (returned : core.result.Result α ε)
    (actual : ok (.Err error, rhs, endpoint) =
      (ok (returned, afterRhs, afterEndpoint) : Result _)) :
    Work rhs afterRhs endpoint afterEndpoint returned := by
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj actual)
  exact no_work rhs endpoint error

/-- Ordered actual arithmetic calls rule out spending endpoint work before both RHS charges. -/
theorem assessment_work (model : reference.transport.periodic.Periodic) (candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : core.result.Result EndpointReport reference.transport.periodic.audit.endpoint.EndpointAuditError)
    (actual : reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit rhs endpoint =
      ok (returned, afterRhs, afterEndpoint)) :
    Work rhs afterRhs endpoint afterEndpoint returned := by
  unfold reference.transport.periodic.Periodic.assess_endpoint
    reference.transport.periodic.audit.assess_endpoint reference.transport.periodic.audit.endpoint.assess at actual
  obtain ⟨assembled, derivativeCall, actual⟩ := bind_returned _ _ _ actual
  rcases assembled with ⟨assembled, middleRhs⟩
  obtain ⟨derivativeDebit, derivativeBound, derivativePaid, derivativeSuccess⟩ :=
    derivative_work model rhs middleRhs assembled derivativeCall
  cases assembled with
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl⟩
    have cases : derivativeDebit = 0 ∨ derivativeDebit = 1 := by omega
    rcases cases with zero | one
    · exact ⟨.none, ⟨by simpa only [Spend.rhs, zero] using derivativePaid,
        by simp only [Spend.endpointCredits, Nat.add_zero]⟩, fun impossible => False.elim impossible⟩
    · exact ⟨.derivative, ⟨by simpa only [Spend.rhs, one] using derivativePaid,
        by simp only [Spend.endpointCredits, Nat.add_zero]⟩, fun impossible => False.elim impossible⟩
  | Ok rounded =>
    have firstPaid := derivativeSuccess trivial
    simp! only [AuditedDerivative.into_parts, bind_tc_ok] at actual
    obtain ⟨audited, affineCall, actual⟩ := bind_returned _ _ _ actual
    rcases audited with ⟨audited, finalRhs⟩
    obtain ⟨affineDebit, affineBound, affinePaid, affineSuccess⟩ :=
      affine_work rounded.audit middleRhs finalRhs audited affineCall
    cases audited with
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      rcases actual with ⟨rfl, rfl, rfl⟩
      have cases : affineDebit = 0 ∨ affineDebit = 1 := by omega
      rcases cases with zero | one
      · refine ⟨.derivative, ⟨?_, by simp only [Spend.endpointCredits, Nat.add_zero]⟩,
          fun impossible => False.elim impossible⟩
        change finalRhs.remaining.val + 1 = rhs.remaining.val
        omega
      · refine ⟨.affine, ⟨?_, by simp only [Spend.endpointCredits, Nat.add_zero]⟩,
          fun impossible => False.elim impossible⟩
        change finalRhs.remaining.val + 2 = rhs.remaining.val
        omega
    | Ok residual =>
      have secondPaid := affineSuccess trivial
      obtain ⟨bound, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨checked, endpointCall, actual⟩ := bind_returned _ _ _ actual
      rcases checked with ⟨checked, finalEndpoint⟩
      obtain ⟨endpointDebit, endpointBound, endpointPaid, endpointSuccess⟩ :=
        endpoint_work bound candidate endpoint finalEndpoint checked endpointCall
      cases checked with
      | Err error =>
        simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl, rfl⟩
        have cases : endpointDebit = 0 ∨ endpointDebit = 1 := by omega
        rcases cases with zero | one
        · refine ⟨.affine, ⟨?_, ?_⟩, fun impossible => False.elim impossible⟩
          · change finalRhs.remaining.val + 2 = rhs.remaining.val
            omega
          · simpa only [Spend.endpointCredits, zero] using endpointPaid
        · refine ⟨.endpoint, ⟨?_, ?_⟩, fun impossible => False.elim impossible⟩
          · change finalRhs.remaining.val + 2 = rhs.remaining.val
            omega
          · simpa only [Spend.endpointCredits, one] using endpointPaid
      | Ok checked =>
        have thirdPaid := endpointSuccess trivial
        obtain ⟨assessment, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨assessed, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨jump, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨copiedJump, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨numerator, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨copiedNumerator, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨conclusion, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨captured, _, actual⟩ := bind_returned _ _ _ actual
        simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl, rfl⟩
        refine ⟨.endpoint, ⟨?_, ?_⟩, fun _ => rfl⟩
        · change finalRhs.remaining.val + 2 = rhs.remaining.val
          omega
        · change finalEndpoint.remaining.val + 1 = endpoint.remaining.val
          omega

theorem public_assessment_work [NavierSource.PublicTypes]
    (model : periodic.PeriodicTransport) (source candidate : Slice F64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : core.result.Result EndpointReport periodic.endpoint.EndpointAssessmentError)
    (actual : periodic.PeriodicTransport.assess_endpoint model source candidate duration limit rhs endpoint =
      ok (returned, afterRhs, afterEndpoint)) :
    Work rhs afterRhs endpoint afterEndpoint returned := by
  unfold periodic.PeriodicTransport.assess_endpoint periodic.endpoint.assess at actual
  dsimp only at actual
  split_ifs at actual
  · exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
  · exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
  · exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
  · exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
  · obtain ⟨captured, _, actual⟩ := bind_returned _ _ _ actual
    cases captured with
    | Err error => exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
    | Ok words =>
      rcases words with ⟨sourceWords, candidateWords⟩
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
      obtain ⟨right, _, actual⟩ := bind_returned _ _ _ actual
      cases right with
      | Err error => exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
      | Ok right =>
        simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
        obtain ⟨left, _, actual⟩ := bind_returned _ _ _ actual
        cases left with
        | Err error => exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
        | Ok left =>
          simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
          obtain ⟨sourceSlice, _, actual⟩ := bind_returned _ _ _ actual
          obtain ⟨operator, _, actual⟩ := bind_returned _ _ _ actual
          cases operator with
          | Err error => exact no_work_returned rhs afterRhs endpoint afterEndpoint _ returned actual
          | Ok operator =>
            obtain ⟨candidateSlice, _, actual⟩ := bind_returned _ _ _ actual
            obtain ⟨assessed, called, actual⟩ := bind_returned _ _ _ actual
            rcases assessed with ⟨assessed, reachedRhs, reachedEndpoint⟩
            obtain ⟨spent, paid, success⟩ := assessment_work operator candidateSlice duration limit
              rhs reachedRhs endpoint reachedEndpoint assessed called
            cases assessed with
            | Err error =>
              simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
              rcases actual with ⟨rfl, rfl, rfl⟩
              exact ⟨spent, paid, fun impossible => False.elim impossible⟩
            | Ok report =>
              simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
              rcases actual with ⟨rfl, rfl, rfl⟩
              exact ⟨spent, paid, success⟩

theorem prepared_work [NavierSource.PublicTypes]
    (prepared : PreparedDelay State Acceptance) (model : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : AuditedReturned) (back : AuditedReturned → PreparedDelay State Acceptance)
    (actual : assess_prepared prepared model duration limit rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint)) :
    Work rhs afterRhs endpoint afterEndpoint returned := by
  unfold assess_prepared at actual
  obtain ⟨assessed, called, actual⟩ := bind_returned _ _ _ actual
  rcases assessed with ⟨assessed, reachedRhs, reachedEndpoint⟩
  obtain ⟨spent, paid, success⟩ := public_assessment_work model
    (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
    duration limit rhs reachedRhs endpoint reachedEndpoint assessed called
  cases assessed with
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, _, rfl, rfl⟩
    exact ⟨spent, paid, fun impossible => False.elim impossible⟩
  | Ok report =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, _, rfl, rfl⟩
    exact ⟨spent, paid, fun _ => success trivial⟩

theorem audited_work [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : AuditedReturned) (back : AuditedReturned → AuditedDelayOwner)
    (actual : AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint)) :
    Work rhs afterRhs endpoint afterEndpoint returned := by
  unfold AuditedDelayOwner.prepare_until_audited at actual
  obtain ⟨interval, _, actual⟩ := bind_returned _ _ _ actual
  cases interval with
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, _, rfl, rfl⟩
    exact no_work rhs endpoint _
  | Ok span =>
    simp! only [hybrid.interval.DelayInterval.impl.duration, core.f64.F64.to_bits,
      NavierSource.core.f64.F64.to_bits, bind_tc_ok] at actual
    obtain ⟨decoded, _, actual⟩ := bind_returned _ _ _ actual
    cases decoded with
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      rcases actual with ⟨rfl, _, rfl, rfl⟩
      exact no_work rhs endpoint _
    | Ok duration =>
      simp only [periodic.PeriodicTransport.impl.cells, bind_tc_ok] at actual
      split_ifs at actual
      · obtain ⟨error, _, actual⟩ := bind_returned _ _ _ actual
        simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, _, rfl, rfl⟩
        exact no_work rhs endpoint error
      · obtain ⟨preparation, _, actual⟩ := bind_returned _ _ _ actual
        rcases preparation with ⟨preparation, preparationBack⟩
        cases preparation with
        | Err error =>
          obtain ⟨converted, _, actual⟩ := bind_returned _ _ _ actual
          simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
          rcases actual with ⟨rfl, _, rfl, rfl⟩
          exact no_work rhs endpoint _
        | Ok prepared =>
          obtain ⟨assessed, called, actual⟩ := bind_returned _ _ _ actual
          rcases assessed with ⟨assessed, assessmentBack, reachedRhs, reachedEndpoint⟩
          have paid := prepared_work prepared owner.model duration limit rhs reachedRhs endpoint
            reachedEndpoint assessed assessmentBack called
          simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
          rcases actual with ⟨rfl, _, rfl, rfl⟩
          exact paid

theorem stage_work [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : StageReturned) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint)) :
    Work rhs afterRhs endpoint afterEndpoint returned := by
  cases returned with
  | Err error =>
    obtain ⟨stage⟩ := Navier.Verification.EpisodeRefusal.stage_refused_returned owner target limit
      rhs afterRhs endpoint afterEndpoint error back actual
    obtain ⟨spent, paid, _⟩ := audited_work owner.physical target limit rhs afterRhs endpoint
      afterEndpoint stage.returned stage.auditBack stage.audited_call
    exact ⟨spent, paid, fun impossible => False.elim impossible⟩
  | Ok staged =>
    obtain ⟨stage⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
    obtain ⟨spent, paid, success⟩ := audited_work owner.physical target limit rhs afterRhs endpoint
      afterEndpoint (.Ok staged.prepared) stage.prepareBack stage.preparation_call
    exact ⟨spent, paid, fun _ => success trivial⟩

/-- Every normal public return derives exact debits; success paid two RHS and one endpoint credit. -/
theorem begin_work [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit) (fuel : hybrid.program.Fuel)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : BeginReturned) (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint)) :
    Work rhs afterRhs endpoint afterEndpoint returned := by
  cases returned with
  | Ok run =>
    obtain ⟨success⟩ := begin_success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back actual
    obtain ⟨spent, paid, full⟩ := stage_work success.projection.owner target limit rhs afterRhs endpoint
      afterEndpoint (.Ok success.staged) success.stageBack success.produced
    exact ⟨spent, paid, fun _ => full trivial⟩
  | Err refusal =>
    rcases begin_refusal_cases owner target limit fuel rhs afterRhs endpoint afterEndpoint refusal back actual with
      empty | ordinal | staged
    · obtain ⟨_, _, rfl, rfl, _⟩ := empty
      exact no_work _ _ refusal
    · obtain ⟨_, _, _, _, _, rfl, rfl, _⟩ := ordinal
      exact no_work _ _ refusal
    · obtain ⟨refused⟩ := staged
      obtain ⟨spent, paid, _⟩ := stage_work refused.stage.projection.owner target limit rhs afterRhs endpoint
        afterEndpoint (.Err refused.error) refused.stage.stageBack refused.stage.called
      exact ⟨spent, paid, fun impossible => False.elim impossible⟩

end Navier.Verification.GuardedRunBeginWorkAccounting
