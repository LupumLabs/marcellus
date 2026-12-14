import Navier.Verification.GuardedRunBeginWorkAccounting
import Navier.Verification.GuardedRunCaller

/-! Exact begin work is forwarded through the actual caller, including settlement
and the second begin on precisely the first call's returned budgets. -/
namespace Navier.Verification.GuardedRunCallerWorkAccounting

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.GuardedRunBegin
open Navier.Verification.GuardedRunCaller
open Navier.Verification.GuardedRunBeginWorkAccounting
open public_session_tests

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

def SessionBegan : SessionReport → Prop
  | .BeginRefused _ => False
  | _ => True

def Rebegan : SecondBeginReport → Prop
  | .Canceled => True
  | .Refused _ => False

def FirstWork (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (report : SessionReport) : Prop :=
  ∃ spent, Balance rhs afterRhs endpoint afterEndpoint spent ∧
    (SessionBegan report → spent = .endpoint)

/-- One actual begin supplies all returned RHS and endpoint values, through either batch and settlement. -/
theorem first_session_work (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (returned : SessionFields)
    (actual : first_session owner target limit fuel first second rhs endpoint polygon capture guards = ok returned) :
    FirstWork rhs returned.2.2.1 endpoint returned.2.2.2.1 returned.1.1 := by
  unfold first_session at actual
  obtain ⟨begun, called, actual⟩ := bind_returned _ _ _ actual
  rcases begun with ⟨begun, beginBack, reachedRhs, reachedEndpoint⟩
  obtain ⟨spent, paid, full⟩ := begin_work owner target limit fuel rhs reachedRhs endpoint reachedEndpoint
    begun beginBack called
  cases begun with
  | Err refusal =>
    simp only [GuardedBeginRefusal.into_parts, bind_tc_ok] at actual
    have same := Result.ok.inj actual
    subst returned
    exact ⟨spent, paid, fun impossible => False.elim impossible⟩
  | Ok run =>
    have spent_eq := full trivial
    subst spent
    obtain ⟨runFields, _, actual⟩ := bind_returned _ _ _ actual
    rcases runFields with ⟨outcome, runBack, afterPolygon, afterCapture, afterGuards⟩
    cases outcome with
    | Ready prepared remaining =>
      obtain ⟨settled, _, actual⟩ := bind_returned _ _ _ actual
      have same := Result.ok.inj actual
      subst returned
      exact ⟨.endpoint, paid, fun _ => rfl⟩
    | Pending retained stop =>
      obtain ⟨secondFields, _, actual⟩ := bind_returned _ _ _ actual
      rcases secondFields with ⟨outcome, secondBack, finalPolygon, finalCapture, finalGuards⟩
      obtain ⟨settled, _, actual⟩ := bind_returned _ _ _ actual
      have same := Result.ok.inj actual
      subst returned
      exact ⟨.endpoint, paid, fun _ => rfl⟩
    | Refused retained error =>
      obtain ⟨settled, _, actual⟩ := bind_returned _ _ _ actual
      have same := Result.ok.inj actual
      subst returned
      exact ⟨.endpoint, paid, fun _ => rfl⟩

structure PairWork (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (report : SessionPairReport) where
  middleRhs : reference.rhs.AuditBudget
  middleEndpoint : EndpointBudget
  first : Spend
  second : Spend
  first_balance : Balance rhs middleRhs endpoint middleEndpoint first
  second_balance : Balance middleRhs afterRhs middleEndpoint afterEndpoint second
  first_full : SessionBegan report.first → first = .endpoint
  second_full : Rebegan report.second → second = .endpoint

/-- The two actual begin calls debit the exact intermediate budgets returned by the first session. -/
theorem session_then_begin_work (owner : GuardedEpisode) (firstTarget secondTarget : F64)
    (limit : EndpointLimit) (fuel : Fuel) (first second : Slice GuardedRunInstruction)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (returned : PairFields)
    (actual : session_then_begin owner firstTarget secondTarget limit fuel first second rhs endpoint
      polygon capture guards = ok returned) :
    Nonempty (PairWork rhs returned.2.2.1 endpoint returned.2.2.2.1 returned.1) := by
  unfold session_then_begin at actual
  obtain ⟨firstFields, firstCall, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨firstSpend, firstBalance, firstFull⟩ := first_session_work owner firstTarget limit fuel first second
    rhs endpoint polygon capture guards firstFields firstCall
  rcases firstFields with ⟨⟨firstReport, firstFuel⟩, firstOwner, middleRhs, middleEndpoint,
    middlePolygon, middleCapture, middleGuards⟩
  obtain ⟨begun, beginCall, actual⟩ := bind_returned _ _ _ actual
  rcases begun with ⟨begun, beginBack, afterRhs, afterEndpoint⟩
  obtain ⟨secondSpend, secondBalance, secondFull⟩ := begin_work firstOwner secondTarget limit firstFuel
    middleRhs afterRhs middleEndpoint afterEndpoint begun beginBack beginCall
  cases begun with
  | Ok run =>
    have spent_eq := secondFull trivial
    subst secondSpend
    obtain ⟨canceled, _, actual⟩ := bind_returned _ _ _ actual
    have same := Result.ok.inj actual
    subst returned
    exact ⟨⟨middleRhs, middleEndpoint, firstSpend, .endpoint, firstBalance, secondBalance,
      firstFull, fun _ => rfl⟩⟩
  | Err refusal =>
    simp only [GuardedBeginRefusal.into_parts, bind_tc_ok] at actual
    have same := Result.ok.inj actual
    subst returned
    exact ⟨⟨middleRhs, middleEndpoint, firstSpend, secondSpend, firstBalance, secondBalance,
      firstFull, fun impossible => False.elim impossible⟩⟩

section Consequences

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem FirstWork.bounds (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (report : SessionReport)
    (work : FirstWork rhs afterRhs endpoint afterEndpoint report) :
    afterRhs.remaining.val ≤ rhs.remaining.val ∧ rhs.remaining.val ≤ afterRhs.remaining.val + 2 ∧
      afterEndpoint.remaining.val ≤ endpoint.remaining.val ∧
      endpoint.remaining.val ≤ afterEndpoint.remaining.val + 1 := by
  obtain ⟨spent, paid, _⟩ := work
  have bounds := spent.bounds
  have rhs_paid := paid.rhs_paid
  have endpoint_paid := paid.endpoint_paid
  omega

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem FirstWork.begun_paid (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (report : SessionReport)
    (work : FirstWork rhs afterRhs endpoint afterEndpoint report) (begun : SessionBegan report) :
    afterRhs.remaining.val + 2 = rhs.remaining.val ∧
      afterEndpoint.remaining.val + 1 = endpoint.remaining.val := by
  obtain ⟨spent, paid, full⟩ := work
  have same := full begun
  subst spent
  exact ⟨paid.rhs_paid, paid.endpoint_paid⟩

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem PairWork.total (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (report : SessionPairReport)
    (work : PairWork rhs afterRhs endpoint afterEndpoint report) :
    afterRhs.remaining.val + work.first.rhs + work.second.rhs = rhs.remaining.val ∧
      afterEndpoint.remaining.val + work.first.endpointCredits + work.second.endpointCredits =
        endpoint.remaining.val := by
  have firstRhs := work.first_balance.rhs_paid
  have secondRhs := work.second_balance.rhs_paid
  have firstEndpoint := work.first_balance.endpoint_paid
  have secondEndpoint := work.second_balance.endpoint_paid
  omega

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem PairWork.bounds (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (report : SessionPairReport)
    (work : PairWork rhs afterRhs endpoint afterEndpoint report) :
    afterRhs.remaining.val ≤ rhs.remaining.val ∧ rhs.remaining.val ≤ afterRhs.remaining.val + 4 ∧
      afterEndpoint.remaining.val ≤ endpoint.remaining.val ∧
      endpoint.remaining.val ≤ afterEndpoint.remaining.val + 2 := by
  have total := work.total rhs afterRhs endpoint afterEndpoint report
  have firstBound := work.first.bounds
  have secondBound := work.second.bounds
  omega

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem PairWork.both_paid (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (report : SessionPairReport)
    (work : PairWork rhs afterRhs endpoint afterEndpoint report)
    (first : SessionBegan report.first) (second : Rebegan report.second) :
    afterRhs.remaining.val + 4 = rhs.remaining.val ∧
      afterEndpoint.remaining.val + 2 = endpoint.remaining.val := by
  have total := work.total rhs afterRhs endpoint afterEndpoint report
  rw [work.first_full first, work.second_full second] at total
  change afterRhs.remaining.val + 2 + 2 = rhs.remaining.val ∧
    afterEndpoint.remaining.val + 1 + 1 = endpoint.remaining.val at total
  omega

end Consequences
end Navier.Verification.GuardedRunCallerWorkAccounting
