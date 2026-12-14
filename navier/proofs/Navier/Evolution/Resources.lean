import Navier.Evolution.Run
import Navier.Endpoint.Cost
import Navier.Release.Cost

/-! Resource balances telescope over the actual generated calls, including terminal refusal. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result NavierSource
open NavierEvolutionSource.hybrid.evolution

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]

inductive Resource where
  | attempts | accepted | firings | rhs | endpoint | release
  deriving DecidableEq

def balance (owner : Owner) : Resource → Nat
  | .attempts => owner.simulation.budget.attempts.val
  | .accepted => owner.simulation.budget.accepted.val
  | .firings => owner.simulation.gate.state.remaining.val
  | .rhs => owner.rhs.remaining.val
  | .endpoint => owner.endpoint.remaining.val
  | .release => owner.release.remaining.val

def receiptCost : Receipt → Resource → Nat
  | .Delayed .., .attempts | .Delayed .., .accepted | .Delayed .., .endpoint => 1
  | .Delayed .., .rhs => 2
  | .Released .., .firings | .Released .., .release => 1
  | _, _ => 0

def refusalBound : Refusal → Resource → Nat
  | .Delay _, .attempts | .Delay _, .endpoint | .Release _, .release => 1
  | .Delay _, .rhs => 2
  | _, _ => 0

def terminationBound : Termination → Resource → Nat
  | .Refused error => refusalBound error
  | _ => fun _ => 0

def costs (receipts : List Receipt) (resource : Resource) : Nat :=
  (receipts.map fun receipt => receiptCost receipt resource).sum

def decisionCost : Decision → Resource → Nat
  | .Ok receipt => receiptCost receipt
  | .Err _ => fun _ => 0

def decisionBound : Decision → Resource → Nat
  | .Ok _ => fun _ => 0
  | .Err error => refusalBound error

omit [PublicOperations] [NavierReleaseCallerSource.Operations] in
theorem balance_fuel (source : Owner) (credit : hybrid.program.Fuel) (resource : Resource) :
    balance { source with fuel := credit } resource = balance source resource := by
  cases resource <;> rfl

theorem apply_resources (source target : Owner) (request : Request) (decision : Decision)
    (actual : Owner.apply source request = ok (decision, target)) (resource : Resource) :
    balance target resource + decisionCost decision resource ≤ balance source resource ∧
      balance source resource ≤ balance target resource + decisionCost decision resource + decisionBound decision resource := by
  cases request with
  | Delay horizon limit =>
    unfold Owner.apply at actual
    simp! only [NavierEvolutionSource.hybrid.horizon.Horizon.value, bind_tc_ok,
      NavierEvolutionSource.hybrid.Simulation.advance_until_audited] at actual
    cases called : NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited
        source.simulation horizon limit source.rhs source.endpoint <;>
      simp! only [called, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i called_value
    rcases called_value with ⟨result, simulation, rhs, endpoint⟩
    cases result with
    | Ok receipt =>
      rcases receipt with ⟨retired, acceptance, report⟩
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      obtain ⟨attempts, accepted, gate, rhs_cost, endpoint_cost⟩ := EndpointCost.committed_success _ _ _ _ _ _ _ _ _ called
      cases resource <;> simp only [balance, decisionCost, receiptCost, decisionBound, gate] <;> omega
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      obtain ⟨accepted, gate, attempts_lower, attempts_upper, rhs_lower, rhs_upper, endpoint_lower, endpoint_upper⟩ :=
        EndpointCost.committed_refusal _ _ _ _ _ _ _ _ _ called
      cases resource <;> simp only [balance, decisionCost, decisionBound, refusalBound, accepted, gate] <;> omega
  | Release =>
    unfold Owner.apply at actual
    simp! only [NavierEvolutionSource.hybrid.audit.Simulation.release_audited] at actual
    cases called : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source.simulation source.release <;>
      simp! only [called, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i called_value
    rcases called_value with ⟨result, simulation, release⟩
    cases result with
    | Ok receipt =>
      rcases receipt with ⟨retired, acceptance, report⟩
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      obtain ⟨_, _, _, _, _, _, delay_budget, firings, audit⟩ := CommittedRelease.installed _ _ _ _ _ called
      cases resource <;> simp only [balance, decisionCost, receiptCost, decisionBound, delay_budget] <;> omega
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      obtain ⟨delay_budget, firings, lower, upper⟩ := ReleaseCost.committed_refusal _ _ _ _ _ called
      cases resource <;> simp only [balance, decisionCost, decisionBound, refusalBound, delay_budget, firings] <;> omega

omit [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations] in
theorem ordinary_bound (termination : Termination) (ordinary : refusalCost termination = 0) (resource : Resource) :
    terminationBound termination resource = 0 := by
  cases termination <;> simp_all only [refusalCost, terminationBound, reduceCtorEq]

theorem Run.resources {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec Request}
    {before : Cursor C} {returned : Returned} (history : Run cancel source before returned) (resource : Resource) :
    balance returned.1 resource + costs returned.2.1.val resource ≤ balance before.1 resource + costs before.2.2.val resource ∧
      balance before.1 resource + costs before.2.2.val resource ≤
        balance returned.1 resource + costs returned.2.1.val resource + terminationBound returned.2.2 resource := by
  induction history with
  | stopped actual =>
    obtain ⟨stop⟩ := body_returned cancel source _ _ actual
    cases stop with
    | idle termination ordinary => simp only [ordinary_bound termination ordinary resource, Nat.add_zero, le_refl, and_self]
    | refused request error target credit indexed called charged =>
      have bounded := apply_resources _ _ _ _ called resource
      simp only [decisionCost, decisionBound, balance_fuel, Nat.add_zero] at bounded
      simp only [terminationBound]
      omega
  | continued actual rest ih =>
    obtain ⟨step⟩ := body_returned cancel source _ _ actual
    have bounded := apply_resources _ _ _ _ step.called resource
    simp only [decisionCost, decisionBound, balance_fuel, Nat.add_zero] at bounded
    have appended := congrArg (fun receipts => costs receipts resource) step.published
    simp only [costs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] at appended
    simp only [costs] at ih ⊢
    omega

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.apply_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.apply_resources

/-- info: 'Navier.SourceProofs.Evolution.Run.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Run.resources
