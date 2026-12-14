import Navier.EvolutionSource.Funs
import Navier.Verification.AuditedEvolution

/-! Request admission and calls retain the complete generated owner. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result
open NavierSource
open NavierEvolutionSource.hybrid.evolution

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]

abbrev Decision := core.result.Result Receipt Refusal

def owner (source : Owner) : Navier.Verification.AuditedEvolution.Owner :=
  ⟨source.simulation, source.rhs, source.endpoint, source.release⟩

def Admitted : Request → Prop
  | .Release => True
  | .Delay _ limit => ∃ word,
      NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
        word = ok (.Ok limit)

theorem apply_fuel (source target : Owner) (request : Request) (decision : Decision)
    (actual : Owner.apply source request = ok (decision, target)) : target.fuel = source.fuel := by
  cases request with
  | Delay horizon limit =>
    unfold Owner.apply at actual
    simp! only [NavierEvolutionSource.hybrid.horizon.Horizon.value, bind_tc_ok] at actual
    cases called : NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited
      source.simulation horizon limit source.rhs source.endpoint with
    | fail error => simp! [called, NavierEvolutionSource.hybrid.Simulation.advance_until_audited] at actual
    | div => simp! [called, NavierEvolutionSource.hybrid.Simulation.advance_until_audited] at actual
    | ok value =>
      rcases value with ⟨result, simulation, rhs, endpoint⟩
      cases result <;>
        simp! only [NavierEvolutionSource.hybrid.Simulation.advance_until_audited, called, bind_tc_ok,
          Result.ok.injEq, Prod.mk.injEq] at actual <;>
        exact actual.2 ▸ rfl
  | Release =>
    unfold Owner.apply at actual
    cases called : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited
      source.simulation source.release with
    | fail error => simp! [called, NavierEvolutionSource.hybrid.audit.Simulation.release_audited] at actual
    | div => simp! [called, NavierEvolutionSource.hybrid.audit.Simulation.release_audited] at actual
    | ok value =>
      rcases value with ⟨result, simulation, release⟩
      cases result <;>
        simp! only [NavierEvolutionSource.hybrid.audit.Simulation.release_audited, called, bind_tc_ok,
          Result.ok.injEq, Prod.mk.injEq] at actual <;>
        exact actual.2 ▸ rfl

noncomputable def receiptRadius : Receipt → NNReal
  | .Delayed _ _ report => Arithmetic.OwnedEndpoint.radius report
  | .Released _ _ report => ReleaseEndpoint.radius report

noncomputable def decisionRadius : Decision → NNReal
  | .Ok receipt => receiptRadius receipt
  | .Err _ => 0

theorem apply_history (ring : Navier.Endpoint.Ring) (source target : Owner) (request : Request)
    (decision : Decision) (admitted : Admitted request)
    (shape : Navier.Verification.AuditedEvolution.Shaped ring (owner source))
    (actual : Owner.apply source request = ok (decision, target)) :
    ∃ action, Nonempty (Navier.Verification.AuditedEvolution.Call ring
      (owner source) action (decisionRadius decision) (owner target)) := by
  cases request with
  | Delay horizon limit =>
    unfold Owner.apply at actual
    simp! only [NavierEvolutionSource.hybrid.horizon.Horizon.value, bind_tc_ok,
      NavierEvolutionSource.hybrid.Simulation.advance_until_audited] at actual
    cases called : NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited
      source.simulation horizon limit source.rhs source.endpoint with
    | fail error => simp! [called] at actual
    | div => simp! [called] at actual
    | ok value =>
      rcases value with ⟨result, simulation, rhs, endpoint⟩
      cases result with
      | Ok receipt =>
        rcases receipt with ⟨retired, acceptance, report⟩
        simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl⟩
        obtain ⟨word, valid⟩ := admitted
        exact ⟨_, ⟨.delayed (owner source) simulation rhs endpoint horizon word limit
          (retired, acceptance, report) valid called⟩⟩
      | Err error =>
        simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl⟩
        exact ⟨_, ⟨.delay_refused (owner source) simulation rhs endpoint horizon limit error called⟩⟩
  | Release =>
    unfold Owner.apply at actual
    simp! only [NavierEvolutionSource.hybrid.audit.Simulation.release_audited] at actual
    cases called : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited
      source.simulation source.release with
    | fail error => simp! [called] at actual
    | div => simp! [called] at actual
    | ok value =>
      rcases value with ⟨result, simulation, release⟩
      cases result with
      | Ok receipt =>
        rcases receipt with ⟨retired, acceptance, report⟩
        simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl⟩
        obtain ⟨action, call⟩ := Navier.Verification.AuditedEvolution.released_call ring (owner source)
          simulation release (retired, acceptance, report) shape called
        exact ⟨action, call⟩
      | Err error =>
        simp! only [called, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl⟩
        exact ⟨_, ⟨.release_refused (owner source) simulation release error called⟩⟩

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.apply_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.apply_fuel

/-- info: 'Navier.SourceProofs.Evolution.apply_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.apply_history
