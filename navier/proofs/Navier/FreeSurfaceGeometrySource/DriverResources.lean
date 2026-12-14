import Navier.FreeSurfaceGeometrySource.DriverTotal
import Navier.FreeSurfaceGeometrySource.AdvanceAccounting

/-! Actual driver accounting. Continuing search uses at most one node's cost
per inspected node; a final failed active call fits the remaining node slot.
An exhausted final entry costs zero. Published results perform bounded no-ops. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.DriverResources

open free_surface.geometry Arithmetic SearchMeaning State

def Cost (base : Meter) (limits : free_surface.geometry.Limits) (meter : Meter)
    (state : search.Search) (outcome : Option Outcome) : Prop :=
  match outcome with
  | none => state.inspected.val ≤ limits.nodes.val ∧
    Accounting.Bound base meter (4*state.inspected.val) state.inspected.val
      (3*state.inspected.val) (9*state.inspected.val)
  | some _ => Accounting.Bound base meter (4*limits.nodes.val) limits.nodes.val
    (3*limits.nodes.val) (9*limits.nodes.val)

def ForResult (base : Meter) (limits : free_surface.geometry.Limits) (meter : Meter)
    (state : search.Search) (returned : core.result.Result (Option Outcome) GeometryRefusal) : Prop :=
  match returned with
  | .Ok none => Cost base limits meter state none
  | _ => Accounting.Bound base meter (4*limits.nodes.val) limits.nodes.val
    (3*limits.nodes.val) (9*limits.nodes.val)

theorem cap {base meter : Meter} {limits : free_surface.geometry.Limits}
    {state : search.Search} {outcome : Option Outcome} (cost : Cost base limits meter state outcome) :
    Accounting.Bound base meter (4*limits.nodes.val) limits.nodes.val (3*limits.nodes.val) (9*limits.nodes.val) := by
  cases outcome with
  | some outcome => exact cost
  | none =>
    have inspectedBound := cost.1
    exact Accounting.weaken cost.2 (by omega) inspectedBound (by omega) (by omega)

theorem advance_cost {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {state next : search.Search} {base meter after : Meter} {observed : Bool}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (invariant : Invariant query state) (limitsSound : Limits.Sound limits)
    (before : Cost base limits meter state none)
    (called : search.advance query limits rates state meter observed = ok (returned, next, after)) :
    ForResult base limits after next returned := by
  have action := AdvanceAccounting.bound_and_progress invariant limitsSound called
  by_cases exhausted : state.inspected >= limits.nodes
  · simp only [search.advance, if_pos exhausted, search.unresolved, bind_tc_ok,
      Result.ok.injEq, Prod.mk.injEq] at called
    rcases called with ⟨sameResult, sameState, sameMeter⟩
    cases sameResult
    cases sameState
    cases sameMeter
    exact cap before
  · have active : AdvanceAccounting.active state limits = 1 := by
      simp only [AdvanceAccounting.active, if_neg exhausted]
    have nodeCost := action.1
    rw [active] at nodeCost
    have combined := Accounting.transitive before.2 nodeCost
    have room : state.inspected.val+1 ≤ limits.nodes.val := by scalar_tac
    cases returned with
    | Err reason =>
      exact Accounting.weaken combined (by omega) (by omega) (by omega) (by omega)
    | Ok outcome =>
      cases outcome with
      | some outcome =>
        exact Accounting.weaken combined (by omega) (by omega) (by omega) (by omega)
      | none =>
        have progress := action.2 rfl
        refine ⟨by omega, ?_⟩
        convert combined using 1 <;> omega

def BodyCost (base : Meter) (limits : free_surface.geometry.Limits)
    (returned : ControlFlow DriverTotal.Frame (Meter × search.Search × Option Outcome)) : Prop :=
  match returned with
  | .done (meter, state, outcome) => Cost base limits meter state outcome
  | .cont (_, meter, state, outcome) => Cost base limits meter state outcome

theorem body_cost {query : Query} {limits : free_surface.geometry.Limits} {rates : kernel.Rates}
    {iterator : DriverRange.Iterator} {base meter : Meter} {state : search.Search}
    {cancellation : Option free_surface.response.Cancellation} {outcome : Option Outcome}
    {returned : ControlFlow DriverTotal.Frame (Meter × search.Search × Option Outcome)}
    (limitsSound : Limits.Sound limits) (before : LoopBody.Running query state outcome)
    (cost : Cost base limits meter state outcome)
    (called : search.run_loop.body query.graph query.words query.ray query.requirements limits cancellation rates
      iterator meter state outcome = ok returned) : BodyCost base limits returned := by
  simp only [search.run_loop.body] at called
  obtain ⟨pair, nextCall, tail⟩ := Flow.bind_success called
  rcases pair with ⟨item, nextIterator⟩
  cases item with
  | none =>
    change (ok (.done (meter, state, outcome)) : Result _) = ok returned at tail
    cases Result.ok.inj tail
    exact cost
  | some item =>
    cases outcome with
    | some published =>
      change (ok (.cont (nextIterator, meter, state, some published)) : Result _) = ok returned at tail
      cases Result.ok.inj tail
      exact cost
    | none =>
      change (do let observed ← Work.observe { meter, cancellation }; _) = (ok returned : Result _) at tail
      obtain ⟨observed, observationCall, tail⟩ := Flow.bind_success tail
      obtain ⟨triple, advanceCall, tail⟩ := Flow.bind_success tail
      rcases triple with ⟨result, nextState, nextMeter⟩
      have nextCost := advance_cost before limitsSound cost advanceCall
      cases result with
      | Err reason =>
        change (do let refused ← search.unresolved (.Refused reason) nextState.«prefix» nextState.existence; _) = (ok returned : Result _) at tail
        simp only [search.unresolved, bind_tc_ok] at tail
        cases Result.ok.inj tail
        exact nextCost
      | Ok nextOutcome =>
        change (ok (.cont (nextIterator, nextMeter, nextState, nextOutcome)) : Result _) = ok returned at tail
        cases Result.ok.inj tail
        cases nextOutcome <;> exact nextCost

theorem loop_total (query : Query) (limits : free_surface.geometry.Limits) (rates : kernel.Rates)
    (cancellation : Option free_surface.response.Cancellation) (base : Meter) (frame : DriverTotal.Frame)
    (facts : Facts query) (limitsSound : Limits.Sound limits) (ratesSound : Rates.Sound query.graph query.words rates)
    (observations : DriverTotal.ObservationTotal cancellation) (ready : DriverTotal.Ready query frame)
    (cost : Cost base limits frame.2.1 frame.2.2.1 frame.2.2.2) :
    ∃ returned, search.run_loop frame.1 query.graph query.words query.ray query.requirements limits frame.2.1
      cancellation rates frame.2.2.1 frame.2.2.2 = ok returned ∧
      LoopBody.Running query returned.2.1 returned.2.2 ∧ Cost base limits returned.1 returned.2.1 returned.2.2 := by
  have termination : search.run_loop frame.1 query.graph query.words query.ray query.requirements limits frame.2.1
      cancellation rates frame.2.2.1 frame.2.2.2 ⦃ returned =>
        LoopBody.Running query returned.2.1 returned.2.2 ∧ Cost base limits returned.1 returned.2.1 returned.2.2 ⦄ := by
    unfold search.run_loop
    apply loop.spec_decr_nat DriverTotal.measure
      (fun current : DriverTotal.Frame => DriverTotal.Ready query current ∧
        Cost base limits current.2.1 current.2.2.1 current.2.2.2)
      (fun (returned : Meter × search.Search × Option Outcome) =>
        LoopBody.Running query returned.2.1 returned.2.2 ∧ Cost base limits returned.1 returned.2.1 returned.2.2)
    · intro current admitted
      rcases current with ⟨iterator, meter, state, outcome⟩
      dsimp only [DriverTotal.Frame]
      obtain ⟨returned, actualCall, post⟩ := spec_imp_exists
        (DriverTotal.body_spec query limits rates cancellation (iterator, meter, state, outcome)
          facts limitsSound ratesSound observations admitted.1)
      have nextCost := body_cost limitsSound admitted.1.2 admitted.2 actualCall
      rw [actualCall]
      cases returned with
      | done result => exact ⟨post, nextCost⟩
      | cont next => exact ⟨⟨post.1, nextCost⟩, post.2⟩
    · exact ⟨ready, cost⟩
  exact spec_imp_exists termination

#print axioms advance_cost
#print axioms body_cost
#print axioms loop_total

end Navier.FreeSurfaceGeometrySource.DriverResources
