import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Installation by the actual consuming commit, including its bounded history. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetailSource.Commit

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response
open ArrayFacts

def copied (receipt : Receipt) (steps : U64) : detail.CommitHistory where
  «parameters» := receipt.operator.«parameters»
  order := receipt.operator.order
  source := receipt.source
  stages := receipt.stages
  start := receipt.start
  duration := receipt.duration
  stage_times := receipt.stage_times
  method := receipt.method
  start_load := receipt.start_load
  end_load := receipt.end_load
  steps
  surviving := receipt.operator.order

theorem history_call (receipt : Receipt) (steps : U64) :
    detail.CommitHistory.new receipt steps = ok (copied receipt steps) := rfl

theorem physical_payload (receipt : Receipt) (steps : U64) :
    (copied receipt steps).«parameters» = receipt.operator.«parameters» ∧
      (copied receipt steps).order = receipt.operator.order ∧
      (copied receipt steps).source = receipt.source ∧
      (copied receipt steps).stages = receipt.stages ∧
      (copied receipt steps).start = receipt.start ∧
      (copied receipt steps).duration = receipt.duration ∧
      (copied receipt steps).stage_times = receipt.stage_times ∧
      (copied receipt steps).method = receipt.method ∧
      (copied receipt steps).start_load = receipt.start_load ∧
      (copied receipt steps).end_load = receipt.end_load := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem surviving_reset (receipt : Receipt) (steps : U64) :
    (copied receipt steps).surviving = receipt.operator.order ∧
      (copied receipt steps).steps = steps := ⟨rfl, rfl⟩

theorem diagnostics_irrelevant (receipt : Receipt) (steps : U64) (diagnostics : measure.Diagnostics) :
    copied {receipt with diagnostics := diagnostics} steps = copied receipt steps := rfl

def endpointIndex : Method → Fin 2 | .BackwardEuler => ⟨0, by decide⟩ | .RadauIIA => ⟨1, by decide⟩

def endpoint (receipt : Receipt) : Array ModeCoefficients 3#usize :=
  entry receipt.stages (endpointIndex receipt.method)

def endpointTime (receipt : Receipt) : F64 :=
  entry receipt.stage_times (endpointIndex receipt.method)

def stageWord : Method → Usize | .BackwardEuler => 1#usize | .RadauIIA => 2#usize
def endpointWord : Method → Usize | .BackwardEuler => 0#usize | .RadauIIA => 1#usize

theorem stages_call (method : Method) : Method.stages method = ok (stageWord method) := by
  cases method <;> rfl

theorem endpoint_sub (method : Method) : stageWord method - 1#usize = ok (endpointWord method) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := stageWord method) (y := 1#usize) (by cases method <;> simp [stageWord]))
  have same : result = endpointWord method := by
    apply UScalar.eq_imp
    cases method <;> simpa [stageWord, endpointWord] using value.1
  simpa only [same] using called

theorem endpoint_call (receipt : Receipt) : Receipt.endpoint receipt = ok (endpoint receipt) := by
  simp only [Receipt.endpoint, stages_call, bind_tc_ok, endpoint_sub]
  cases method : receipt.method <;>
    simp [endpointWord, entry_call, endpoint, endpointIndex, method]
  all_goals rfl

theorem endpoint_time_call (receipt : Receipt) :
    Array.index_usize receipt.stage_times (endpointWord receipt.method) = ok (endpointTime receipt) := by
  cases method : receipt.method <;>
    simp [endpointWord, entry_call, endpointTime, endpointIndex, method]
  all_goals rfl

def increment (steps : U64) (below : steps.val < U64.max) : U64 :=
  U64.ofNatCore (steps.val + 1) (by scalar_tac)

theorem increment_call (steps : U64) (below : steps.val < U64.max) :
    steps + 1#u64 = ok (increment steps below) := by
  obtain ⟨next, called, value⟩ := spec_imp_exists
    (U64.add_spec (x := steps) (y := 1#u64) (by scalar_tac))
  have same : next = increment steps below := UScalar.eq_imp _ _ value
  simpa only [same] using called

def committed (prepared : Prepared) (below : prepared.state.steps.val < U64.max) : Prepared :=
  {prepared with state := {prepared.state with
    values := endpoint prepared.receipt
    time := endpointTime prepared.receipt
    steps := increment prepared.state.steps below
    history := some (copied prepared.receipt (increment prepared.state.steps below))}}

theorem commit_call (prepared : Prepared) (below : prepared.state.steps.val < U64.max) :
    Prepared.commit prepared = ok (prepared.receipt, committed prepared below) := by
  simp only [Prepared.commit, endpoint_call, stages_call, endpoint_sub, bind_tc_ok,
    endpoint_time_call, increment_call prepared.state.steps below, history_call]
  rfl

theorem installed_endpoint_history (prepared : Prepared) (below : prepared.state.steps.val < U64.max) :
    (committed prepared below).state.values = endpoint prepared.receipt ∧
      (committed prepared below).state.time = endpointTime prepared.receipt ∧
      (committed prepared below).state.steps.val = prepared.state.steps.val + 1 ∧
      (committed prepared below).state.history =
        some (copied prepared.receipt (increment prepared.state.steps below)) ∧
      (committed prepared below).state.operator = prepared.state.operator ∧
      (committed prepared below).receipt = prepared.receipt := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navier.FreeSurfaceResponseDetailSource.Commit
