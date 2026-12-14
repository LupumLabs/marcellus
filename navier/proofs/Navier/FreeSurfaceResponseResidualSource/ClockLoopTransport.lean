import Navier.FreeSurfaceResponseResidualSource.ClockWordTransport

/-! Bounded loop simulation for explicit source-call transport. A returning
reference call is obtained from its proved WP before this lemma is used; no
caller availability premise enters the clock contract. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.FreeSurfaceResponseResidualSource.ClockLoopTransport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open ClockWordTransport (mapResult)

theorem map_comp {A B C : Type} (f : A → B) (g : B → C) (input : Result A) :
    mapResult g (mapResult f input) = mapResult (g ∘ f) input := by
  cases input <;> rfl

theorem map_id {A : Type} (input : Result A) : mapResult id input = input := by
  cases input <;> rfl

theorem map_success {A B : Type} (f : A → B) (input : Result A) (output : B)
    (mapped : mapResult f input = ok output) :
    ∃ value, input = ok value ∧ f value = output := by
  cases input <;> simp_all [mapResult]

def mapFlow {A B C D : Type} (state : A → C) (output : B → D) :
    ControlFlow A B → ControlFlow C D
  | .cont next => .cont (state next)
  | .done value => .done (output value)

private theorem loop_return {A B : Type} (body : A → Result (ControlFlow A B))
    (state : A) (output : B) (called : loop body state = ok output) :
    ∃ flow, body state = ok flow ∧
      (match flow with | .done value => value = output | .cont next => loop body next = ok output) := by
  rw [loop] at called
  cases current : body state with
  | fail _ => simp only [current] at called; cases called
  | div => simp only [current] at called; cases called
  | ok flow =>
    refine ⟨flow, rfl, ?_⟩
    cases flow <;> simpa only [current, Result.ok.injEq] using called

/-- A well-founded actual loop preserves the exact result of a source-linked
reference loop. Both loop bodies, not just their final values, are linked. -/
theorem simulate {A B C D : Type}
    (stateMap : A → C) (outputMap : B → D)
    (sourceBody : A → Result (ControlFlow A B))
    (referenceBody : C → Result (ControlFlow C D))
    (good : A → Prop) (measure : A → Nat)
    (body_call : ∀ state, good state →
      mapResult (mapFlow stateMap outputMap) (sourceBody state) = referenceBody (stateMap state))
    (progress : ∀ state next, good state → sourceBody state = ok (.cont next) →
      good next ∧ measure next < measure state)
    (initial : A) (valid : good initial) (output : D)
    (reference_call : loop referenceBody (stateMap initial) = ok output) :
    loop sourceBody initial ⦃ returned => outputMap returned = output ⦄ := by
  apply loop.spec_decr_nat
    (measure := measure)
    (inv := fun state => good state ∧ loop referenceBody (stateMap state) = ok output)
    (post := fun returned => outputMap returned = output)
    (body := sourceBody) (x := initial)
  · intro state invariant
    obtain ⟨reference_flow, reference_body_call, remaining⟩ :=
      loop_return referenceBody (stateMap state) output invariant.2
    have mapped := body_call state invariant.1
    rw [reference_body_call] at mapped
    obtain ⟨flow, actual_body_call, same⟩ := map_success _ _ _ mapped
    rw [actual_body_call, spec_ok]
    cases flow with
    | done value =>
      subst reference_flow
      exact remaining
    | cont next =>
      subst reference_flow
      obtain ⟨next_valid, decreases⟩ := progress state next invariant.1 actual_body_call
      exact ⟨⟨next_valid, remaining⟩, decreases⟩
  · exact ⟨valid, reference_call⟩

end Navier.FreeSurfaceResponseResidualSource.ClockLoopTransport
