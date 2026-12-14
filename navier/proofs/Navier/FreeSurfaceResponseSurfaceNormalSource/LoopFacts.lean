import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! Successful-call induction for the actual Aeneas loop. Checked arithmetic
may refuse; only returning continuations need to preserve the invariant. -/

open Aeneas Aeneas.Std Result

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

set_option autoImplicit false
set_option warningAsError true

theorem step {A B : Type} (body : A → Result (ControlFlow A B))
    (state : A) (output : B) (actual : loop body state = ok output) :
    ∃ flow, body state = ok flow ∧
      (match flow with | .done value => value = output | .cont next => loop body next = ok output) := by
  rw [loop] at actual
  cases current : body state with
  | fail _ => simp only [current] at actual; cases actual
  | div => simp only [current] at actual; cases actual
  | ok flow =>
    refine ⟨flow, rfl, ?_⟩
    cases flow <;> simpa only [current, Result.ok.injEq] using actual

theorem successful {A B : Type} (body : A → Result (ControlFlow A B))
    (invariant : A → Prop) (measure : A → Nat) (post : B → Prop)
    (preserves : ∀ state next, invariant state → body state = ok (.cont next) →
      invariant next ∧ measure next < measure state)
    (finishes : ∀ state output, invariant state → body state = ok (.done output) → post output)
    (state : A) (valid : invariant state) (output : B) (actual : loop body state = ok output) :
    post output := by
  generalize magnitude : measure state = size
  induction size using Nat.strong_induction_on generalizing state with
  | h size recurse =>
    obtain ⟨flow, called, remaining⟩ := step body state output actual
    cases flow with
    | done value =>
      subst value
      exact finishes state output valid called
    | cont next =>
      obtain ⟨next_valid, smaller⟩ := preserves state next valid called
      exact recurse (measure next) (by omega) next next_valid remaining rfl

end Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
