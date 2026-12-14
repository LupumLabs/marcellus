import Aeneas

/-! Inversion rules for successful Aeneas executions of checked arithmetic and loops. -/

namespace Navier.CheckedLoop

open Aeneas Aeneas.Std Result ControlFlow

set_option autoImplicit false
set_option warningAsError true

theorem bind_ok_of_ok {α β : Type} {first : Result α} {rest : α → Result β} {out : β}
    (run : (first >>= rest) = ok out) :
    ∃ x, first = ok x ∧ rest x = ok out := by
  cases first <;> simp_all

/-- Invariant rule for an observed return, including early exits. -/
theorem loop_of_ok {α β : Type} {body : α → Result (ControlFlow α β)}
    {start : α} {out : β} (run : loop body start = ok out) (inv : α → Prop)
    (init : inv start) {post : Prop}
    (step : ∀ state, inv state → ∀ flow, body state = ok flow →
      match flow with
      | cont next => inv next
      | done result => result = out → post) : post := by
  suffices ∀ state, inv state → loop body state = ok out → post from this start init run
  apply loop.fixpoint_induct (body := body)
    (motive := fun f => ∀ state, inv state → f state = ok out → post)
  · apply Lean.Order.admissible_pi
    intro state
    apply Lean.Order.admissible_pi
    intro _
    apply Lean.Order.admissible_apply (P := fun (_ : α) (r : Result β) => r = ok out → post) state
    apply Lean.Order.admissible_flatOrder
    simp
  · intro f ih state prior called
    cases call : body state with
    | fail err => simp [call] at called
    | div => simp [call] at called
    | ok flow =>
      have h := step state prior flow call
      cases flow with
      | cont next => exact ih next h (by simpa only [call] using called)
      | done result => exact h (by simpa only [call, Result.ok.injEq] using called)

theorem unsigned {ty : UScalarTy} {x : ℕ} {out : UScalar ty}
    (run : UScalar.tryMk ty x = ok out) : out.val = x := by
  have h := UScalar.tryMk_eq ty x
  rw [run] at h
  exact h.1

end Navier.CheckedLoop
