import Aeneas

/-! Acceptance lemmas for the extracted fracture replay. -/

namespace Max.CollectiveFracture.ReplayLogic

open Aeneas.Std Result ControlFlow

set_option autoImplicit false

universe u v

/-- Every successful loop exit satisfies the invariant's postcondition. -/
theorem loop_accept {S : Type u} {T : Type v} (body : S → Result (ControlFlow S T))
    (invariant : S → Prop) (post : T → Prop)
    (step : ∀ s, invariant s → ∀ flow, body s = ok flow →
      match flow with
      | cont next => invariant next
      | done out => post out) :
    ∀ s, invariant s → ∀ out, loop body s = ok out → post out := by
  apply loop.fixpoint_induct body (fun f => ∀ s, invariant s → ∀ out, f s = ok out → post out)
  · apply Lean.Order.admissible_pi
    intro s
    apply Lean.Order.admissible_pi
    intro _
    apply Lean.Order.admissible_pi
    intro out
    apply Lean.Order.admissible_apply (fun _ r => r = ok out → post out)
    apply Lean.Order.admissible_flatOrder
    intro h
    cases h
  · intro recur ih s hs out run
    cases h : body s with
    | ok flow =>
      have facts := step s hs flow h
      cases flow with
      | cont next => exact ih next facts out (by simpa [h] using run)
      | done value =>
        obtain rfl : value = out := by simpa [h] using run
        exact facts
    | fail error => simp [h] at run
    | div => simp [h] at run

theorem bind_accept {A B : Type u} {act : Result A} {k : A → Result B}
    {out : B} (run : (act >>= k) = ok out) : ∃ value, act = ok value ∧ k value = ok out := by
  cases act <;> simp_all

theorem add_value {a b c : Usize} (run : a + b = ok c) : c.val = a.val + b.val := by
  have h := UScalar.add_equiv a b
  rw [run] at h
  exact h.2.1

theorem mul_value {a b c : Usize} (run : a * b = ok c) : c.val = a.val * b.val := by
  have h := UScalar.mul_equiv a b
  change UScalar.mul a b = ok c at run
  rw [run] at h
  exact h.2.1

theorem sub_values {a b c : Usize} (run : a - b = ok c) :
    b.val ≤ a.val ∧ a.val = c.val + b.val := by
  have h := UScalar.sub_equiv a b
  rw [run] at h
  exact ⟨h.1, h.2.1⟩

theorem read_value {A : Type u} {s : Slice A} {i : Usize} {out : A}
    (run : s.index_usize i = ok out) : s.val[i.val]? = some out := by
  unfold Slice.index_usize at run
  cases h : s.val[i.val]? <;> simp_all

def okPost {A B : Type u} (post : A → Prop) : Aeneas.Std.core.result.Result A B → Prop
  | .Ok out => post out
  | .Err _ => True

theorem extend_prefix {fact : Nat → Prop} {i next : Nat} (step : next = i + 1)
    (before : ∀ j < i, fact j) (here : fact i) : ∀ j < next, fact j := by
  intro j hj
  by_cases eq : j = i
  · simpa only [eq] using here
  · exact before j (by omega)

end Max.CollectiveFracture.ReplayLogic
