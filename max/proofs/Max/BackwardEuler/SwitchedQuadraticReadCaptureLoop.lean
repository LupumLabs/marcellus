import Aeneas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Successful paths through captured loops and scalar operations -/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std Result ControlFlow

set_option autoImplicit false

theorem bind_ok_iff {A B : Type} {m : Result A} {f : A → Result B} {b : B} :
    (m >>= f) = ok b ↔ ∃ a, m = ok a ∧ f a = ok b := by
  cases m <;> simp

/-- In a successful scalar read, the claimed index is in bounds and the
captured word is the supplied slice entry. -/
theorem index_of_ok {A : Type*} {s : Slice A} {i : Usize} {x : A}
    (h : s.index_usize i = ok x) : s.val[i.val]? = some x := by
  change (match s.val[i.val]? with
    | none => Result.fail .arrayOutOfBounds | some a => ok a) = ok x at h
  cases e : s.val[i.val]? <;> simp_all

/-- Total integer decoding of one numerator slot. Successful native indexing
identifies the slot with the returned signed word. -/
def wordAt (s : Slice I128) (k : ℕ) : ℤ := (s.val[k]?.map IScalar.val).getD 0

theorem wordAt_of_index {s : Slice I128} {i : Usize} {x : I128}
    (h : s.index_usize i = ok x) : wordAt s i.val = x.val := by
  simp [wordAt, index_of_ok h]

theorem usize_add_of_ok {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have spec := UScalar.add_equiv x y
  rw [h] at spec
  exact spec.2.1

theorem usize_mul_of_ok {x y z : Usize} (h : x * y = ok z) : z.val = x.val * y.val := by
  have spec := UScalar.mul_equiv x y
  change UScalar.mul x y = _ at h
  rw [h] at spec
  exact spec.2.1

theorem usize_div_of_ok {x y z : Usize} (positive : 0 < y.val) (h : x / y = ok z) :
    z.val = x.val / y.val := by
  obtain ⟨q, eqn, value⟩ := UScalar.div_spec x positive.ne'
  rw [h] at eqn
  cases eqn
  exact value

theorem usize_rem_of_ok {x y z : Usize} (positive : 0 < y.val) (h : x % y = ok z) :
    z.val = x.val % y.val := by
  obtain ⟨q, eqn, value⟩ := Aeneas.Std.WP.spec_imp_exists (UScalar.rem_spec x positive.ne')
  rw [h] at eqn
  cases eqn
  exact value

theorem checked_mul_of_some {x y z : I128} (h : I128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have spec := core.num.checked_mul_IScalar_bv_spec x y
  change core.num.checked_mul_IScalar x y = _ at h
  rw [h] at spec
  exact spec.2.2.1

theorem checked_add_of_some {x y z : I128} (h : I128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have spec := core.num.checked_add_IScalar_bv_spec x y
  change core.num.checked_add_IScalar x y = _ at h
  rw [h] at spec
  exact spec.2.2.1

theorem checked_sub_of_some {x y z : I128} (h : I128.checked_sub x y = some z) :
    z.val = x.val - y.val := by
  have spec := core.num.checked_sub_IScalar_bv_spec x y
  change core.num.checked_sub_IScalar x y = _ at h
  rw [h] at spec
  exact spec.2.2.1

/-- Transport an invariant along the actual successful computation, preserving
the distinction between a Rust return and an Aeneas failure or divergence. -/
theorem loop_post {S T : Type*} (body : S → Result (ControlFlow S T)) (rank : S → ℕ)
    (I : S → Prop) (P : T → Prop)
    (next : ∀ s q, I s → body s = ok (cont q) → I q ∧ rank q < rank s)
    (finish : ∀ s y, I s → body s = ok (done y) → P y)
    (s : S) (hs : I s) (y : T) (run : loop body s = ok y) : P y := by
  rw [loop.eq_1] at run
  cases e : body s with
  | fail err => simp [e] at run
  | div => simp [e] at run
  | ok cf =>
    cases cf with
    | done z =>
      simp [e] at run
      exact run ▸ finish s z hs e
    | cont q =>
      obtain ⟨hq, smaller⟩ := next s q hs e
      exact loop_post body rank I P next finish q hq y (by simpa [e] using run)
termination_by rank s

/-- A native loop that adds one integer term per iteration returns the full
mathematical sum whenever it returns a signed word. Each actual checked
operation in the loop body must establish the stated step. -/
theorem sum_loop_ok {S : Type*} (body : S → Result (ControlFlow S (Option I128)))
    (index : S → ℕ) (total : S → ℤ) (n : ℕ) (term : ℕ → ℤ)
    (step : ∀ s c, index s ≤ n → body s = ok c →
      match c with
      | cont q => index s < n ∧ index q = index s + 1 ∧ total q = total s + term (index s)
      | done none => True
      | done (some z) => index s = n ∧ z.val = total s)
    (s : S) (start : index s = 0) (zero : total s = 0)
    {z : I128} (run : loop body s = ok (some z)) : z.val = ∑ k ∈ Finset.range n, term k := by
  let inv := fun q => index q ≤ n ∧ total q = ∑ k ∈ Finset.range (index q), term k
  let post : Option I128 → Prop := fun o => ∀ x, o = some x → x.val = ∑ k ∈ Finset.range n, term k
  apply loop_post body (fun q => n - index q) inv post ?_ ?_ s ?_ (some z) run z rfl
  · intro s q hs h
    obtain ⟨lt, inc, add⟩ := step s (cont q) hs.1 h
    exact ⟨⟨by omega, by rw [inc, Finset.sum_range_succ, add, hs.2]⟩, by omega⟩
  · intro s o hs h
    rintro x rfl
    obtain ⟨last, value⟩ := step s (done (some x)) hs.1 h
    rw [value, hs.2, last]
  · simp [inv, start, zero]

/-- A successful continuation has justified this row and advanced its counter. -/
def RowPass {E : Type*} (s : Usize) (P : Prop) :
    ControlFlow Usize (core.result.Result Unit E) → Prop
  | cont next => next.val = s.val + 1 ∧ P
  | done (.Ok _) => False
  | done (.Err _) => True

theorem pass_increment {E : Type} {s : Usize} {P : Prop} (hp : P)
    {c : ControlFlow Usize (core.result.Result Unit E)}
    (run : (do let j ← s + 1#usize; ok (cont j)) = ok c) : RowPass s P c := by
  obtain ⟨j, inc, h⟩ := bind_ok_iff.mp run
  cases h
  exact ⟨by simpa using usize_add_of_ok inc, hp⟩

/-- If a row scan returns success, it visited every index in its remaining
range and its per-index check passed. -/
theorem scan_ok {E : Type*} (n : ℕ) (P : ℕ → Prop)
    (body : Usize → Result (ControlFlow Usize (core.result.Result Unit E)))
    (step : ∀ s, s.val < n → ∀ c, body s = ok c →
      RowPass s (P s.val) c)
    (s : Usize) (run : loop body s = ok (.Ok ())) (k : ℕ) (lo : s.val ≤ k) (hi : k < n) :
    P k := by
  have more : s.val < n := by omega
  rw [loop.eq_1] at run
  cases e : body s with
  | fail err => simp [e] at run
  | div => simp [e] at run
  | ok c =>
    have atStep := step s more c e
    cases c with
    | done y =>
      cases y with
      | Ok u => exact False.elim atStep
      | Err err => simp [e] at run
    | cont next =>
      obtain ⟨inc, pass⟩ := atStep
      by_cases start : s.val = k
      · exact start ▸ pass
      · exact scan_ok n P body step next (by simpa [e] using run) k (by omega) hi
termination_by n - s.val
decreasing_by omega

end Max.SwitchedQuadraticReadCapture
