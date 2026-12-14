import Max.Arithmetic.CheckedRefinement

/-! Finite traversals used to unfold the extracted verdict loops. Each equality keeps the
first stop, including interpreter failures and checked arithmetic refusals. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow
open CheckedRefinement

set_option autoImplicit false

/-- The continuation runs only while no typed failure has been reported. -/
def onPass {ε : Type} (first : Result (Option ε)) (next : Unit → Result (Option ε)) :
    Result (Option ε) := do
  let failure ← first
  match failure with
  | some e => ok (some e)
  | none => next ()

/-- Scan the remaining items in order, retaining the first failure and its indices. -/
def firstFailure {ε ι : Type} (check : ι → Result (Option ε)) : List ι → Result (Option ε)
  | [] => ok none
  | x :: xs => onPass (check x) fun _ => firstFailure check xs

/-- Forget the failure payload after distinguishing rejection from checked arithmetic refusal. -/
def project {ε : Type} (reject : ε → Option Bool) (r : Result (Option ε)) : Checked Bool := do
  let failure ← r
  match failure with
  | some e => ok (reject e)
  | none => ret true

theorem project_onPass {ε : Type} (reject : ε → Option Bool)
    (terminal : ∀ e, reject e ≠ some true) (r : Result (Option ε))
    (next : Unit → Result (Option ε)) :
    project reject (onPass r next) = thenC (project reject r) (fun _ => project reject (next ())) := by
  cases r with
  | fail | div => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some e =>
      cases h : reject e with
      | none => simp [onPass, project, thenC, bindC, h]
      | some b =>
        cases b with
        | false => simp [onPass, project, thenC, bindC, h, ret]
        | true => exact False.elim (terminal e h)

theorem project_firstFailure {ε ι : Type} (reject : ε → Option Bool)
    (terminal : ∀ e, reject e ≠ some true) (check : ι → Result (Option ε))
    (xs : List ι) : project reject (firstFailure check xs) = allC (project reject ∘ check) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [firstFailure, project_onPass reject terminal, ih]; rfl

/-- Report arithmetic failure or a payload-bearing mismatch at the current test. -/
def checkedFailure {ε : Type} (arithmetic mismatch : ε) (r : Checked Bool) : Result (Option ε) := do
  let result ← r
  match result with
  | none => ok (some arithmetic)
  | some false => ok (some mismatch)
  | some true => ok none

theorem project_checkedFailure {ε : Type} (reject : ε → Option Bool)
    (arithmetic mismatch : ε) (refusal : reject arithmetic = none)
    (rejection : reject mismatch = some false) (r : Checked Bool) :
    project reject (checkedFailure arithmetic mismatch r) = r := by
  cases r with
  | fail | div => rfl
  | ok o =>
    cases o with
    | none => exact congrArg ok refusal
    | some b => cases b <;> first | exact congrArg ok rejection | rfl

/-- A typed verdict procedure can bind checked arithmetic without losing its failure kind. -/
def afterWord {α ε : Type} (arithmetic : ε) (r : Checked α) (next : α → Result (Option ε)) :
    Result (Option ε) := do
  let word ← r
  match word with
  | none => ok (some arithmetic)
  | some x => next x

theorem project_afterWord {α ε : Type} (reject : ε → Option Bool) (arithmetic : ε)
    (refusal : reject arithmetic = none) (r : Checked α) (next : α → Result (Option ε)) :
    project reject (afterWord arithmetic r next) = bindC r (fun x => project reject (next x)) := by
  cases r with
  | fail | div => rfl
  | ok o => cases o <;> first | exact congrArg ok refusal | rfl

/-- Pointwise equality on the items in a short-circuit traversal suffices, including at a
refusal. -/
theorem allC_congr {ι : Type} {a b : ι → Checked Bool} (xs : List ι)
    (same : ∀ i ∈ xs, a i = b i) : allC a xs = allC b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [allC, allC, same x (by simp), ih fun i hi => same i (by simp [hi])]

theorem nextIndex (i : Usize) {limit : ℕ} (within : i.val < limit)
    (fits : limit ≤ Usize.max) : ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  apply WP.spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

/-- Identify an indexed Rust search with a traversal of the unvisited suffix. The next
index exists in the concrete loop exactly when the current item passes. -/
theorem scanSuffix {ι ε : Type} (xs : List ι) (check : ι → Result (Option ε))
    (body : Usize → Result (ControlFlow Usize (Option ε)))
    (atEnd : ∀ i : Usize, i.val = xs.length → body i = ok (done none))
    (atItem : ∀ (i : Usize) (h : i.val < xs.length), ∃ j : Usize, j.val = i.val + 1 ∧
      body i = (do
        let failure ← check xs[i.val]
        match failure with
        | some e => ok (done (some e))
        | none => ok (cont j)))
    (i : Usize) (hi : i.val ≤ xs.length) :
    loop body i = firstFailure check (xs.drop i.val) := by
  rw [loop.eq_1]
  by_cases h : i.val < xs.length
  · obtain ⟨j, hj, step⟩ := atItem i h
    rw [step, List.drop_eq_getElem_cons h, firstFailure]
    cases hc : check xs[i.val] with
    | fail | div => simp [onPass]
    | ok o =>
      cases o with
      | some e => simp [onPass]
      | none =>
        simpa [onPass, hc, hj] using scanSuffix xs check body atEnd atItem j (by omega)
  · rw [atEnd i (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
termination_by xs.length - i.val
decreasing_by omega

/-- A checked accumulator loop starts its next iteration from the returned word. -/
theorem foldSuffix {ι σ τ : Type} (xs : List ι) (step : σ → ι → Checked σ)
    (body : τ → Result (ControlFlow τ (Option σ))) (state : σ → Usize → τ)
    (atEnd : ∀ s (i : Usize), i.val = xs.length → body (state s i) = ok (done (some s)))
    (atItem : ∀ s (i : Usize) (h : i.val < xs.length), ∃ j : Usize, j.val = i.val + 1 ∧
      body (state s i) = (do
        let out ← step s xs[i.val]
        match out with
        | none => ok (done none)
        | some t => ok (cont (state t j))))
    (s : σ) (i : Usize) (hi : i.val ≤ xs.length) :
    loop body (state s i) = carryC step s (xs.drop i.val) := by
  rw [loop.eq_1]
  by_cases h : i.val < xs.length
  · obtain ⟨j, hj, advance⟩ := atItem s i h
    rw [advance, List.drop_eq_getElem_cons h, carryC]
    cases hc : step s xs[i.val] with
    | fail | div => simp [bindC]
    | ok o =>
      cases o with
      | none => simp [bindC]
      | some t =>
        simpa [bindC, hc, hj] using foldSuffix xs step body state atEnd atItem t j (by omega)
  · rw [atEnd s i (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
termination_by xs.length - i.val
decreasing_by omega

end Max.CheckedRefinementVerdict
