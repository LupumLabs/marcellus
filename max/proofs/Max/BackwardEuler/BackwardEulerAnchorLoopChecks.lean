import Max.BackwardEuler.BackwardEulerWindowGroupedChecks

/-! # Successful scans of bounded anchor tables -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result ControlFlow WP
open Max.BackwardEulerWindowGrouped
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)

set_option autoImplicit false

macro "anchor_some" h:ident v:ident hv:ident p:term : tactic =>
  `(tactic| (obtain ⟨_ | $v, $hv, $h⟩ := bind_ok_iff.mp $h
             · cases ($h); exact False.elim $p))

macro "anchor_ok" h:ident v:ident hv:ident p:term : tactic =>
  `(tactic| (obtain ⟨$v | _, $hv, $h⟩ := bind_ok_iff.mp $h
             swap
             · cases ($h); exact False.elim $p))

theorem step_true {S A : Type} {b : Bool} {flow : ControlFlow S (Checked A)}
    {good : Result (ControlFlow S (Checked A))} {e : MaxBackwardEulerWindowSource.euler_word.window.Error}
    (passed : accepted succeeded flow) (h : (if b then good else ok (done (.Err e))) = ok flow) :
    b = true ∧ good = ok flow := by
  refine passed_test ?_ h
  intro reject
  cases reject
  exact passed

theorem scan_values {S A : Type} (body : S → Result (ControlFlow S (Checked A)))
    (index : S → ℕ) (value : S → A) (n : ℕ) (P : ℕ → A → Prop)
    (step : ∀ s flow, index s < n → P (index s) (value s) → body s = ok flow →
      accepted succeeded flow →
      ∃ q, flow = cont q ∧ index q = index s + 1 ∧ P (index q) (value q))
    (stop : ∀ s, n ≤ index s → body s = ok (done (.Ok (value s))))
    {s : S} (bound : index s ≤ n) (initial : P (index s) (value s)) {out : A}
    (run : loop body s = ok (.Ok out)) : P n out := by
  exact loop_scan body index n (fun s => P (index s) (value s)) succeeded (checkedPost (P n))
    (fun s => .Ok (value s)) step stop (by intro s last ih; simpa [last, checkedPost] using ih)
    bound initial run trivial

theorem scan_prefix {S A : Type} (body : S → Result (ControlFlow S (Checked A)))
    (index : S → ℕ) (value : S → A) (n : ℕ) (P : ℕ → Prop)
    (step : ∀ s flow, index s < n → body s = ok flow → accepted succeeded flow →
      ∃ q, flow = cont q ∧ index q = index s + 1 ∧ P (index s))
    (stop : ∀ s, n ≤ index s → body s = ok (done (.Ok (value s))))
    {s : S} (initial : index s = 0) {out : A}
    (run : loop body s = ok (.Ok out)) : ∀ i < n, P i := by
  apply scan_values body index value n (fun k _ => ∀ i < k, P i)
    ?_ stop (by simp [initial]) (by simp [initial]) run
  intro s flow inside ih h passed
  obtain ⟨q, hf, inc, present⟩ := step s flow inside h passed
  refine ⟨q, hf, inc, fun j hj => ?_⟩
  by_cases prior : j < index s
  · exact ih j prior
  · have eq : j = index s := by omega
    exact eq ▸ present

theorem scan_all (body : Usize → Result (ControlFlow Usize (Checked Unit)))
    (n : ℕ) (P : ℕ → Prop)
    (step : ∀ i flow, i.val < n → body i = ok flow → accepted succeeded flow →
      ∃ q, flow = cont q ∧ q.val = i.val + 1 ∧ P i.val)
    (stop : ∀ i, n ≤ i.val → body i = ok (done (.Ok ())))
    (run : loop body 0#usize = ok (.Ok ())) : ∀ i < n, P i :=
  scan_prefix body UScalar.val (fun _ => ()) n P step stop rfl run

/-- A bounded probe returns a Rust verdict even when a comparison rejects. -/
theorem scan_returns (body : Usize → Result (ControlFlow Usize (Checked Unit))) (n : ℕ)
    (step : ∀ i, i.val < n →
      (∃ next, next.val = i.val + 1 ∧ body i = ok (cont next)) ∨
      ∃ error, body i = ok (done (.Err error)))
    (stop : ∀ i, n ≤ i.val → body i = ok (done (.Ok ()))) :
    ∃ result, loop body 0#usize = ok result := by
  have run : loop body 0#usize ⦃ _ => True ⦄ := by
    apply loop.spec_decr_nat (fun i : Usize => n - i.val) (fun i => i.val ≤ n)
    · intro i h
      change i.val ≤ n at h
      by_cases inside : i.val < n
      · rcases step i inside with ⟨next, advance, continued⟩ | ⟨error, rejected⟩
        · rw [continued, WP.spec_ok]
          change next.val ≤ n ∧ n - next.val < n - i.val
          omega
        · rw [rejected, WP.spec_ok]
          trivial
      · rw [stop i (le_of_not_gt inside), WP.spec_ok]
        trivial
    · exact Nat.zero_le _
  obtain ⟨result, returned, _⟩ := spec_imp_exists run
  exact ⟨result, returned⟩

theorem array_read {α : Type} {n : Usize} {a : Std.Array α n} {j : Usize} {v : α}
    (run : a.index_usize j = ok v) : a.val[j.val]? = some v := by
  change (match a.val[j.val]? with | none => Result.fail .arrayOutOfBounds | some x => ok x) = _ at run
  cases slot : a.val[j.val]? <;> simp_all

theorem array_updated {α : Type} {n : Usize} {a a' : Std.Array α n} {j : Usize} {v : α}
    (run : a.update j v = ok a') : a' = a.set j v ∧ j.val < a.val.length := by
  change (match a.val[j.val]? with | none => Result.fail .arrayOutOfBounds | some _ => ok (a.set j v)) = _ at run
  cases slot : a.val[j.val]? with
  | none => simp [slot] at run
  | some x =>
    simp only [slot, Result.ok.injEq] at run
    exact ⟨run.symm, (List.getElem?_eq_some_iff.mp slot).choose⟩

def arrayPrefix {α : Type} {n : Usize} (a : Std.Array α n) (length : ℕ)
    (P : ℕ → α → Prop) : Prop :=
  ∀ j < length, ∃ v, a.val[j]? = some v ∧ P j v

theorem arrayPrefix.read {α : Type} {n : Usize} {a : Std.Array α n} {len : ℕ}
    {P : ℕ → α → Prop} (h : arrayPrefix a len P) {j : Usize} {v : α}
    (inside : j.val < len) (run : a.index_usize j = ok v) : P j.val v := by
  obtain ⟨w, slot, valid⟩ := h j.val inside
  have eq := Option.some.inj (slot.symm.trans (array_read run))
  exact eq ▸ valid

theorem arrayPrefix.extend {α : Type} {n : Usize} {a a' : Std.Array α n} {j : Usize}
    {v : α} {P : ℕ → α → Prop} (prior : arrayPrefix a j.val P)
    (run : a.update j v = ok a') (cur : P j.val v) : arrayPrefix a' (j.val + 1) P := by
  obtain ⟨rfl, inside⟩ := array_updated run
  intro k hk
  by_cases old : k < j.val
  · obtain ⟨w, slot, valid⟩ := prior k old
    exact ⟨w, by simpa only [Std.Array.set_val_eq, List.getElem?_set_ne (Nat.ne_of_gt old)] using slot,
      valid⟩
  · obtain rfl : k = j.val := by omega
    exact ⟨v, by simpa only [Std.Array.set_val_eq] using List.getElem?_set_self (a := v) inside, cur⟩

end Max.BackwardEulerAnchorChecks
