import Aeneas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Refinement of exact values by bounded checked computations.

A bounded computation `Checked α` returns `ok (some a)` (a word), `ok none` (a checked
refusal, the Rust `ArithmeticOutOfRange`), or an interpreter outcome (`fail`, `div`).
`Refines R c v` says that every returned word abstracts the exact value `v`. A refusal
or an interpreter outcome carries no claim. `Total c` says that `c` is not an interpreter
outcome.

Hypothesis ledger.
* R1 proved. Refinement composes through `bindC` (early exit on refusal, in the shape
  Aeneas emits), `loopC` (bounded indexed loop, `holds_loopC`), `sumC` (checked fold with
  one accumulator, `refines_sumC`), `carryC` (an accumulator threaded through blocks,
  `refines_carryC`, `refines_carryC_sum`), `lookupC` and `liftC` of `Slice.index_usize`
  (admitted tables, `refines_lookupC`, `refines_index`), and the verdict combinators `thenC`
  and `allC` (`sound_thenC`, `decides_thenC`, `sound_allC`, `decides_allC`). The second
  verdict of `thenC` is a thunk; `thenC_reject`, `thenC_refuse`, `thenC_fail` and `allC_head`
  show that a rejection, refusal or failure fixes the result (evaluation order itself is not
  a Lean proposition).
* Totality composes: `total_bindC`, `total_liftC`, `total_thenC`, `total_allC`,
  `total_carryC` (with an invariant kept by every step); `Total.cases` splits a total verdict
  into acceptance, rejection and refusal.
* R1 boundary refuted. Replacing a refusal by a default word breaks refinement
  (`orDefault_breaks`). Remark, not a theorem: the Rust `map_or` in `reaction_at` applies to a
  lookup miss, which the model mirrors by returning `ZERO`.
* R4 proved for deciding checks: two evaluations that decide the same exact property never
  return opposite verdicts (`decides_agree`, `no_flip`). `Decides` constrains only returned
  verdicts; either evaluation may refuse. R4 refuted for checks that are only
  sound (`sound_can_flip`); `CheckedRefinementOrder.balance_flip` gives an extracted
  instance on words outside lowest terms. -/

namespace Max.CheckedRefinement

open Aeneas Aeneas.Std Result

set_option autoImplicit false

/-- A bounded computation: a word, a checked refusal, or an interpreter outcome. -/
abbrev Checked (α : Type) := Result (Option α)

/-- Every returned word satisfies `P`. -/
def Holds {α : Type} (P : α → Prop) (c : Checked α) : Prop := ∀ a, c = ok (some a) → P a

/-- Every returned word abstracts the exact value `v`. -/
def Refines {α β : Type} (R : α → β → Prop) (c : Checked α) (v : β) : Prop :=
  Holds (fun a => R a v) c

/-- An accepting verdict implies `P`. -/
def Sound (c : Checked Bool) (P : Prop) : Prop := Holds (fun b => b = true → P) c

/-- Every returned verdict is the exact truth value of `P`. -/
def Decides (c : Checked Bool) (P : Prop) : Prop := Holds (fun b => (b = true ↔ P)) c

section Combinators

variable {α β σ ι : Type}

def ret (a : α) : Checked α := ok (some a)

/-- Early exit on refusal, as Aeneas emits `let Some(x) = c else { return None }`. -/
def bindC (c : Checked α) (f : α → Checked β) : Checked β := do
  let o ← c
  match o with
  | none => ok none
  | some a => f a

/-- Lift a step that never refuses, such as an index read or a word comparison. -/
def liftC (r : Result α) : Checked α := do
  let a ← r
  ok (some a)

/-- Run `body` at indices `start, start + 1, ...` for `count` steps, stopping at a refusal. -/
def loopFrom (body : ℕ → σ → Checked σ) : ℕ → ℕ → σ → Checked σ
  | _, 0, s => ret s
  | i, count + 1, s => bindC (body i s) (loopFrom body (i + 1) count)

/-- A bounded indexed loop over `0, ..., n - 1`. -/
def loopC (body : ℕ → σ → Checked σ) (n : ℕ) (s : σ) : Checked σ := loopFrom body 0 n s

/-- The `checked_dot` shape: compute a term, then add it to the running total. -/
def sumC (add : α → α → Checked α) (zero : α) (term : ℕ → Checked α) (n : ℕ) : Checked α :=
  loopC (fun i total => bindC (term i) (add total)) n zero

/-- The `total_energy` shape: one accumulator threaded through blocks in order. -/
def carryC (step : σ → ι → Checked σ) : σ → List ι → Checked σ
  | s, [] => ret s
  | s, x :: xs => bindC (step s x) (fun t => carryC step t xs)

/-- Indexed read of a registered table. A missing index is an interpreter failure. -/
def lookupC (xs : List α) (i : ℕ) : Checked α :=
  match xs[i]? with
  | some a => ret a
  | none => fail .arrayOutOfBounds

/-- Run the second verdict only after the first accepts. The second verdict is a thunk, so
compiled evaluation stops at the first rejection or refusal (a property of compiled code, not
a Lean proposition). `bindC`, `loopFrom`, `sumC` and `carryC` already take their
continuations as functions. -/
def thenC (first : Checked Bool) (next : Unit → Checked Bool) : Checked Bool :=
  bindC first fun b => if b then next () else ret false

/-- Check every item in order, stopping at the first rejection or refusal. -/
def allC (check : ι → Checked Bool) : List ι → Checked Bool
  | [] => ret true
  | x :: xs => thenC (check x) fun _ => allC check xs

/-- Replace a refusal by a default word. Not a refinement combinator. -/
def orDefault (d : α) (c : Checked α) : Checked α := do
  let o ← c
  match o with
  | none => ret d
  | some a => ret a

/-- Every entry of a table abstracts the exact entry at its index. -/
def Admitted (R : α → β → Prop) (xs : List α) (f : ℕ → β) : Prop :=
  ∀ i (h : i < xs.length), R xs[i] (f i)

end Combinators

section Laws

variable {α β σ ι : Type}

theorem holds_ret {P : α → Prop} {a : α} (h : P a) : Holds P (ret a) := by
  intro b hb
  simp only [ret, Result.ok.injEq, Option.some.injEq] at hb
  exact hb ▸ h

theorem holds_refuse {P : α → Prop} : Holds P (ok none) := by
  intro a h
  cases h

theorem holds_fail {P : α → Prop} (e : Error) : Holds P (fail e) := by
  intro a h
  cases h

theorem holds_div {P : α → Prop} : Holds P (div : Checked α) := by
  intro a h
  cases h

theorem holds_mono {P Q : α → Prop} {c : Checked α} (h : Holds P c) (pq : ∀ a, P a → Q a) :
    Holds Q c :=
  fun a ha => pq a (h a ha)

theorem holds_bindC {P : α → Prop} {Q : β → Prop} {c : Checked α} {f : α → Checked β}
    (hc : Holds P c) (hf : ∀ a, P a → Holds Q (f a)) : Holds Q (bindC c f) := by
  intro b hb
  cases c with
  | ok o =>
    cases o with
    | none => simp [bindC] at hb
    | some a => exact hf a (hc a rfl) b (by simpa [bindC] using hb)
  | fail e => simp [bindC] at hb
  | div => simp [bindC] at hb

theorem holds_liftC {P : α → Prop} {r : Result α} (h : ∀ a, r = ok a → P a) :
    Holds P (liftC r) := by
  intro b hb
  cases r with
  | ok a =>
    simp only [liftC, Aeneas.Std.bind_tc_ok, Result.ok.injEq, Option.some.injEq] at hb
    exact hb ▸ h a rfl
  | fail e => simp [liftC] at hb
  | div => simp [liftC] at hb

/-- A success of `bindC` exposes the successful first word. -/
theorem bindC_ok {c : Checked α} {f : α → Checked β} {b : β} (h : bindC c f = ok (some b)) :
    ∃ a, c = ok (some a) ∧ f a = ok (some b) := by
  cases c with
  | ok o =>
    cases o with
    | none => simp [bindC] at h
    | some a => exact ⟨a, rfl, by simpa [bindC] using h⟩
  | fail e => simp [bindC] at h
  | div => simp [bindC] at h

theorem refines_ret {R : α → β → Prop} {a : α} {v : β} (h : R a v) : Refines R (ret a) v :=
  holds_ret h

theorem refines_bindC {R : α → β → Prop} {S : σ → ι → Prop} {c : Checked α} {v : β}
    {f : α → Checked σ} {w : ι} (hc : Refines R c v) (hf : ∀ a, R a v → Refines S (f a) w) :
    Refines S (bindC c f) w :=
  holds_bindC hc hf

/-- R1, loop. An index invariant preserved by every step holds after the loop. -/
theorem holds_loopC (body : ℕ → σ → Checked σ) (n : ℕ) (Inv : ℕ → σ → Prop)
    (step : ∀ i < n, ∀ s, Inv i s → Holds (Inv (i + 1)) (body i s)) {s : σ} (start : Inv 0 s) :
    Holds (Inv n) (loopC body n s) := by
  suffices h : ∀ count i s, i + count = n → Inv i s → Holds (Inv n) (loopFrom body i count s) from
    h n 0 s (by omega) start
  intro count
  induction count with
  | zero =>
    intro i s hi hs
    exact holds_ret (by simpa [← hi] using hs)
  | succ count ih =>
    intro i s hi hs
    exact holds_bindC (step i (by omega) s hs) fun t ht => ih (i + 1) t (by omega) ht

/-- R1, checked fold. A running total of refined terms refines the exact partial sum. -/
theorem refines_sumC {M : Type} [AddCommMonoid M] {R : α → M → Prop} {add : α → α → Checked α}
    {zero : α} {term : ℕ → Checked α} {n : ℕ} {f : ℕ → M} (hzero : R zero 0)
    (hadd : ∀ a b x y, R a x → R b y → Refines R (add a b) (x + y))
    (hterm : ∀ i < n, Refines R (term i) (f i)) :
    Refines R (sumC add zero term n) (∑ i ∈ Finset.range n, f i) := by
  apply holds_loopC _ n (fun i total => R total (∑ j ∈ Finset.range i, f j))
  · intro i hi total ht
    refine holds_bindC (hterm i hi) fun t tt => ?_
    rw [Finset.sum_range_succ]
    exact hadd total t _ _ ht tt
  · simpa using hzero

/-- R1, carried accumulator, general form. Each block step need only refine on listed blocks. -/
theorem refines_carryC {R : σ → β → Prop} {step : σ → ι → Checked σ} {g : β → ι → β} :
    ∀ (xs : List ι), (∀ x ∈ xs, ∀ s v, R s v → Refines R (step s x) (g v x)) →
      ∀ (s : σ) (v : β), R s v → Refines R (carryC step s xs) (xs.foldl g v) := by
  intro xs
  induction xs with
  | nil => intro _ s v h; exact refines_ret h
  | cons x xs ih =>
    intro hstep s v h
    exact refines_bindC (hstep x (by simp) s v h) fun t ht =>
      ih (fun y hy => hstep y (by simp [hy])) t (g v x) ht

/-- R1, carried accumulator for sums: the result refines the start plus all block terms. -/
theorem refines_carryC_sum {M : Type} [AddCommMonoid M] {R : σ → M → Prop}
    {step : σ → ι → Checked σ} {h : ι → M} (xs : List ι)
    (hstep : ∀ x ∈ xs, ∀ s v, R s v → Refines R (step s x) (v + h x)) {s : σ} {v : M}
    (hs : R s v) : Refines R (carryC step s xs) (v + (xs.map h).sum) := by
  have key : ∀ (ys : List ι) (w : M), ys.foldl (fun u x => u + h x) w = w + (ys.map h).sum := by
    intro ys
    induction ys with
    | nil => intro w; simp
    | cons y ys ih => intro w; simp [ih, add_assoc]
  rw [← key]
  exact refines_carryC xs hstep s v hs

/-- R1, lookup. Reading an admitted table refines the exact entry. -/
theorem refines_lookupC {R : α → β → Prop} {xs : List α} {f : ℕ → β} (h : Admitted R xs f)
    (i : ℕ) : Refines R (lookupC xs i) (f i) := by
  intro a ha
  unfold lookupC at ha
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi] at ha
    simp only [ret, Result.ok.injEq, Option.some.injEq] at ha
    exact ha ▸ h i hi
  · rw [List.getElem?_eq_none (by omega)] at ha
    cases ha

/-- R1, lookup in an extracted slice. -/
theorem refines_index {R : α → β → Prop} {s : Slice α} {f : ℕ → β} (h : Admitted R s.val f)
    (i : Usize) : Refines R (liftC (s.index_usize i)) (f i.val) := by
  apply holds_liftC
  intro a ha
  unfold Slice.index_usize at ha
  by_cases hi : i.val < s.val.length
  · have get : s[i]? = some s.val[i.val] := List.getElem?_eq_getElem hi
    rw [get] at ha
    cases ha
    exact h i.val hi
  · have get : s[i]? = none := List.getElem?_eq_none (by omega)
    rw [get] at ha
    cases ha

theorem sound_ret_true {P : Prop} (h : P) : Sound (ret true) P := holds_ret fun _ => h

theorem sound_ret_false {P : Prop} : Sound (ret false) P := holds_ret fun h => absurd h (by simp)

theorem accepted {c : Checked Bool} {P : Prop} (h : Sound c P) (run : c = ok (some true)) : P :=
  h true run rfl

theorem rejected {c : Checked Bool} {P : Prop} (h : Decides c P) (run : c = ok (some false)) :
    ¬ P := fun p => absurd ((h false run).mpr p) (by simp)

theorem Decides.sound {c : Checked Bool} {P : Prop} (h : Decides c P) : Sound c P :=
  holds_mono h fun _ hb t => hb.mp t

theorem sound_thenC {c₁ : Checked Bool} {c₂ : Unit → Checked Bool} {P Q : Prop}
    (h₁ : Sound c₁ P) (h₂ : Sound (c₂ ()) Q) : Sound (thenC c₁ c₂) (P ∧ Q) := by
  refine holds_bindC h₁ fun b hb => ?_
  cases b with
  | false => exact sound_ret_false
  | true => exact holds_mono h₂ fun b hq t => ⟨hb rfl, hq t⟩

theorem decides_thenC {c₁ : Checked Bool} {c₂ : Unit → Checked Bool} {P Q : Prop}
    (h₁ : Decides c₁ P) (h₂ : P → Decides (c₂ ()) Q) : Decides (thenC c₁ c₂) (P ∧ Q) := by
  refine holds_bindC h₁ fun b hb => ?_
  cases b with
  | false =>
    apply holds_ret
    simp only [Bool.false_eq_true, false_iff, not_and]
    exact fun p => absurd (hb.mpr p) (by simp)
  | true =>
    have p := hb.mp rfl
    exact holds_mono (h₂ p) fun b hq => by simp [hq, p]

/-- The second verdict is not consulted after a rejection, a refusal or a failure, and is
consulted exactly once after acceptance. Evaluation order is not expressible in Lean's logic,
where a strict and a lazy `thenC` return equal results; these lemmas pin the returned result,
and the thunk in `thenC` makes compiled evaluation lazy. -/
theorem thenC_reject (next : Unit → Checked Bool) : thenC (ok (some false)) next = ret false := by
  simp [thenC, bindC]

theorem thenC_refuse (next : Unit → Checked Bool) : thenC (ok none) next = ok none := by
  simp [thenC, bindC]

theorem thenC_fail (e : Error) (next : Unit → Checked Bool) : thenC (fail e) next = fail e := by
  simp [thenC, bindC]

theorem thenC_accept (next : Unit → Checked Bool) : thenC (ok (some true)) next = next () := by
  simp [thenC, bindC]

/-- A rejecting or refusing head check fixes `allC` whatever the remaining checks are. -/
theorem allC_head {check : ι → Checked Bool} {x : ι} {r : Option Bool} (hr : r ≠ some true)
    (head : check x = ok r) (xs ys : List ι) : allC check (x :: xs) = allC check (x :: ys) := by
  cases r with
  | none => simp [allC, head, thenC_refuse]
  | some b =>
    cases b with
    | false => simp [allC, head, thenC_reject]
    | true => exact absurd rfl hr

theorem sound_allC {check : ι → Checked Bool} {P : ι → Prop} :
    ∀ xs : List ι, (∀ x ∈ xs, Sound (check x) (P x)) → Sound (allC check xs) (∀ x ∈ xs, P x) := by
  intro xs
  induction xs with
  | nil => intro _; exact sound_ret_true (by simp)
  | cons x xs ih =>
    intro h
    exact holds_mono (sound_thenC (h x (by simp)) (ih fun y hy => h y (by simp [hy])))
      fun b hb t => by simpa using hb t

theorem decides_allC {check : ι → Checked Bool} {P : ι → Prop} :
    ∀ xs : List ι, (∀ x ∈ xs, Decides (check x) (P x)) →
      Decides (allC check xs) (∀ x ∈ xs, P x) := by
  intro xs
  induction xs with
  | nil => intro _; exact holds_ret (by simp)
  | cons x xs ih =>
    intro h
    exact holds_mono (decides_thenC (h x (by simp)) fun _ => ih fun y hy => h y (by simp [hy]))
      fun b hb => by simpa using hb

/-- R4 proved. Two evaluations deciding the same property return the same verdict. -/
theorem decides_agree {c₁ c₂ : Checked Bool} {P : Prop} {b₁ b₂ : Bool} (h₁ : Decides c₁ P)
    (h₂ : Decides c₂ P) (r₁ : c₁ = ok (some b₁)) (r₂ : c₂ = ok (some b₂)) : b₁ = b₂ := by
  have e₁ := h₁ b₁ r₁
  have e₂ := h₂ b₂ r₂
  cases b₁ <;> cases b₂ <;> simp_all

/-- R4 proved. No input makes one deciding order accept and another reject. -/
theorem no_flip {c₁ c₂ : Checked Bool} {P : Prop} (h₁ : Decides c₁ P) (h₂ : Decides c₂ P) :
    ¬ (c₁ = ok (some true) ∧ c₂ = ok (some false)) :=
  fun ⟨r₁, r₂⟩ => absurd (decides_agree h₁ h₂ r₁ r₂) (by simp)

/-- R4 refuted for sound checks. Soundness alone allows opposite verdicts on a true claim. -/
theorem sound_can_flip : ∃ (c₁ c₂ : Checked Bool) (P : Prop),
    Sound c₁ P ∧ Sound c₂ P ∧ c₁ = ok (some true) ∧ c₂ = ok (some false) :=
  ⟨ret true, ret false, True, sound_ret_true trivial, sound_ret_false, rfl, rfl⟩

/-- R1 boundary refuted. A default word in place of a refusal need not refine. -/
theorem orDefault_breaks :
    ∃ (c : Checked ℕ) (v : ℕ), Refines (· = ·) c v ∧ ¬ Refines (· = ·) (orDefault 0 c) v :=
  ⟨ok none, 1, holds_refuse, fun h => absurd (h 0 rfl) (by simp)⟩

/-! ### Totality: no interpreter failure and no divergence -/

/-- The computation returns a word, a rejection or a refusal: never `fail`, never `div`. -/
def Total {α : Type} (c : Checked α) : Prop := ∃ o, c = ok o

theorem total_ret (a : α) : Total (ret a) := ⟨_, rfl⟩

theorem total_refuse : Total (ok none : Checked α) := ⟨_, rfl⟩

theorem total_bindC {c : Checked α} {f : α → Checked β} (hc : Total c)
    (hf : ∀ a, c = ok (some a) → Total (f a)) : Total (bindC c f) := by
  obtain ⟨o, ho⟩ := hc
  cases o with
  | none => exact ⟨none, by simp [bindC, ho]⟩
  | some a =>
    obtain ⟨o', ho'⟩ := hf a ho
    exact ⟨o', by simp [bindC, ho, ho']⟩

theorem total_liftC {r : Result α} (h : ∃ a, r = ok a) : Total (liftC r) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨some a, by simp [liftC, ha]⟩

theorem total_thenC {c₁ : Checked Bool} {c₂ : Unit → Checked Bool} (h₁ : Total c₁)
    (h₂ : c₁ = ok (some true) → Total (c₂ ())) : Total (thenC c₁ c₂) := by
  refine total_bindC h₁ fun b hb => ?_
  cases b with
  | false => exact total_ret false
  | true => simpa using h₂ hb

theorem total_allC {check : ι → Checked Bool} :
    ∀ xs : List ι, (∀ x ∈ xs, Total (check x)) → Total (allC check xs) := by
  intro xs
  induction xs with
  | nil => intro _; exact total_ret true
  | cons x xs ih =>
    intro h
    exact total_thenC (h x (by simp)) fun _ => ih fun y hy => h y (by simp [hy])

/-- A carried accumulator is total when every listed step is total and keeps an invariant. -/
theorem total_carryC {step : σ → ι → Checked σ} (I : σ → Prop) :
    ∀ xs : List ι, (∀ x ∈ xs, ∀ s, I s → Total (step s x) ∧ Holds I (step s x)) →
      ∀ s, I s → Total (carryC step s xs) := by
  intro xs
  induction xs with
  | nil => intro _ s _; exact total_ret s
  | cons x xs ih =>
    intro h s hs
    obtain ⟨tot, inv⟩ := h x (by simp) s hs
    exact total_bindC tot fun t ht => ih (fun y hy => h y (by simp [hy])) t (inv t ht)

/-- A total verdict is an acceptance, a rejection or a refusal, and nothing else. -/
theorem Total.cases {c : Checked Bool} (h : Total c) :
    c = ok (some true) ∨ c = ok (some false) ∨ c = ok none := by
  obtain ⟨o, ho⟩ := h
  rcases o with _ | _ | _ <;> simp [ho]

end Laws

end Max.CheckedRefinement

/-- info: 'Max.CheckedRefinement.holds_bindC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.holds_bindC

/-- info: 'Max.CheckedRefinement.holds_loopC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.holds_loopC

/-- info: 'Max.CheckedRefinement.refines_sumC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.refines_sumC

/-- info: 'Max.CheckedRefinement.refines_carryC_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.refines_carryC_sum

/-- info: 'Max.CheckedRefinement.refines_lookupC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.refines_lookupC

/-- info: 'Max.CheckedRefinement.refines_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.refines_index

/-- info: 'Max.CheckedRefinement.decides_allC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.decides_allC

/-- info: 'Max.CheckedRefinement.sound_allC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.sound_allC

/-- info: 'Max.CheckedRefinement.decides_agree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.decides_agree

/-- info: 'Max.CheckedRefinement.no_flip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.no_flip

/-- info: 'Max.CheckedRefinement.sound_can_flip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.sound_can_flip

/-- info: 'Max.CheckedRefinement.orDefault_breaks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.orDefault_breaks

/-- info: 'Max.CheckedRefinement.thenC_reject' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.thenC_reject

/-- info: 'Max.CheckedRefinement.thenC_refuse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.thenC_refuse

/-- info: 'Max.CheckedRefinement.thenC_fail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.thenC_fail

/-- info: 'Max.CheckedRefinement.thenC_accept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.thenC_accept

/-- info: 'Max.CheckedRefinement.allC_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.allC_head

/-- info: 'Max.CheckedRefinement.total_bindC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.total_bindC

/-- info: 'Max.CheckedRefinement.total_thenC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.total_thenC

/-- info: 'Max.CheckedRefinement.total_allC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.total_allC

/-- info: 'Max.CheckedRefinement.total_carryC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.total_carryC

/-- info: 'Max.CheckedRefinement.Total.cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinement.Total.cases
