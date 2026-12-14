import Mathlib.Data.Fintype.Prod
import Max.Heat.PrefixExchange
import Max.Heat.HarmonicLiftDesignConverse
import Max.Heat.HarmonicLiftRolling
import Max.Heat.RollingSchedule

/-!
# Eleven probes for a four-digit harmonic ladder with two hidden errors

The five-state obstruction, `exact/compact_n4_lower.py`, starts
with sixteen weights of three. If both answers pass the demand bound,
a negative reply leaves weight three on just a half, then a quarter,
then nowhere. The next such reply reduces half the weights to one.
At this point every possible probe exceeds the bound on some answer.

The proof checks each placement of the heavy half and quarter directly.
The upper bound uses the rolling schedule with block lengths 2, 1, 1.
-/

namespace Max.HarmonicLiftFour

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftDesign HarmonicLiftRolling
open PrefixExchange (demand demand_le)

set_option autoImplicit false

private abbrev Bits := Bool × Bool × Bool × Bool

private def word (x : Bits) : Word := [x.1, x.2.1, x.2.2.1, x.2.2.2]

private def prefixes : ℕ → List Word
  | 0 => [[]]
  | n+1 => [] :: ((prefixes n).map (false :: ·) ++ (prefixes n).map (true :: ·))

/-- No four-digit word can have this five-digit prefix. -/
private def silent : Word := List.replicate 5 false

private def tests : List Word := silent :: prefixes 4

private def child (w : Bits → ℕ) (p : Word) (b : Bool) (x : Bits) : ℕ :=
  if decide ((word x).take p.length = p) = b then w x else w x - 1

private def half (t : ℕ) (b : Bool) (x : Bits) : ℕ := if x.1 = b then t+1 else t

private def quarter (b c : Bool) (x : Bits) : ℕ := if x.1 = b ∧ x.2.1 = c then 3 else 2

variable {Q : Type*} {ask : Q → Word → Prop} {k u : ℕ}

private def view (ask : Q → Word → Prop) (q : Q) (x : Bits) := ask q (word x)

/-- Restrict the candidate space while keeping the full adaptive probe family. -/
private theorem restrict {w : Word → ℕ} (win : Wins ask k 0 w) :
    Wins (view ask) k 0 (w ∘ word) := by
  have finish {v : Word → ℕ} (h : Done v) : Done (v ∘ word) := by
    have inj : Function.Injective word := by
      rintro ⟨a,b,c,d⟩ ⟨e,f,g,i⟩
      simp [word]
    intro x hx y hy
    exact inj (h (x := word x) (y := word y) hx hy)
  induction k generalizing w with
  | zero => exact finish win
  | succ k ih =>
    rcases win with h | ⟨q, _, next⟩
    · exact done (finish h)
    exact step q fun b => ih (next b)

private theorem mem_prefixes {n : ℕ} {p : Word} (h : p.length ≤ n) : p ∈ prefixes n := by
  induction n generalizing p with
  | zero => simp [prefixes, show p = [] by simpa using h]
  | succ n ih =>
    cases p with
    | nil => exact List.mem_cons_self
    | cons b p =>
      have hp := ih (p := p) (by simpa using h)
      apply List.mem_cons_of_mem
      cases b
      · exact List.mem_append_left _ (List.mem_map_of_mem hp)
      exact List.mem_append_right _ (List.mem_map_of_mem hp)

/-- The silent test includes every represented probe with empty positive
region. Every other probe agrees with one of the 31 actual prefixes. -/
private theorem cover (model : Represented ask 4) (q : Q) :
    ∃ p ∈ tests, ∀ x, view ask q x ↔ (word x).take p.length = p := by
  by_cases hit : (positive ask 4 q).Nonempty
  · obtain ⟨p, hp, eq⟩ := positive_eq_region model q hit
    refine ⟨p, List.mem_cons_of_mem _ (mem_prefixes hp), fun x => ?_⟩
    simpa [positive, PrefixDesign.Design.region, view, word] using Set.ext_iff.mp eq (word x)
  refine ⟨silent, List.mem_cons_self, fun x => ?_⟩
  have no : ¬ view ask q x := fun h => hit ⟨word x, rfl, h⟩
  simp [no, silent, word]

private theorem child_eq {q : Q} {p : Word} (eq : ∀ x, view ask q x ↔ (word x).take p.length = p)
    (w : Bits → ℕ) (b : Bool) : child w p b = update (view ask) w q (b = true) := by
  funext x
  by_cases yes : (word x).take p.length = p <;> cases b <;> simp [child, update, eq x, yes]

/-- Every test either overloads one answer or reaches the next obstruction
on a negative answer. The first inequality rules out early termination. -/
private abbrev Forced (k : ℕ) (w : Bits → ℕ) (next : (Bits → ℕ) → Prop) : Prop :=
  1 < demand 0 w ∧ ∀ p ∈ tests, 2 ^ k < demand k (child w p false) ∨
    2 ^ k < demand k (child w p true) ∨ next (child w p false)

private theorem obstruction (model : Represented ask 4) {w : Bits → ℕ}
    {next : (Bits → ℕ) → Prop} (check : Forced k w next)
    (blocked : ∀ v, next v → ¬ Wins (view ask) k 0 v) : ¬ Wins (view ask) (k+1) 0 w := by
  intro win
  rcases win with h | ⟨q, _, cont⟩
  · exact check.1.not_ge (demand_le (show Wins (view ask) 0 0 w from h))
  obtain ⟨p, hp, eq⟩ := cover model q
  have more (b : Bool) : Wins (view ask) k 0 (child w p b) := by
    rw [child_eq eq]
    exact cont _
  rcases check.2 p hp with no | yes | next
  · exact no.not_ge (demand_le (more false))
  · exact yes.not_ge (demand_le (more true))
  exact blocked _ next (more false)

/-- In `Forced k`, k is the budget after the tested query. -/
private theorem ten_fails (model : Represented ask 4) :
    ¬ Wins (view ask) 10 0 (fun _ => 3) := by
  have first : Forced 9 (fun _ => 3) (fun v => ∃ b, ∀ x, v x = half 2 b x) := by decide +kernel
  have second : ∀ b, Forced 8 (half 2 b) (fun v => ∃ c, ∀ x, v x = quarter b c x) := by
    decide +kernel
  have third : ∀ b c, Forced 7 (quarter b c) (fun v => ∀ x, v x = 2) := by decide +kernel
  have fourth : Forced 6 (fun _ => 2) (fun v => ∃ b, ∀ x, v x = half 1 b x) := by decide +kernel
  have last : ∀ b, Forced 5 (half 1 b) (fun _ => False) := by decide +kernel
  apply obstruction model first
  rintro v ⟨b, h⟩
  rw [funext h]
  apply obstruction model (second b)
  rintro w ⟨c, h⟩
  rw [funext h]
  apply obstruction model (third b c)
  intro z h
  rw [funext h]
  apply obstruction model fourth
  rintro a ⟨d, h⟩
  rw [funext h]
  exact obstruction model (last d) (fun _ h => h.elim)

/-- Every represented probe family needs eleven binary answers, plus the
number of permitted visible erasures. -/
theorem necessary (model : Represented ask 4)
    (sol : Sequential ask {w | w.length = 4} k u 2) : 11 + u ≤ k := by
  have impossible : ¬ Wins ask 10 0 (initial {w | w.length = 4} 2) := by
    intro win
    apply ten_fails model
    have start : initial {w : Word | w.length = 4} 2 ∘ word = fun _ => 3 := by
      funext x
      simp [Function.comp, initial, word]
    exact start ▸ restrict win
  obtain ⟨_, clean⟩ := Wins.strip sol (fun h => impossible (done h))
  by_contra! small
  exact impossible (clean.pad (by omega))

/-- The rolling schedule 2, 1, 1 fits in eleven probes. -/
theorem sufficient (sel : Selects ask 4) (le : 11 + u ≤ k) :
    Sequential ask {w | w.length = 4} k u 2 := by
  have fit : Fits 4 4 11 := fits_of_accepts (cs := [2,1,1]) le_rfl (by decide)
  have win : Wins ask 11 0 (initial {w | w.length = 4} 2) :=
    HarmonicLiftRolling.sufficient sel fit 0
  have retry := (win.pad (m := k-u) (by omega)).retry u
  rwa [Nat.sub_add_cancel (show u ≤ k by omega)] at retry

theorem exact_budget (model : Represented ask 4) (sel : Selects ask 4) :
    Sequential ask {w | w.length = 4} k u 2 ↔ 11 + u ≤ k :=
  ⟨necessary model, sufficient sel⟩

open HarmonicLiftRobust HarmonicLiftExterior

theorem mixed_drives : Sequential mixed {w | w.length = 4} k u 2 ↔ 11 + u ≤ k :=
  exact_budget (fun ⟨a,b,c⟩ => .inl ⟨a,b,c, fun _ _ => Iff.rfl⟩) (mixed_selects 4)

theorem free_ports : Sequential Lift {w | w.length = 4} k u 2 ↔ 11 + u ≤ k :=
  exact_budget (divider_drive 4) (divider_selects 4)

theorem bounded_ports : Sequential (bounded 4) {w | w.length = 4} k u 2 ↔ 11 + u ≤ k :=
  exact_budget (fun d => divider_drive 4 d.val) (bounded_selects 4)

end Max.HarmonicLiftFour
