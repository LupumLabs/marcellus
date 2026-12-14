import Max.Arithmetic.FourLogCapSegments
import Max.Arithmetic.FourLogFareySearch

/-!. A polynomial bound on the number of intervals on which one
named run supplies the least replayable height product. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogProducer FourLogSeed FourLogReduction
open FourLogCapIntervals FourLogReplay

set_option autoImplicit false

variable {p q c m : Vector4} {h : Fin 4 → ℕ} {N : ℕ} {l : Line}

/-- Represent every budget query with the same finite list of runs. -/
private def Compiles (c m : Vector4) (h : Fin 4 → ℕ) (n : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ xs : List Run, xs.length ≤ n ∧ ∀ E J : ℕ,
    P E J ↔ ∃ f ∈ xs, ∃ A ≤ J, Available f c m h E A

private lemma collect {α : Type} {P : α → ℕ → ℕ → Prop} (ys : List α)
    (each : ∀ y ∈ ys, Compiles c m h N (P y)) :
    Compiles c m h (ys.length * N) (fun E J => ∃ y ∈ ys, P y E J) := by
  induction ys with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons y ys ih =>
    obtain ⟨as, ha, ca⟩ := each y List.mem_cons_self
    obtain ⟨bs, hb, cb⟩ := ih (fun z hz => each z (List.mem_cons_of_mem y hz))
    refine ⟨as ++ bs, ?_, fun E J => ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul, add_comm]
      exact Nat.add_le_add hb ha
    simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left]
    exact or_congr (ca E J) (cb E J)

private def affordable (c m : Vector4) (h : Fin 4 → ℕ) (N : ℕ) (l : Line) (r : Lift)
    (E J : ℕ) : Prop :=
  ∃ t, l.Admissible c m h (min E N) r t ∧ t.product h ≤ J

/-- All strips have the same gate. Save the cheapest ready strip as a
one-point primary run, even though the strip parameter is unbounded. -/
private lemma strip_run (r : Lift) :
    Compiles c m h 136 (affordable c m h N strips r) := by
  let t := fun k => (Node.strip k).terms c m r
  let P := fun k => 1 ≤ N ∧ Ready h (t k)
  have eq (E J) : affordable c m h N strips r E J ↔
      1 ≤ E ∧ ∃ k, P k ∧ (t k).product h ≤ J := by
    simp only [affordable, Line.Admissible, strips_eval, Node.Bounded, Node.strip, P, t]
    constructor
    · rintro ⟨_, ⟨k, hb, ok, rfl⟩, hj⟩
      exact ⟨by omega, k, ⟨by omega, ok⟩, hj⟩
    · rintro ⟨he, k, ⟨hn, ok⟩, hj⟩
      exact ⟨_, ⟨k, by omega, ok, rfl⟩, hj⟩
  by_cases present : ∃ k, P k
  case neg =>
    refine ⟨[], by simp, fun E J => ?_⟩
    rw [eq]
    exact iff_of_false (fun ⟨_, k, hk, _⟩ => present ⟨k, hk⟩) (by simp)
  obtain ⟨k, hk, best⟩ := (measure fun k => (t k).product h).wf.has_min {k | P k} present
  let f : Run := ⟨k, 1, k + 1, 1, false, 0, by decide, by decide, by simp, by simp⟩
  have price : f.price c m h 0 = (t k).product h := by
    rw [← canonical_product]
    simp [Run.price, f, Run.num, Run.den, Node.strip, Node.terms, Lift.sign, Terms.product]
  refine ⟨[f], by simp, fun E J => ?_⟩
  rw [eq]
  constructor
  · rintro ⟨he, j, hj, le⟩
    refine ⟨f, by simp, _, (le_of_not_gt (best j hj)).trans le,
      by change (1 : ℤ) ≤ E; omega, 0, le_rfl, ?_, price⟩
    simp [f, Run.den, he]
  · rintro ⟨g, hg, _, hj, he, i, hi, _, rfl⟩
    obtain rfl := List.mem_singleton.mp hg
    change i ≤ 0 at hi
    change (1 : ℤ) ≤ E at he
    rw [Nat.eq_zero_of_le_zero hi, price] at hj
    exact ⟨by omega, k, hk, hj⟩

private def localBudget (c m : Vector4) (h : Fin 4 → ℕ) (N : ℕ) (l : Line) (E J : ℕ) :=
  ∃ r ∈ orders l c m, affordable c m h N l r E J

private lemma compile_line (hl : l ∈ cover c m) :
    Compiles c m h 544 (localBudget c m h N l) := by
  have each (r : Lift) (_ : r ∈ orders l c m) :
      Compiles c m h 136 (affordable c m h N l r) := by
    have valid := cover_unimodular hl
    rcases List.mem_cons.mp hl with rfl | hp
    · exact strip_run r
    obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨g⟩ := paths_progression mem
    exact g.segments valid c m h N r
  have all := collect (P := affordable c m h N l) (orders l c m) each
  rw [orders_length] at all
  exact all

variable (s : Seed p q c)

private theorem compile_cover (h : Fin 4 → ℕ) :
    Compiles c s.mate h ((cover c s.mate).length * 544) (WordFeasible p q c h) := by
  have all := collect (P := localBudget c s.mate h (supNorm c)) (cover c s.mate)
    (fun _ hl => compile_line hl)
  obtain ⟨xs, bound, test⟩ := all
  refine ⟨xs, bound, fun E J => ?_⟩
  rw [← test]
  constructor
  · rintro ⟨t, ht, hj⟩
    obtain ⟨v, _, rep, hb, r, ok, le⟩ := representative s ht
    obtain ⟨l, hl, k, rfl⟩ := represented rep
    have adm : l.Admissible c s.mate h (min E (supNorm c)) r ((l.eval k).terms c s.mate r) :=
      ⟨k, hb, ok, rfl⟩
    obtain ⟨u, hu, w, hw, eq⟩ := orders_cover (cover_unimodular hl) adm
    exact ⟨l, hl, u, hu, w, hw, eq.trans_le (le.trans hj)⟩
  · rintro ⟨l, hl, r, _, t, ⟨k, hb, ok, rfl⟩, hj⟩
    have adj : (l.eval k).Adj := ⟨hb.1.1, hb.2.1, cover_unimodular hl k⟩
    exact ⟨_, ⟨⟨Node.candidate s adj r, ((Node.bounded_iff adj _ _ _).mp hb).trans
      (min_le_left _ _)⟩, ok⟩, hj⟩

/-- A single partition works for every product budget. Within a label,
the winning run is fixed, though its best index and price may change.
Larger steps take priority on ties, then the smaller run index. -/
theorem cap_envelope (h : Fin 4 → ℕ) :
    ∃ n ≤ (1 + 16 * (supNorm c).log2) * 544, ∃ (runs : Fin n → Run) (Q : ℕ → ℕ),
      (Antitone fun i => (runs i).a) ∧ Monotone Q ∧ (∀ E, Q E ≤ 15 * n ^ 2 + 1) ∧
      (∀ E : ℕ, Q E = 0 ↔ ¬ ∃ x, Winner runs c s.mate h E x) ∧
      (∀ E F : ℕ, Q E = Q F → ∀ x, Winner runs c s.mate h E x ↔ Winner runs c s.mate h F x) ∧
      ∀ E J : ℕ, WordFeasible p q c h E J ↔
        ∃ x, Winner runs c s.mate h E x ∧ ∃ A ≤ J, (runs x).Minimum c s.mate h E A := by
  obtain ⟨xs, bound, test⟩ := compile_cover s h
  obtain ⟨runs, Q, _, ord, mono, size, inactive, same, budget⟩ := envelope xs c s.mate h
  exact ⟨_, bound.trans (Nat.mul_le_mul_right _ (cover_length ..)), runs, Q,
    ord, mono, size, inactive, same, fun E J => (test E J).trans (budget E J)⟩

end Max.Arithmetic.Farey
