import Max.Arithmetic.FourLogFareyLine

/-! Minimize over a whole Farey line. A cheaper mathematical basis can
fail a signed word check, so the fast path may only certify success. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogSeed
open FourLogReplay FourLogWordCuts FourLogPinned QuadraticCrossings

set_option autoImplicit false

variable {c m : Vector4} {h : Fin 4 → ℕ} {E : ℕ} {l : Line} {r : Lift} {k j : ℤ}

/-- Soundness and coverage compose through optional local minima.
In particular, no result rules out every competitor. -/
structure Minimum (h : Fin 4 → ℕ) (P : Terms → Prop) (result : Option Terms) : Prop where
  sound : ∀ t, result = some t → P t
  covers : ∀ t, P t → ∃ u, result = some u ∧ u.product h ≤ t.product h

/-- A single winner per input keeps the global comparison independent of
the number of candidates examined inside each family. -/
def least {α : Type} (h : Fin 4 → ℕ) (xs : List α) (f : α → Option Terms) : Option Terms :=
  (xs.filterMap f).argmin fun t => t.product h

theorem least_spec {α : Type} {xs : List α} {f : α → Option Terms} {P : Terms → Prop}
    (sound : ∀ i ∈ xs, ∀ t, f i = some t → P t)
    (covers : ∀ t, P t → ∃ i ∈ xs, ∃ u, f i = some u ∧ u.product h ≤ t.product h) :
    Minimum h P (least h xs f) := by
  constructor
  · intro t ht
    obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp (List.argmin_mem (Option.mem_def.mpr ht))
    exact sound i hi t eq
  · intro t ht
    obtain ⟨i, hi, u, hu, le⟩ := covers t ht
    have mem : u ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨i, hi, hu⟩
    unfold least
    cases eq : (xs.filterMap f).argmin (fun z => z.product h) with
    | none =>
      rw [List.argmin_eq_none.mp eq] at mem
      contradiction
    | some v =>
      exact ⟨v, rfl, (le_of_not_gt (List.not_lt_of_mem_argmin mem (Option.mem_def.mpr eq))).trans le⟩

/-- A fixed sign pair needs only one order. All six ordered differences
are constant on the line, and every other check is swap invariant. -/
private def orient (l : Line) (c m : Vector4) (x y : Bool) : Lift :=
  ⟨x, y, !decide (Ordered ((l.eval 0).terms c m ⟨x, y, false⟩))⟩

def orders (l : Line) (c m : Vector4) : List Lift :=
  let pick := orient l c m
  [pick false false, pick false true, pick true false, pick true true]

theorem orders_length (l : Line) (c m : Vector4) : (orders l c m).length = 4 := rfl

private lemma mem_orders (l : Line) (c m : Vector4) (x y : Bool) :
    orient l c m x y ∈ orders l c m := by
  cases x <;> cases y <;> simp [orders]

def Line.Admissible (l : Line) (c m : Vector4) (h : Fin 4 → ℕ) (E : ℕ) (r : Lift)
    (t : Terms) : Prop :=
  ∃ k, (l.eval k).Bounded E ∧ Ready h t ∧ (l.eval k).terms c m r = t

private def trial (w : Motion) (h : Fin 4 → ℕ) (l : Line) (E : ℕ) (k : ℤ) : Option Terms :=
  if (l.eval k).Bounded E then
    let t := materialize (w.eval k)
    if Ready h t then some t else none
  else none

private lemma trial_eq {w : Motion} {t : Terms} :
    trial w h l E k = some t ↔ (l.eval k).Bounded E ∧ Ready h t ∧ w.eval k = t := by
  by_cases eq : w.eval k = t
  · simp [trial, materialize_eq, eq]
  · simp [trial, materialize_eq, eq]

def pool (w : Motion) (h : Fin 4 → ℕ) (l : Line) (E : ℕ) : List ℤ :=
  let f := w.line
  shifts f.a f.b f.u f.v ++ (l.capCuts E ++ w.edges h)

/-- Before deduplication or testing any constraints, including zero weights. -/
theorem pool_length (w : Motion) (h : Fin 4 → ℕ) (l : Line) (E : ℕ) :
    (pool w h l E).length ≤ 153 := by
  simp only [pool, List.length_append]
  exact Nat.add_le_add (shifts_length ..)
    (Nat.add_le_add (l.capCuts_length E) (w.edges_length h))

private lemma coverage {w : Motion} (hf : Fixed w.line)
    (hk : (l.eval k).Bounded E) (ok : Ready h (w.eval k)) :
    ∃ j ∈ pool w h l E, (l.eval j).Bounded E ∧ Ready h (w.eval j) ∧
      (w.eval j).product h ≤ (w.eval k).product h := by
  let P := fun i => (l.eval i).Bounded E ∧ Ready h (w.eval i)
  let f := w.line
  have move (i) (hi : P i) (out : i ∉ l.capCuts E ++ w.edges h)
      (a) (near : a = i - 1 ∨ a = i + 1) : P a := by
    rw [List.mem_append, not_or] at out
    exact ⟨Line.bounded_inside hi.1 out.1 near, Motion.ready_inside hf hi.2 out.2 near⟩
  obtain ⟨j, mem, ⟨b, hr⟩, le⟩ := restricted h f.a f.b f.u f.v P (l.capCuts E ++ w.edges h)
    (fun i hi out => ⟨move i hi out _ (.inl rfl), move i hi out _ (.inr rfl)⟩) (k := k) ⟨hk, ok⟩
  exact ⟨j, mem, b, hr, le⟩

private def signed (l : Line) (c m : Vector4) (h : Fin 4 → ℕ) (E : ℕ) (r : Lift) :
    Option Terms :=
  let w := l.motion c m r
  if Ordered (w.eval 0) then least h (pool w h l E).eraseDups (trial w h l E) else none

private lemma signed_spec (hl : l.Unimodular) :
    Minimum h (l.Admissible c m h E r) (signed l c m h E r) := by
  let w := l.motion c m r
  have hf : Fixed w.line := Line.fixed hl c m r
  have at_k (i) : w.eval i = (l.eval i).terms c m r := l.eval_motion c m r i
  unfold signed
  dsimp only
  split
  · apply least_spec
    · intro i _ t eq
      obtain ⟨hi, hr, ht⟩ := trial_eq.mp eq
      exact ⟨i, hi, hr, (at_k i).symm.trans ht⟩
    · rintro t ⟨k, hk, hr, rfl⟩
      rw [← at_k] at hr ⊢
      obtain ⟨j, hj, hb, ok, le⟩ := coverage hf hk hr
      exact ⟨j, by simpa using hj, _, trial_eq.mpr ⟨hb, ok, rfl⟩, le⟩
  · rename_i bad
    refine ⟨by simp, ?_⟩
    rintro t ⟨k, _, hr, rfl⟩
    rw [← at_k] at hr
    exact absurd ((fixed_order hf k).mp hr.safe.det) bad

private def canonical : Lift := ⟨false, false, false⟩

theorem canonical_product (n : Node) (c m : Vector4) (h : Fin 4 → ℕ) (r : Lift) :
    (n.terms c m ⟨false, false, false⟩).product h = (n.terms c m r).product h := by
  have row (a b : ℤ) (u : Bool) :
      cost h (combine c m (Lift.sign u * a) (Lift.sign u * b)) =
        cost h (combine c m a b) := by
    have eq (i : Fin 4) : (combine c m (Lift.sign u * a) (Lift.sign u * b) i).natAbs =
        (combine c m a b i).natAbs := by
      unfold combine
      rw [mul_assoc, mul_assoc _ b, ← mul_add, Int.natAbs_mul,
        show (Lift.sign u).natAbs = 1 by cases u <;> rfl, one_mul]
    simp only [cost, eq]
  simp only [Node.terms, Bool.false_eq_true, ↓reduceIte]
  split <;> simp only [Terms.swap, Terms.product, row]
  exact mul_comm _ _

private def capped (l : Line) (c m : Vector4) (h : Fin 4 → ℕ) (E : ℕ) : Option Terms :=
  let w := l.motion c m canonical
  let f := w.line
  let ks := shifts f.a f.b f.u f.v ++ l.capCuts E
  least h ks.eraseDups fun k => if (l.eval k).Bounded E then some (materialize (w.eval k)) else none

private theorem capped_spec :
    Minimum h (fun t => ∃ k, (l.eval k).Bounded E ∧ (l.eval k).terms c m canonical = t)
      (capped l c m h E) := by
  let w := l.motion c m canonical
  let f := w.line
  apply least_spec
  · intro i _ t eq
    split at eq
    · rw [materialize_eq] at eq
      exact ⟨i, by assumption, (l.eval_motion c m canonical i).symm.trans (Option.some.inj eq)⟩
    · contradiction
  · rintro t ⟨k, hk, rfl⟩
    obtain ⟨i, hi, hb, le⟩ := restricted h f.a f.b f.u f.v
      (fun i => (l.eval i).Bounded E) (l.capCuts E) (fun _ ok out =>
        ⟨Line.bounded_inside ok out (.inl rfl), Line.bounded_inside ok out (.inr rfl)⟩) hk
    refine ⟨i, List.mem_eraseDups.mpr hi, w.eval i, by rw [if_pos hb, materialize_eq], ?_⟩
    rw [← l.eval_motion]
    exact le

theorem orders_cover {t : Terms} (hl : l.Unimodular)
    (ht : l.Admissible c m h E r t) :
    ∃ u ∈ orders l c m, ∃ v, l.Admissible c m h E u v ∧ v.product h = t.product h := by
  refine ⟨_, mem_orders l c m r.negU r.negV, ?_⟩
  rcases r with ⟨x, y, s⟩
  obtain ⟨k, hb, hr, rfl⟩ := ht
  let u : Lift := ⟨x, y, false⟩
  have fixed : Ordered ((l.eval k).terms c m u) ↔ Ordered ((l.eval 0).terms c m u) := by
    rw [← l.eval_motion, ← l.eval_motion]
    exact fixed_order (Line.fixed hl c m u) k
  by_cases ok : Ordered ((l.eval 0).terms c m u)
  · have ho : orient l c m x y = u := by simp [orient, u, ok]
    rw [ho]
    cases s
    · exact ⟨_, ⟨k, hb, hr, rfl⟩, rfl⟩
    · exact ⟨_, ⟨k, hb, hr.swap (fixed.mpr ok), rfl⟩, swap_product _ _⟩
  · have ho : orient l c m x y = ⟨x, y, true⟩ := by simpa [orient] using ok
    rw [ho]
    cases s
    · exact absurd (fixed.mp hr.safe.det) ok
    · exact ⟨_, ⟨k, hb, hr, rfl⟩, rfl⟩

private def fallback (l : Line) (c m : Vector4) (h : Fin 4 → ℕ) (E : ℕ) :=
  least h (orders l c m) (signed l c m h E)

private theorem fallback_spec (hl : l.Unimodular) :
    Minimum h (fun t => ∃ r, l.Admissible c m h E r t) (fallback l c m h E) := by
  apply least_spec
  · exact fun r _ t hs => ⟨r, (signed_spec hl).sound t hs⟩
  · rintro t ⟨r, ht⟩
    obtain ⟨u, mem, v, hv, eq⟩ := orders_cover hl ht
    obtain ⟨w, hw, le⟩ := (signed_spec hl).covers v hv
    exact ⟨u, mem, w, hw, le.trans_eq eq⟩

/-- Test the cheapest bounded pair before computing word crossings.
On failure, check all four signs in their admissible orders. -/
def Line.minimum (l : Line) (c m : Vector4) (h : Fin 4 → ℕ) (E : ℕ) : Option Terms :=
  match capped l c m h E with
  | none => none
  | some t => if Ready h t then some t else fallback l c m h E

theorem Line.minimum_spec (hl : l.Unimodular) :
    Minimum h (fun t => ∃ r, l.Admissible c m h E r t) (l.minimum c m h E) := by
  have spec := capped_spec (l := l) (c := c) (m := m) (h := h) (E := E)
  have cover (t : Terms) (ht : ∃ r, l.Admissible c m h E r t) :
      ∃ u, capped l c m h E = some u ∧ u.product h ≤ t.product h := by
    obtain ⟨r, k, hb, _, rfl⟩ := ht
    rw [← canonical_product _ _ _ _ r]
    exact spec.covers _ ⟨k, hb, rfl⟩
  unfold minimum
  cases eq : capped l c m h E with
  | none =>
    refine ⟨by simp, fun t ht => ?_⟩
    obtain ⟨u, hu, _⟩ := cover t ht
    rw [eq] at hu
    contradiction
  | some t =>
    dsimp only
    split
    · rename_i hr
      constructor
      · rintro _ hsome
        cases hsome
        obtain ⟨k, hb, he⟩ := spec.sound _ eq
        exact ⟨canonical, k, hb, hr, he⟩
      · intro u hu
        rw [← eq]
        exact cover u hu
    · exact fallback_spec hl

end Max.Arithmetic.Farey
