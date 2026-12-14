import Max.Heat.HarmonicLiftFrontier

/-!
# Reconstructing a truthful prefix strategy

Descend into the larger child while its demand exceeds the branch
budget. Ask for the first larger child that fits.
-/

namespace Max.HarmonicLiftFrontier

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive
open scoped Classical

set_option autoImplicit false

variable {x y i k m n : ℕ} {p q : Word} {live : Word → Bool}

theorem merge_bounds (room : x+y ≤ 2^i) : x+y ≤ merge i x y ∧ merge i x y ≤ 2^i := by
  obtain ⟨_, _, pair, _, _, eq⟩ := merge_alloc room
  have := pair.bound
  omega

theorem merge_comm (room : x+y ≤ 2^i) : merge i x y = merge i y x := by
  have bound {a b : ℕ} (le : a+b ≤ 2^i) : merge i b a ≤ merge i a b := by
    obtain ⟨l, r, pair, hl, hr, eq⟩ := merge_alloc le
    rw [← eq, Nat.add_comm]
    exact merge_le pair.swap hr hl
  exact le_antisymm (bound (by omega)) (bound room)

theorem merge_zero (le : y ≤ 2^i) : merge i 0 y = y := by
  apply le_antisymm
  · simpa using merge_le (Share.single le).swap le_rfl le_rfl
  simpa using (merge_bounds (x := 0) (y := y) (i := i) (by omega)).1

private theorem at_bit (order : y ≤ x) (room : x+y ≤ 2^i)
    (low : 2^k < merge i x y) (high : merge i x y ≤ 2^(k+1)) :
    merge i x y = 2^k + merge i (x-2^k) y := by
  have bounds := merge_bounds room
  have top : x+y ≤ 2^(k+1) := by omega
  have bot : 2^k < x+y := by
    by_contra! small
    rw [merge_invariant room small] at low
    exact low.not_ge (merge_bounds small).2
  rw [merge_invariant room top, merge, if_neg bot.not_ge]
  split
  · have small : x-2^k+y ≤ 2^k := by rw [Nat.pow_succ] at top; omega
    rw [merge_invariant small (show x-2^k+y ≤ 2^i by omega)]
  rw [if_neg (by omega : ¬2^k ≤ y), min_eq_right order, Nat.sub_eq_zero_of_le (by omega : x ≤ 2^k),
    merge_zero (by omega)]

theorem demand_children (live : Word → Bool) (p : Word) (m : ℕ) (a : Bool) :
    demand live p (m+1) = merge (m+1) (demand live (p ++ [a]) m)
      (demand live (p ++ [!a]) m) := by
  cases a
  · rfl
  rw [demand]
  apply merge_comm
  rw [Nat.pow_succ]
  have := demand_bound live (p ++ [false]) m
  have := demand_bound live (p ++ [true]) m
  omega

theorem demand_congr {other : Word → Bool}
    (eq : ∀ w ∈ extensions p m, live w = other w) :
    demand live p m = demand other p m := by
  induction m generalizing p with
  | zero => simp only [demand, eq p ⟨[], rfl, by simp⟩]
  | succ m ih =>
    rw [demand, demand, ih (p := p ++ [false]) (fun w hw => eq w (child _ _ _ hw)),
      ih (p := p ++ [true]) (fun w hw => eq w (child _ _ _ hw))]

theorem uniform {b : Bool} (same : ∀ w ∈ extensions p m, live w = b) :
    demand live p m = if b then 2^m else 0 := by
  induction m generalizing p with
  | zero => simp [demand, same p ⟨[], rfl, by simp⟩]
  | succ m ih =>
    rw [demand, ih (p := p ++ [false]) (fun w hw => same w (child _ _ _ hw)),
      ih (p := p ++ [true]) (fun w hw => same w (child _ _ _ hw))]
    cases b
    · exact merge_zero (Nat.zero_le _)
    have h := merge_bounds (x := 2^m) (y := 2^m) (i := m+1) (by rw [Nat.pow_succ]; omega)
    simp only [if_true]
    rw [Nat.pow_succ] at h ⊢
    omega

/-- Stop at a certified homogeneous block. -/
def score (hint : Word → ℕ → Option Bool) (live : Word → Bool) (p : Word) : ℕ → ℕ
  | 0 => if live p then 1 else 0
  | m+1 =>
    match hint p (m+1) with
    | some b => if b then 2^(m+1) else 0
    | none => merge (m+1) (score hint live (p ++ [false]) m) (score hint live (p ++ [true]) m)

theorem score_eq {hint : Word → ℕ → Option Bool}
    (valid : ∀ p m b, hint p m = some b → ∀ w ∈ extensions p m, live w = b)
    (p : Word) (m : ℕ) : score hint live p m = demand live p m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [score]
    split
    · exact (uniform (valid _ _ _ ‹_›)).symm
    rw [ih, ih, demand]

/-- The larger child, breaking ties to the left. -/
def larger (read : Word → ℕ → ℕ) (p : Word) (m : ℕ) :=
  decide (read (p ++ [false]) m < read (p ++ [true]) m)

def choose (read : Word → ℕ → ℕ) (k : ℕ) (p : Word) : ℕ → Word
  | 0 => p
  | m+1 =>
    let q := p ++ [larger read p m]
    if read q m ≤ 2^k then q else choose read k q m

def remove (live : Word → Bool) (q w : Word) : Bool :=
  if w.take q.length = q then false else live w

private theorem untouched {d : ℕ} (len : q.length + d = p.length + m)
    (apart : Disjoint (extensions p m) (extensions q d)) :
    demand (remove live q) p m = demand live p m := by
  apply demand_congr
  intro w hw
  have h : w.take q.length ≠ q := fun e =>
    Set.disjoint_left.mp apart hw ((prefix_iff (size len.symm hw)).mp e)
  simp [remove, h]

private theorem deleted (live : Word → Bool) (p : Word) (m : ℕ) :
    demand (remove live p) p m = 0 := by
  apply uniform (b := false)
  intro w hw
  have h := (prefix_iff (size rfl hw)).mpr hw
  simp [remove, h]

/-- With the smallest positive winning budget, the chosen prefix fits
on yes. On no, the demand drops by exactly the branch capacity. -/
theorem choose_spec (low : 2^k < demand live p m) (high : demand live p m ≤ 2^(k+1)) :
    let q := choose (demand live) k p m
    ∃ d, q.length+d = p.length+m ∧ extensions q d ⊆ extensions p m ∧
      demand live q d ≤ 2^k ∧ demand (remove live q) p m = demand live p m - 2^k := by
  induction m generalizing p with
  | zero =>
    have := demand_bound live p 0
    have := Nat.two_pow_pos k
    simp only [pow_zero] at *
    omega
  | succ m ih =>
    let a := larger (demand live) p m
    let u := p ++ [a]
    let v := p ++ [!a]
    have hu : u.length = p.length + 1 := by simp [u]
    have hv : v.length = p.length + 1 := by simp [v]
    have order : demand live v m ≤ demand live u m := by
      unfold v u a larger
      by_cases h : demand live (p ++ [false]) m < demand live (p ++ [true]) m
      · simpa [h] using h.le
      simpa [h] using le_of_not_gt h
    have eq : demand live p (m+1) = merge (m+1) (demand live u m) (demand live v m) :=
      demand_children live p m a
    have room : demand live u m + demand live v m ≤ 2^(m+1) := by
      rw [Nat.pow_succ]
      have := demand_bound live u m
      have := demand_bound live v m
      omega
    have bound := (merge_bounds room).1
    rw [eq] at low high
    have cut := at_bit order room low high
    have dis : Disjoint (extensions v m) (extensions u m) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨s, _, rfl⟩ ⟨t, _, he⟩
      cases ha : a <;> simp [u, v, ha] at he
    let q := choose (demand live) k p (m+1)
    have inner : ∃ d, q.length+d = u.length+m ∧ extensions q d ⊆ extensions u m ∧
        demand live q d ≤ 2^k ∧ demand (remove live q) u m = demand live u m - 2^k := by
      by_cases fit : demand live u m ≤ 2^k
      · have whole : q = u := by unfold q; rw [choose]; exact if_pos fit
        rw [whole, Nat.sub_eq_zero_of_le fit]
        exact ⟨m, rfl, Set.Subset.refl _, fit, deleted _ _ _⟩
      have down : q = choose (demand live) k u m := by unfold q; rw [choose]; exact if_neg fit
      rw [down]
      exact ih (lt_of_not_ge fit) (by omega)
    obtain ⟨d, len, sub, yes, no⟩ := inner
    have other := untouched (live := live) (show q.length+d = v.length+m by omega)
      (dis.mono_right sub)
    refine ⟨d, by change q.length+d = _; omega, sub.trans (child p m a), yes, ?_⟩
    change demand (remove live q) p (m+1) = _
    rw [demand_children _ p m a, no, other, eq]
    omega

/-- The selected word is a legal physical probe with two winning replies.
The score oracle may use any correct compression of the trie. -/
theorem next_probe {Q : Type*} {ask : Q → Word → Prop} (model : Represented ask n)
    (sel : Selects ask n) (len : p.length + m = n)
    {read : Word → ℕ → ℕ} (correct : ∀ p m, read p m = demand live p m)
    (low : 2^k < read p m) (high : read p m ≤ 2^(k+1)) :
    let prefixWord := choose read k p m
    ∃ q, (∀ w : Word, w.length = n → (ask q w ↔ w.take prefixWord.length = prefixWord)) ∧
      ∀ b, Wins ask k 0 (update ask (initial (region live p m) 0) q b) := by
  have eq : read = demand live := funext fun a => funext (correct a)
  subst read
  let u := choose (demand live) k p m
  obtain ⟨d, l, sub, yes, no⟩ := choose_spec low high
  have lu : u.length + d = n := l.trans len
  obtain ⟨q, test⟩ := sel u (by omega)
  refine ⟨q, test, ?_⟩
  intro b
  rw [answer]
  by_cases pos : b
  · have eq : {w ∈ region live p m | ask q w = b} = region live u d := by
      ext w
      constructor
      · rintro ⟨⟨hw, live⟩, hit⟩
        have lw := size len hw
        exact ⟨(prefix_iff (lw.trans lu.symm)).mp ((test w lw).mp (hit.mpr pos)), live⟩
      rintro ⟨hw, live⟩
      have lw := size lu hw
      have hit := (test w lw).mpr ((prefix_iff (lw.trans lu.symm)).mpr hw)
      exact ⟨⟨sub hw, live⟩, propext (iff_of_true hit pos)⟩
    rw [eq]
    exact (exact_budget model sel lu _).mpr yes
  have eq : {w ∈ region live p m | ask q w = b} = region (remove live u) p m := by
    ext w
    by_cases hw : w ∈ extensions p m
    · simp [region, hw, test w (size len hw), pos, remove]
      exact and_comm
    simp [region, hw]
  rw [eq]
  apply (exact_budget model sel len _).mpr
  change demand (remove live u) p m = _ at no
  rw [Nat.pow_succ] at high
  omega

/-- Both exteriors contain five leaves. One splits 4+1, the other 3+2.
The interior is always leaves 0, 1, 2. -/
def sample (spread : Bool) : Word → Bool
  | [false, a, b, c] => !a && !(b && c)
  | [true, a, b, c] =>
    if spread then (!a && !(b && c)) || (a && !b)
    else !a || (!b && !c)
  | _ => false

theorem sample_size (spread : Bool) :
    ((HarmonicLiftRobust.words 4).filter fun w =>
      w.take 1 = [true] ∧ sample spread w).card = 5 := by
  cases spread <;> decide

theorem equal_cost {Q : Type*} {ask : Q → Word → Prop} (model : Represented ask 4)
    (sel : Selects ask 4) (spread : Bool) :
    (Solves ask k (region (sample spread) [true] 3) ↔ 3 ≤ k) ∧
    (Solves ask k (region (sample spread) [] 4) ↔ (if spread then 4 else 3) ≤ k) := by
  rw [exact_budget model sel (by decide : [true].length + 3 = 4),
    exact_budget model sel (by decide : ([] : Word).length + 4 = 4)]
  have bounds {d h : ℕ} (low : 2^h < d) (high : d ≤ 2^(h+1)) :
      d ≤ 2^k ↔ h+1 ≤ k := by
    constructor
    · intro le
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (low.trans_le le)
    exact fun le => high.trans (Nat.pow_le_pow_right (by decide) le)
  cases spread
  · exact ⟨bounds (h := 2) (by decide) (by decide), bounds (h := 2) (by decide) (by decide)⟩
  exact ⟨bounds (h := 2) (by decide) (by decide), bounds (h := 3) (by decide) (by decide)⟩

/-- Changing a prefix to another one of equal demand preserves the
demand at every ancestor, whatever the truthful exterior. -/
theorem substitute {other : Word → Bool} (path : Word)
    (same : demand live (p ++ path) m = demand other (p ++ path) m)
    (outside : ∀ w ∈ extensions p (m+path.length),
      w ∉ extensions (p ++ path) m → live w = other w) :
    demand live p (m+path.length) = demand other p (m+path.length) := by
  induction path generalizing p with
  | nil => simpa using same
  | cons a path ih =>
    have head : p ++ a :: path = (p ++ [a]) ++ path := by simp
    rw [head] at same outside
    simp only [List.length_cons, ← Nat.add_assoc] at outside ⊢
    rw [demand_children live _ _ a, demand_children other _ _ a]
    have inward := ih same (fun w hw => outside w (child _ _ _ hw))
    rw [inward]
    congr 1
    apply demand_congr
    intro w hw
    apply outside w (child _ _ _ hw)
    obtain ⟨v, _, rfl⟩ := hw
    rintro ⟨u, _, eq⟩
    cases a <;> simp at eq

section Spill

open HarmonicLiftVacancies

/-- Exact one-lie membership test with an arbitrary truthful spill.
No saturation, cardinality or internal cost assumption on the spill. -/
theorem membership_demand {Q : Type*} {ask : Q → Word → Prop}
    (model : Represented ask n) (sel : Selects ask n) (len : p.length + m = n)
    {w v : Word → ℕ} (far : Away n p m v)
    (truth : ∀ x ∈ extensions p m, w x ≤ 1) (cap : ∀ x, v x ≤ 2)
    (rest : Wins ask m 0 v)
    (support : ∀ x : Word, x.length = n →
      (live x ↔ 0 < join p m w (fun y => v y - 1) x)) :
    Wins ask (m+1) 0 (join p m w v) ↔ demand live [] n ≤ 2^m := by
  rw [membership model sel len far truth cap rest,
    ← exact_budget model sel (by simp : ([] : Word).length + n = n)]
  have eq : join p m w (fun y => v y - 1) = initial (region live [] n) 0 := by
    funext x
    have bound : join p m w (fun y => v y - 1) x ≤ 1 := by
      unfold join
      split
      · exact truth x ‹_›
      change v x - 1 ≤ 1
      have := cap x
      omega
    have valid (pos : 0 < join p m w (fun y => v y - 1) x) : x.length = n := by
      unfold join at pos
      split at pos
      · exact size len ‹_›
      change 0 < v x - 1 at pos
      exact (far x (by omega)).1
    by_cases hx : x.length = n
    · simp only [initial, region, extensions_nil, Set.mem_setOf_eq, hx, true_and, support x hx]
      split <;> omega
    have := mt valid hx
    simp [initial, region, extensions_nil, hx]
    omega
  rw [eq]

end Spill

section Separation

variable {Q : Type*} {ask : Q → Word → Prop}

/-- Every integer in the range occurs. Fill one child before using the other. -/
theorem realize (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (le : x ≤ 2^m) :
    ∃ s ⊆ extensions p m, Profile ask s x := by
  induction m generalizing x p with
  | zero =>
    have small : x ≤ 1 := le
    by_cases zero : x = 0
    · exact ⟨∅, Set.empty_subset _, by simpa [zero] using (leaf (ask := ask)
        (Set.subsingleton_empty (α := Word)))⟩
    refine ⟨{p}, Set.singleton_subset_iff.mpr ⟨[], rfl, by simp⟩, ?_⟩
    simpa [show x = 1 by omega] using leaf (ask := ask) (s := {p}) Set.subsingleton_singleton
  | succ m ih =>
    have left : (p ++ [false]).length + m = n := by simp; omega
    have right : (p ++ [true]).length + m = n := by simp; omega
    by_cases half : x ≤ 2^m
    · obtain ⟨s, sub, profile⟩ := ih left half
      exact ⟨s, sub.trans (child _ _ _), profile⟩
    have room : x-2^m ≤ 2^m := by rw [Nat.pow_succ] at le; omega
    obtain ⟨s, a, ha⟩ := ih left (le_refl (2^m))
    obtain ⟨t, b, hb⟩ := ih right room
    have bound : 2^m+(x-2^m) ≤ 2^(m+1) := by omega
    have pair := Profile.join ((siblings model sel len).sub a b) ha hb bound
    rw [merge, if_neg (by omega : ¬2^m+(x-2^m) ≤ 2^m), if_pos le_rfl, Nat.sub_self,
      merge_zero room, Nat.add_sub_of_le (by omega)] at pair
    exact ⟨s ∪ t, Set.union_subset (a.trans (child _ _ _)) (b.trans (child _ _ _)), pair⟩

/-- A single budget and truthful sibling tests already distinguish all
unequal demands. Together with substitution this gives the exact equivalence. -/
theorem sibling_equivalence (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + (m+1) = n) {u v : Word → Bool} :
    demand u (p ++ [false]) m = demand v (p ++ [false]) m ↔
      ∀ t ⊆ extensions (p ++ [true]) m,
        (Solves ask m (region u (p ++ [false]) m ∪ t) ↔
          Solves ask m (region v (p ++ [false]) m ∪ t)) := by
  have left : (p ++ [false]).length + m = n := by simp; omega
  have right : (p ++ [true]).length + m = n := by simp; omega
  have price (w : Word → Bool) {t : Set Word} (sub : t ⊆ extensions (p ++ [true]) m)
      {z : ℕ} (ht : Profile ask t z) :
      Solves ask m (region w (p ++ [false]) m ∪ t) ↔ demand w (p ++ [false]) m + z ≤ 2^m :=
    Profile.add ((siblings model sel len).sub (fun _ h => h.1) sub)
      (demand_spec model sel left w) ht
  constructor
  · intro same t sub
    let w : Word → Bool := fun x => decide (x ∈ t)
    have eq : region w (p ++ [true]) m = t := by
      ext x
      simp [region, w, and_iff_right_of_imp (fun h => sub h)]
    have ht := demand_spec model sel right w
    rw [eq] at ht
    rw [price u sub ht, price v sub ht, same]
  intro indistinguishable
  have cap (z : ℕ) (le : z ≤ 2^m) :
      demand u (p ++ [false]) m ≤ z ↔ demand v (p ++ [false]) m ≤ z := by
    obtain ⟨t, sub, ht⟩ := realize model sel right (Nat.sub_le (2^m) z)
    have h := indistinguishable t sub
    rw [price u sub ht, price v sub ht] at h
    omega
  exact le_antisymm ((cap _ (demand_bound v _ _)).mpr le_rfl)
    ((cap _ (demand_bound u _ _)).mp le_rfl)

end Separation

end Max.HarmonicLiftFrontier
