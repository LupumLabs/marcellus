import Max.Heat.HarmonicLiftVacancies

/-!
# Truthful terminal search by prefix cuts

Along the all-negative path, an affirmative branch with k probes left
occupies a slot of size 2^k. The last terminal occupies a unit slot.
A prefix exports the minimum total size of the slots it needs.
-/

namespace Max.HarmonicLiftFrontier

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRobust
open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {s t : Set A} {k c l r : ℕ}

abbrev Solves (ask : Q → A → Prop) (k : ℕ) (s : Set A) :=
  Wins ask k 0 (initial s 0)

theorem answer (ask : Q → A → Prop) (s : Set A) (q : Q) (b : Prop) :
    update ask (initial s 0) q b = initial {x ∈ s | ask q x = b} 0 := by
  funext x
  by_cases h : x ∈ s <;> by_cases e : ask q x = b <;> simp [initial, update, h, e]
  tauto

private theorem finish : Done (initial s 0) ↔ s.Subsingleton := by
  have eq : {x | 0 < initial s 0 x} = s := by ext x; by_cases hx : x ∈ s <;> simp [initial, hx]
  unfold Done
  rw [eq]

private theorem move :
    Solves ask (k+1) s ↔ s.Subsingleton ∨ ∃ q,
      Solves ask k (s ∩ {x | ask q x}) ∧ Solves ask k (s \ {x | ask q x}) := by
  constructor
  · rintro (stop | ⟨q, _, next⟩)
    · exact .inl (finish.mp stop)
    right
    refine ⟨q, ?_, ?_⟩
    · simpa only [answer, eq_iff_iff, iff_true] using! next True
    · simpa only [answer, eq_iff_iff, iff_false] using! next False
  rintro (stop | ⟨q, yes, no⟩)
  · exact done (finish.mpr stop)
  apply step q
  intro b
  rw [answer]
  by_cases h : b
  · simpa only [h, eq_iff_iff, iff_true] using! yes
  simpa only [h, eq_iff_iff, iff_false] using! no

/-- A strategy with k slots for questions and a final slot for a terminal.
Only the slots used on the all-negative path count against c. -/
def Fits (ask : Q → A → Prop) : ℕ → ℕ → Set A → Prop
  | 0, c, s => s = ∅ ∨ 1 ≤ c ∧ s.Subsingleton
  | k+1, c, s => Fits ask k c s ∨ 2^k ≤ c ∧ ∃ q,
      Solves ask k (s ∩ {x | ask q x}) ∧ Fits ask k (c - 2^k) (s \ {x | ask q x})

theorem Fits.mono {d : ℕ} (h : Fits ask k c s) (le : c ≤ d) : Fits ask k d s := by
  induction k generalizing c d s with
  | zero => simp only [Fits] at h ⊢; grind
  | succ k ih =>
    rcases h with skip | ⟨high, q, yes, no⟩
    · exact .inl (ih skip le)
    exact .inr ⟨high.trans le, q, yes, ih no (Nat.sub_le_sub_right le _)⟩

theorem Fits.solves (h : Fits ask k c s) : Solves ask k s := by
  induction k generalizing s c with
  | zero =>
    apply finish.mpr
    rcases h with rfl | ⟨_, stop⟩
    · exact Set.subsingleton_empty
    exact stop
  | succ k ih =>
    rcases h with skip | ⟨_, q, yes, no⟩
    · exact (ih skip).pad (Nat.le_succ _)
    exact move.mpr (.inr ⟨q, yes, ih no⟩)

private theorem singleton_fit (stop : s.Subsingleton) (pos : 1 ≤ c) :
    Fits ask k c s := by
  induction k with
  | zero => exact .inr ⟨pos, stop⟩
  | succ k ih => exact .inl ih

private theorem empty_fit : Fits ask k c ∅ := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih => exact .inl ih

theorem full : Fits ask k (2^k) s ↔ Solves ask k s := by
  refine ⟨Fits.solves, ?_⟩
  induction k generalizing s with
  | zero => exact fun h => .inr ⟨by decide, finish.mp h⟩
  | succ k ih =>
    intro h
    rcases move.mp h with stop | ⟨q, yes, no⟩
    · exact singleton_fit stop (Nat.two_pow_pos _)
    rw [Nat.pow_succ]
    exact .inr ⟨by omega, q, yes, (ih no).mono (by omega)⟩

private theorem Fits.lower (h : Fits ask (k+1) c s) (le : c ≤ 2^k) : Fits ask k c s := by
  rcases h with skip | ⟨high, q, yes, no⟩
  · exact skip
  have zero {a : Set A} {i : ℕ} (f : Fits ask i 0 a) : a = ∅ := by
    induction i with
    | zero => simp [Fits] at f; exact f
    | succ i ih =>
      rcases f with skip | ⟨big, _⟩
      · exact ih skip
      exact ((Nat.two_pow_pos i).not_ge big).elim
  have eq := le.antisymm high
  rw [eq, Nat.sub_self] at no
  have sub : s ⊆ {x | ask q x} := Set.sdiff_eq_empty.mp (zero no)
  rw [Set.inter_eq_self_of_subset_left sub] at yes
  rw [eq]
  exact full.mpr yes

/-- Disjoint allocations of the slots 1, 1, 2, ..., 2^(k-1). -/
def Share : ℕ → ℕ → ℕ → Prop
  | 0, l, r => l+r ≤ 1
  | k+1, l, r => Share k l r ∨
      (∃ a, l = 2^k+a ∧ Share k a r) ∨ (∃ b, r = 2^k+b ∧ Share k l b)

theorem Share.bound (h : Share k l r) : l+r ≤ 2^k := by
  induction k generalizing l r with
  | zero => exact h
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases h with skip | ⟨a, rfl, rest⟩ | ⟨b, rfl, rest⟩ <;> specialize ih ‹_› <;> omega

/-- The two sides admit separate membership probes. Every other probe
either misses one side or contains both. -/
structure Fork (ask : Q → A → Prop) (s t : Set A) : Prop where
  left : ∃ q, s ⊆ {x | ask q x} ∧ Disjoint t {x | ask q x}
  right : ∃ q, t ⊆ {x | ask q x} ∧ Disjoint s {x | ask q x}
  cuts : ∀ q, Disjoint t {x | ask q x} ∨ Disjoint s {x | ask q x} ∨
    s ∪ t ⊆ {x | ask q x}

theorem Fork.symm (f : Fork ask s t) : Fork ask t s where
  left := f.right
  right := f.left
  cuts q := by rw [Set.union_comm]; rcases f.cuts q with h | h | h <;> tauto

theorem Fork.sub (f : Fork ask s t) {a b : Set A} (hs : a ⊆ s) (ht : b ⊆ t) :
    Fork ask a b where
  left := by
    obtain ⟨q, hit, miss⟩ := f.left
    exact ⟨q, hs.trans hit, miss.mono_left ht⟩
  right := by
    obtain ⟨q, hit, miss⟩ := f.right
    exact ⟨q, ht.trans hit, miss.mono_left hs⟩
  cuts q := by
    rcases f.cuts q with h | h | h
    · exact .inl (h.mono_left ht)
    · exact .inr (.inl (h.mono_left hs))
    exact .inr (.inr ((Set.union_subset_union hs ht).trans h))

private def Alloc (ask : Q → A → Prop) (k c : ℕ) (s t : Set A) :=
  ∃ a b, Share k a b ∧ a+b ≤ c ∧ Fits ask k a s ∧ Fits ask k b t

theorem Share.swap (h : Share k l r) : Share k r l := by
  induction k generalizing l r with
  | zero => simp only [Share] at h ⊢; omega
  | succ k ih =>
    rcases h with skip | ⟨a, rfl, rest⟩ | ⟨b, rfl, rest⟩
    · exact .inl (ih skip)
    · exact .inr (.inr ⟨a, rfl, ih rest⟩)
    exact .inr (.inl ⟨b, rfl, ih rest⟩)

private theorem Alloc.swap (h : Alloc ask k c s t) : Alloc ask k c t s := by
  obtain ⟨a, b, share, cost, l, r⟩ := h
  exact ⟨b, a, share.swap, by omega, r, l⟩

private theorem Alloc.skip {d : ℕ} (h : Alloc ask k c s t) (le : c ≤ d) :
    Alloc ask (k+1) d s t := by
  obtain ⟨a, b, share, cost, l, r⟩ := h
  exact ⟨a, b, .inl share, cost.trans le, .inl l, .inl r⟩

private theorem Alloc.buy (high : 2^k ≤ c) {q : Q}
    (yes : Solves ask k (s ∩ {x | ask q x}))
    (no : Alloc ask k (c - 2^k) (s \ {x | ask q x}) t) : Alloc ask (k+1) c s t := by
  obtain ⟨a, b, share, cost, l, r⟩ := no
  exact ⟨2^k+a, b, .inr (.inl ⟨a, rfl, share⟩), by omega,
    .inr ⟨by omega, q, yes, l.mono (by omega)⟩, .inl r⟩

private theorem untouched {a b : Set A} (h : Disjoint a b) : a \ b = a := by
  ext x
  simp only [Set.mem_sdiff]
  exact ⟨And.left, fun hx => ⟨hx, Set.disjoint_left.mp h hx⟩⟩

private theorem split (f : Fork ask s t) (h : Fits ask k c (s ∪ t)) : Alloc ask k c s t := by
  induction k generalizing c s t with
  | zero =>
    have either : s = ∅ ∨ t = ∅ := by
      rcases h with eq | ⟨_, stop⟩
      · exact .inl (by grind)
      by_contra! ne
      obtain ⟨x, hx⟩ := ne.1
      obtain ⟨y, hy⟩ := ne.2
      obtain ⟨_, hit, miss⟩ := f.left
      have eq := stop (Set.mem_union_left t hx) (Set.mem_union_right s hy)
      exact Set.disjoint_left.mp miss hy (eq ▸ hit hx)
    have single {u : Set A} (hu : Fits ask 0 c u) : Alloc ask 0 c u ∅ := by
      rcases hu with rfl | ⟨pos, stop⟩
      · exact ⟨0, 0, by simp [Share], by omega, empty_fit, empty_fit⟩
      exact ⟨1, 0, by simp [Share], by omega, .inr ⟨le_rfl, stop⟩, empty_fit⟩
    rcases either with rfl | rfl
    · rw [Set.empty_union] at h
      exact (single h).swap
    rw [Set.union_empty] at h
    exact single h
  | succ k ih =>
    rcases h with skip | ⟨high, q, yes, no⟩
    · exact (ih f skip).skip le_rfl
    have buy {a b : Set A} (fork : Fork ask a b) (miss : Disjoint b {x | ask q x})
        (pos : Solves ask k ((a ∪ b) ∩ {x | ask q x}))
        (neg : Fits ask k (c-2^k) ((a ∪ b) \ {x | ask q x})) : Alloc ask (k+1) c a b := by
      rw [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp miss,
        Set.union_empty] at pos
      rw [Set.union_sdiff_distrib, untouched miss] at neg
      exact Alloc.buy high pos (ih (fork.sub Set.sdiff_subset (Set.Subset.refl _)) neg)
    rcases f.cuts q with miss | miss | cover
    · exact buy f miss yes no
    · rw [Set.union_comm] at yes no
      exact (buy f.symm miss yes no).swap
    rw [Set.inter_eq_self_of_subset_left cover] at yes
    exact (ih f (full.mpr yes)).skip high

private theorem spend (f : Fork ask s t) (h : Fits ask (k+1) (2^k+l) s) :
    ∃ q, Disjoint t {x | ask q x} ∧ Solves ask k (s ∩ {x | ask q x}) ∧
      Fits ask k l (s \ {x | ask q x}) := by
  have whole (win : Solves ask k s) :
      ∃ q, Disjoint t {x | ask q x} ∧ Solves ask k (s ∩ {x | ask q x}) ∧
        Fits ask k l (s \ {x | ask q x}) := by
    obtain ⟨q, hit, miss⟩ := f.left
    refine ⟨q, miss, ?_, ?_⟩
    · rwa [Set.inter_eq_self_of_subset_left hit]
    rw [Set.sdiff_eq_empty.mpr hit]
    exact empty_fit
  rcases h with skip | ⟨_, q, yes, no⟩
  · exact whole skip.solves
  rw [Nat.add_sub_cancel_left] at no
  rcases f.cuts q with miss | miss | cover
  · exact ⟨q, miss, yes, no⟩
  · rw [untouched miss] at no
    exact whole no.solves
  rw [Set.inter_eq_self_of_subset_left (Set.subset_union_left.trans cover)] at yes
  exact whole yes

private theorem combine (f : Fork ask s t) (share : Share k l r)
    (a : Fits ask k l s) (b : Fits ask k r t) : Fits ask k (l+r) (s ∪ t) := by
  induction k generalizing l r s t with
  | zero =>
    simp only [Share] at share
    rcases a with rfl | ⟨pos, stop⟩
    · rw [Set.empty_union]
      exact b.mono (by omega)
    rcases b with rfl | ⟨_, _⟩
    · rw [Set.union_empty]
      exact .inr ⟨by omega, stop⟩
    omega
  | succ k ih =>
    have useLeft {u v : Set A} {i j : ℕ} (fork : Fork ask u v) (pair : Share k i j)
        (left : Fits ask (k+1) (2^k+i) u) (right : Fits ask (k+1) j v) :
        Fits ask (k+1) (2^k+i+j) (u ∪ v) := by
      obtain ⟨q, miss, yes, no⟩ := spend fork left
      have := pair.bound
      refine .inr ⟨by omega, q, ?_, ?_⟩
      · rwa [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp miss,
          Set.union_empty]
      rw [Set.union_sdiff_distrib, untouched miss]
      exact (ih (fork.sub Set.sdiff_subset (Set.Subset.refl _)) pair no
        (right.lower (by omega))).mono (by omega)
    rcases share with skip | ⟨i, rfl, rest⟩ | ⟨j, rfl, rest⟩
    · have := skip.bound
      exact .inl (ih f skip (a.lower (by omega)) (b.lower (by omega)))
    · exact useLeft f rest a b
    rw [Nat.add_comm l, Set.union_comm]
    exact useLeft f.symm rest.swap b a

theorem allocation (f : Fork ask s t) :
    Fits ask k c (s ∪ t) ↔ ∃ a b, Share k a b ∧ a+b ≤ c ∧ Fits ask k a s ∧ Fits ask k b t := by
  refine ⟨split f, ?_⟩
  rintro ⟨a, b, pair, cost, left, right⟩
  exact (combine f pair left right).mono cost

theorem Share.full_sum (eq : l+r = 2^k) : Share k l r := by
  induction k generalizing l r with
  | zero => simp [Share] at *; omega
  | succ k ih =>
    rw [Nat.pow_succ] at eq
    by_cases big : 2^k ≤ l
    · exact .inr (.inl ⟨l-2^k, by omega, ih (by omega)⟩)
    exact .inr (.inr ⟨r-2^k, by omega, ih (by omega)⟩)

/-- At the root every split of the full capacity is available. -/
theorem sum_test (f : Fork ask s t) :
    Solves ask k (s ∪ t) ↔ ∃ a b, a+b ≤ 2^k ∧ Fits ask k a s ∧ Fits ask k b t := by
  rw [← full, allocation f]
  constructor
  · rintro ⟨a, b, _, cost, left, right⟩
    exact ⟨a, b, cost, left, right⟩
  rintro ⟨a, b, cost, left, right⟩
  exact ⟨a, 2^k-a, Share.full_sum (by omega), by omega, left, right.mono (by omega)⟩

/-- Smallest joint allocation for demands x and y when x+y ≤ 2^k.
Only one recursive call is needed at each bit. -/
def merge : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => x+y
  | k+1, x, y =>
    if x+y ≤ 2^k then merge k x y
    else if 2^k ≤ x then 2^k + merge k (x-2^k) y
    else if 2^k ≤ y then 2^k + merge k x (y-2^k)
    else 2^k + min x y

variable {x y : ℕ}

theorem Share.single {i : ℕ} (le : i ≤ 2^k) : Share k i 0 := by
  induction k generalizing i with
  | zero => simp [Share]; exact le
  | succ k ih =>
    rw [Nat.pow_succ] at le
    by_cases small : i ≤ 2^k
    · exact .inl (ih small)
    exact .inr (.inl ⟨i-2^k, by omega, ih (by omega)⟩)

theorem merge_alloc (room : x+y ≤ 2^k) :
    ∃ a b, Share k a b ∧ x ≤ a ∧ y ≤ b ∧ a+b = merge k x y := by
  induction k generalizing x y with
  | zero => exact ⟨x, y, room, le_rfl, le_rfl, rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at room
    rw [merge]
    split
    · obtain ⟨a, b, pair, left, right, cost⟩ := ih ‹_›
      exact ⟨a, b, .inl pair, left, right, cost⟩
    split
    · obtain ⟨a, b, pair, left, right, cost⟩ := ih (x := x-2^k) (y := y) (by omega)
      exact ⟨2^k+a, b, .inr (.inl ⟨a, rfl, pair⟩), by omega, right, by omega⟩
    split
    · obtain ⟨a, b, pair, left, right, cost⟩ := ih (x := x) (y := y-2^k) (by omega)
      exact ⟨a, 2^k+b, .inr (.inr ⟨b, rfl, pair⟩), left, by omega, by omega⟩
    by_cases lt : x ≤ y
    · exact ⟨x, 2^k, .inr (.inr ⟨0, by omega, Share.single (by omega)⟩), le_rfl, by omega, by omega⟩
    exact ⟨2^k, y, .inr (.inl ⟨0, by omega, (Share.single (by omega)).swap⟩),
      by omega, le_rfl, by omega⟩

theorem merge_le (pair : Share k l r) (left : x ≤ l) (right : y ≤ r) :
    merge k x y ≤ l+r := by
  induction k generalizing x y l r with
  | zero => simp only [merge]; omega
  | succ k ih =>
    rw [merge]
    split
    · rename_i low
      rcases pair with skip | ⟨i, rfl, _⟩ | ⟨j, rfl, _⟩
      · exact ih skip left right
      · obtain ⟨a, b, h, _, _, eq⟩ := merge_alloc low
        have := h.bound
        omega
      obtain ⟨a, b, h, _, _, eq⟩ := merge_alloc low
      have := h.bound
      omega
    rcases pair with skip | ⟨i, rfl, rest⟩ | ⟨j, rfl, rest⟩
    · have := skip.bound
      omega
    · have := rest.bound
      split
      · have := ih rest (x := x-2^k) (by omega) right
        omega
      split
      · have eq : merge k x (y-2^k) ≤ x := by
          have h := ih (Share.single (i := x) (by omega)) le_rfl (y := y-2^k) (by omega)
          omega
        omega
      omega
    have := rest.bound
    split
    · have eq : merge k (x-2^k) y ≤ y := by
        have h := ih (Share.single (i := y) (by omega)).swap (x := x-2^k) (by omega) le_rfl
        omega
      omega
    split
    · have := ih rest left (y := y-2^k) (by omega)
      omega
    omega

private theorem stable {i j : ℕ} (low : x+y ≤ 2^i) (le : i ≤ j) :
    merge j x y = merge i x y := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    have bound : x+y ≤ 2^j := low.trans (Nat.pow_le_pow_right (by decide) le)
    rwa [merge, if_pos bound]

theorem merge_invariant {i j : ℕ} (hi : x+y ≤ 2^i) (hj : x+y ≤ 2^j) :
    merge i x y = merge j x y := by
  rcases le_total i j with h | h
  · exact (stable hi h).symm
  exact stable hj h

/-- A demand is valid under every external budget and horizon. -/
def Profile (ask : Q → A → Prop) (s : Set A) (x : ℕ) : Prop :=
  ∀ k c, Fits ask k c s ↔ x ≤ c ∧ x ≤ 2^k

theorem Profile.solves (p : Profile ask s x) :
    Solves ask k s ↔ x ≤ 2^k := by rw [← full, p, and_self]

theorem Profile.add (f : Fork ask s t) (a : Profile ask s x) (b : Profile ask t y) :
    Solves ask k (s ∪ t) ↔ x+y ≤ 2^k := by
  rw [sum_test f]
  constructor
  · rintro ⟨l, r, cost, hs, ht⟩
    exact (Nat.add_le_add ((a _ _).mp hs).1 ((b _ _).mp ht).1).trans cost
  intro cost
  exact ⟨x, y, cost, (a _ _).mpr ⟨le_rfl, by omega⟩, (b _ _).mpr ⟨le_rfl, by omega⟩⟩

theorem Profile.join (f : Fork ask s t) (a : Profile ask s x) (b : Profile ask t y)
    (room : x+y ≤ 2^k) : Profile ask (s ∪ t) (merge k x y) := by
  intro i c
  rw [allocation f]
  constructor
  · rintro ⟨l, r, pair, cost, hs, ht⟩
    have left := ((a _ _).mp hs).1
    have right := ((b _ _).mp ht).1
    have bound := pair.bound
    rw [merge_invariant room (show x+y ≤ 2^i by omega)]
    exact ⟨(merge_le pair left right).trans cost, (merge_le pair left right).trans bound⟩
  rintro ⟨cost, bound⟩
  obtain ⟨_, _, _, left, right, eq⟩ := merge_alloc room
  have small : x+y ≤ 2^i := by omega
  obtain ⟨l, r, pair, hl, hr, sum⟩ := merge_alloc small
  rw [merge_invariant small room] at sum
  exact ⟨l, r, pair, by omega, (a _ _).mpr ⟨hl, by omega⟩, (b _ _).mpr ⟨hr, by omega⟩⟩

theorem leaf (stop : s.Subsingleton) :
    Profile ask s (if s = ∅ then 0 else 1) := by
  intro k c
  split
  · subst s
    exact iff_of_true empty_fit ⟨Nat.zero_le _, Nat.zero_le _⟩
  rename_i nonempty
  refine ⟨fun h => ⟨?_, Nat.two_pow_pos _⟩, fun h => singleton_fit stop h.1⟩
  induction k with
  | zero => exact (Or.resolve_left h nonempty).1
  | succ k ih =>
    rcases h with skip | ⟨high, _⟩
    · exact ih skip
    exact (Nat.two_pow_pos _).trans_le high

section Prefix

variable {Q : Type*} {ask : Q → Word → Prop} {p : Word} {m n : ℕ}

theorem size (len : p.length + m = n) {w : Word} (h : w ∈ extensions p m) :
    w.length = n := by
  obtain ⟨u, hu, rfl⟩ := h
  simp [hu, len]

private theorem test (sel : Selects ask n) (len : p.length + m = n) :
    ∃ q, ∀ w : Word, w.length = n → (ask q w ↔ w ∈ extensions p m) := by
  obtain ⟨q, tq⟩ := sel p (by omega)
  exact ⟨q, fun w hw => (tq w hw).trans (prefix_iff (hw.trans len.symm))⟩

theorem child (p : Word) (m : ℕ) (b : Bool) :
    extensions (p ++ [b]) m ⊆ extensions p (m+1) := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨b :: u, by simp [hu], by simp⟩

theorem children_disjoint (p : Word) (m : ℕ) :
    Disjoint (extensions (p ++ [false]) m) (extensions (p ++ [true]) m) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, _, rfl⟩ ⟨v, _, eq⟩
  simp at eq

theorem siblings (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + (m+1) = n) :
    Fork ask (extensions (p ++ [false]) m) (extensions (p ++ [true]) m) := by
  have h0 : (p ++ [false]).length + m = n := by simp; omega
  have h1 : (p ++ [true]).length + m = n := by simp; omega
  obtain ⟨a, ta⟩ := test sel h0
  obtain ⟨b, tb⟩ := test sel h1
  have dis := children_disjoint p m
  refine ⟨⟨a, fun x hx => (ta x (size h0 hx)).mpr hx, Set.disjoint_left.mpr ?_⟩,
    ⟨b, fun x hx => (tb x (size h1 hx)).mpr hx, Set.disjoint_left.mpr ?_⟩, ?_⟩
  · exact fun x hx hit => Set.disjoint_left.mp dis ((ta x (size h1 hx)).mp hit) hx
  · exact fun x hx hit => Set.disjoint_left.mp dis hx ((tb x (size h0 hx)).mp hit)
  intro q
  by_cases miss : Disjoint (extensions (p ++ [true]) m) {x | ask q x}
  · exact .inl miss
  by_cases other : Disjoint (extensions (p ++ [false]) m) {x | ask q x}
  · exact .inr (.inl other)
  obtain ⟨x, hx, hit⟩ := Set.not_disjoint_iff.mp other
  obtain ⟨y, hy, yes⟩ := Set.not_disjoint_iff.mp miss
  have lx := size h0 hx
  have ly := size h1 hy
  right; right
  intro z hz
  have allChild (z : Word) (hz : z ∈ extensions (p ++ [false]) m) : ask q z :=
    HarmonicLiftParity.laminar model a q x (mem_words.mpr lx) z (mem_words.mpr (size h0 hz))
      y (mem_words.mpr ly) ((ta x lx).mpr hx) ((ta z (size h0 hz)).mpr hz) hit yes
      (fun h => Set.disjoint_left.mp dis ((ta y ly).mp h) hy)
  rcases hz with left | right
  · exact allChild z left
  have lz := size h1 right
  exact HarmonicLiftParity.laminar model b q y (mem_words.mpr ly) z (mem_words.mpr lz)
    x (mem_words.mpr lx) ((tb y ly).mpr hy) ((tb z lz).mpr right) yes hit
    (fun h => Set.disjoint_left.mp dis hx ((tb x lx).mp h))

/-- Induced truthful support. -/
def region (live : Word → Bool) (p : Word) (m : ℕ) : Set Word :=
  {w ∈ extensions p m | live w}

theorem region_succ (p : Word) (m : ℕ) (live : Word → Bool) :
    region live p (m+1) = region live (p ++ [false]) m ∪ region live (p ++ [true]) m := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨_ | ⟨a,u⟩, hu, rfl⟩, pos⟩
    · simp at hu
    have len : u.length = m := by simpa using hu
    cases a
    · exact .inl ⟨⟨u, len, by simp⟩, pos⟩
    exact .inr ⟨⟨u, len, by simp⟩, pos⟩
  exact Set.union_subset (fun _ h => ⟨child _ _ _ h.1,h.2⟩)
    (fun _ h => ⟨child _ _ _ h.1,h.2⟩)

/-- The scalar exported by any subtree of the terminal trie. -/
def demand (live : Word → Bool) (p : Word) : ℕ → ℕ
  | 0 => if live p then 1 else 0
  | m+1 => merge (m+1) (demand live (p ++ [false]) m) (demand live (p ++ [true]) m)

theorem demand_bound (live : Word → Bool) (p : Word) (m : ℕ) : demand live p m ≤ 2^m := by
  induction m generalizing p with
  | zero => simp [demand]; split <;> omega
  | succ m ih =>
    have left := ih (p ++ [false])
    have right := ih (p ++ [true])
    obtain ⟨_, _, pair, _, _, eq⟩ := merge_alloc (k := m+1)
      (Nat.add_le_add left right |>.trans (by rw [Nat.pow_succ]; omega))
    rw [demand, ← eq]
    exact pair.bound

theorem demand_spec (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (live : Word → Bool) :
    Profile ask (region live p m) (demand live p m) := by
  induction m generalizing p with
  | zero =>
    have eq : region live p 0 = if live p then {p} else ∅ := by
      ext x
      simp [region, extensions]
      grind
    have sub : (region live p 0).Subsingleton := by
      rw [eq]; split <;> simp
    have h := leaf (ask := ask) sub
    rwa [show demand live p 0 = (if region live p 0 = ∅ then 0 else 1) by
      rw [eq, demand]; split <;> simp]
  | succ m ih =>
    rw [region_succ, demand]
    apply Profile.join ((siblings model sel len).sub (fun _ h => h.1) (fun _ h => h.1))
      (ih (by simp; omega)) (ih (by simp; omega))
    rw [Nat.pow_succ]
    have l := demand_bound live (p ++ [false]) m
    have r := demand_bound live (p ++ [true]) m
    omega

theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    (len : p.length + m = n) (live : Word → Bool) :
    Solves ask k (region live p m) ↔ demand live p m ≤ 2^k :=
  (demand_spec model sel len live).solves

end Prefix

end Max.HarmonicLiftFrontier
