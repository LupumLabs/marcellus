import Max.Heat.BatchedProbes
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Error correction on a tree of yes/no probes

Faults attach to positions. Repeating a probe gives a fresh position.
At a split, two child witnesses each have many negative readings
on probes confined to that child. Their separating positions are fresh and
can all be charged to the split. One witness inherits at least half of them.
-/

namespace Max.RobustProbes

open BatchedProbes

set_option autoImplicit false

variable {A Q : Type*} (ask : Q → A → Prop) {k : ℕ} (q : Fin k → Q)

/-- A received bit string with a known erased set and up to t hidden errors. -/
def Fits (e : Finset (Fin k)) (t : ℕ) (y : Fin k → Prop) (x : A) : Prop :=
  ∃ b : Finset (Fin k), b.card ≤ t ∧ ∀ i ∉ e ∪ b, ask (q i) x = y i

/-- Every permitted received string has at most one explanation. -/
def Corrects (s : Set A) (u t : ℕ) : Prop :=
  ∀ e : Finset (Fin k), e.card ≤ u → ∀ y, {x ∈ s | Fits ask q e t y x}.Subsingleton

/-- A fixed batch, with u known erasures and t arbitrary errors. -/
def Batch (s : Set A) (k u t : ℕ) : Prop :=
  ∃ q : Fin k → Q, Corrects ask q s u t

/-- At least d positions distinguish every pair. -/
def Distance (s : Set A) (d : ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ f : Finset (Fin k), d ≤ f.card ∧
    ∀ i ∈ f, ask (q i) x ≠ ask (q i) y

variable {ask q} {s : Set A} {u t n : ℕ}

private theorem split {a b : ℕ} (f : Finset (Fin k)) (h : f.card ≤ a + b) :
    ∃ g l, g ∪ l = f ∧ g.card ≤ a ∧ l.card ≤ b := by
  obtain ⟨g, sub, eq⟩ := Finset.exists_subset_card_eq (min_le_right a f.card)
  refine ⟨g, f \ g, Finset.union_sdiff_of_subset sub, by omega, ?_⟩
  rw [Finset.card_sdiff_of_subset sub]
  omega

theorem corrects_iff : Corrects ask q s u t ↔ Distance ask q s (u + 2*t + 1) := by
  classical
  constructor
  · intro h x hx z hz ne
    let f := Finset.univ.filter fun i => ask (q i) x ≠ ask (q i) z
    refine ⟨f, ?_, fun _ hi => (Finset.mem_filter.mp hi).2⟩
    by_contra! small
    obtain ⟨e, b, eq, eu, bt⟩ := split (a := u) (b := t+t) f (by omega)
    obtain ⟨l, r, rfl, lt, rt⟩ := split b bt
    let y := fun i => if i ∈ e ∪ l then ask (q i) z else ask (q i) x
    apply ne (h e eu y ⟨hx, l, lt, fun i hi => (if_neg hi).symm⟩ ⟨hz, r, rt, ?_⟩)
    intro i hi
    unfold y
    split
    · rfl
    rename_i hn
    by_contra diff
    have mem : i ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm diff⟩
    rw [← eq] at mem
    simp only [Finset.mem_union] at mem hi hn
    tauto
  · intro h e eu y x hx z hz
    obtain ⟨hx, l, lt, hl⟩ := hx
    obtain ⟨hz, r, rt, hr⟩ := hz
    by_contra ne
    obtain ⟨f, size, test⟩ := h x hx z hz ne
    have sub : f ⊆ e ∪ l ∪ r := by
      intro i hi
      by_contra hn
      apply test i hi
      exact (hl i fun h => hn (Finset.mem_union_left _ h)).trans (hr i (by
        simp only [Finset.mem_union] at hn ⊢
        tauto)).symm
    have le := Finset.card_le_card sub
    have := Finset.card_union_le e l
    have := Finset.card_union_le (e ∪ l) r
    omega

/-- The larger and smaller halves of the required distance. -/
def high (u t : ℕ) : ℕ := t + u / 2 + 1

def low (u t : ℕ) : ℕ := t + (u + 1) / 2

private theorem halves (u t : ℕ) :
    high u t + low u t = u + 2*t + 1 ∧ low u t ≤ high u t ∧ high u t ≤ low u t + 1 := by
  unfold high low
  omega

private def Miss (ask : Q → A → Prop) (q : Fin k → Q) (s : Set A) (x : A)
    (f : Finset (Fin k)) : Prop :=
  ∀ i ∈ f, ¬ask (q i) x ∧ ∃ z ∈ s, ask (q i) z

/-- A witness leaf misses many probes that hit its subtree. Ancestors
can reuse these positions without ever counting them twice. -/
private theorem packing (tree : Tree ask n s) (hd : Distance ask q s (u + 2*t + 1)) :
    (∃ x ∈ s, ∃ f, Miss ask q s x f ∧ (2^n - 1) * high u t ≤ f.card) ∧
    (0 < n → (2^n - 1) * high u t + low u t ≤ k) := by
  classical
  induction n generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := tree
    exact ⟨⟨x, hx, ∅, by simp [Miss], by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨l, r, ls, rs, dis, tl, tr, cross⟩ := tree
    obtain ⟨x, hx, a, ha, ca⟩ := (ih tl fun x hx y hy => hd x (ls hx) y (ls hy)).1
    obtain ⟨y, hy, b, hb, cb⟩ := (ih tr fun x hx y hy => hd x (rs hx) y (rs hy)).1
    have ne : x ≠ y := fun eq => Set.disjoint_left.mp dis (eq ▸ hx) hy
    obtain ⟨f, cf, sep⟩ := hd x (ls hx) y (rs hy) ne
    have noR {i} (hi : i ∈ a) : ¬∃ z ∈ r, ask (q i) z :=
      fun hit => (ha i hi).1 (cross _ (ha i hi).2 hit x (.inl hx))
    have noL {i} (hi : i ∈ b) : ¬∃ z ∈ l, ask (q i) z :=
      fun hit => (hb i hi).1 (cross _ hit (hb i hi).2 y (.inr hy))
    have ab : Disjoint a b := Finset.disjoint_left.mpr fun i hi hj => noR hi (hb i hj).2
    have both (i) (hi : i ∈ a ∪ b) :
        (¬ask (q i) x ∧ ¬ask (q i) y) ∧ ∃ z ∈ s, ask (q i) z := by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact ⟨⟨(ha i hi).1, fun h => noR hi ⟨y, hy, h⟩⟩,
          (ha i hi).2.imp fun _ h => ⟨ls h.1, h.2⟩⟩
      exact ⟨⟨fun h => noL hi ⟨x, hx, h⟩, (hb i hi).1⟩,
        (hb i hi).2.imp fun _ h => ⟨rs h.1, h.2⟩⟩
    have fresh : Disjoint (a ∪ b) f := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨nx, ny⟩ := (both i hi).1
      exact sep i hj (propext ⟨fun h => (nx h).elim, fun h => (ny h).elim⟩)
    have pow : (2^(n+1) - 1) * high u t =
        (2^n - 1) * high u t + (2^n - 1) * high u t + high u t := by
      have pos : 0 < 2^n := Nat.pow_pos (by decide)
      rw [show 2^(n+1) - 1 = (2^n - 1) + (2^n - 1) + 1 by rw [Nat.pow_succ]; omega,
        Nat.add_mul, Nat.add_mul, Nat.one_mul]
    obtain ⟨sum, _, tight⟩ := halves u t
    rw [pow]
    refine ⟨?_, fun _ => ?_⟩
    · let p := fun i => ask (q i) x
      have count := Finset.card_filter_add_card_filter_not (s := f) p
      by_cases enough : high u t ≤ (f.filter p).card
      · refine ⟨y, rs hy, a ∪ b ∪ f.filter p, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_union.mp hi with hi | hi
          · exact ⟨(both i hi).1.2, (both i hi).2⟩
          obtain ⟨fi, xi⟩ := Finset.mem_filter.mp hi
          exact ⟨fun yi => sep i fi (propext ⟨fun _ => yi, fun _ => xi⟩), x, ls hx, xi⟩
        rw [Finset.card_union_of_disjoint (fresh.mono_right (Finset.filter_subset ..)),
          Finset.card_union_of_disjoint ab]
        omega
      refine ⟨x, ls hx, a ∪ b ∪ f.filter (fun i => ¬ p i), ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact ⟨(both i hi).1.1, (both i hi).2⟩
        obtain ⟨fi, xi⟩ := Finset.mem_filter.mp hi
        refine ⟨xi, y, rs hy, ?_⟩
        by_contra yi
        exact sep i fi (propext ⟨fun h => (xi h).elim, fun h => (yi h).elim⟩)
      rw [Finset.card_union_of_disjoint (fresh.mono_right (Finset.filter_subset ..)),
        Finset.card_union_of_disjoint ab]
      omega
    have bound := (a ∪ b ∪ f).card_le_univ
    rw [Finset.card_union_of_disjoint fresh, Finset.card_union_of_disjoint ab,
      Fintype.card_fin] at bound
    omega

theorem necessary (tree : Tree ask n s) (pos : 0 < n) (batch : Batch ask s k u t) :
    (2^n - 1) * high u t + low u t ≤ k := by
  obtain ⟨_, corr⟩ := batch
  exact (packing tree (corrects_iff.mp corr)).2 pos

/-- A singleton selector for each candidate suffices. Give one candidate
the smaller half of the distance and every other candidate the larger half. -/
theorem sufficient {a : Finset A} (nonempty : a.Nonempty)
    (selects : ∀ x ∈ a, ∃ q, ∀ y ∈ a, ask q y ↔ y = x)
    (budget : (a.card - 1) * high u t + low u t ≤ k) :
    Batch ask ↑a k u t := by
  classical
  obtain ⟨o, ho⟩ := nonempty
  obtain ⟨defaultQ, _⟩ := selects o ho
  haveI : Nonempty Q := ⟨defaultQ⟩
  choose! probe ok using selects
  let I := (↥(a.erase o) × Fin (high u t)) ⊕ Fin (low u t)
  have size : Fintype.card I ≤ Fintype.card (Fin k) := by
    simpa only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem ho] using budget
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let target : I → A := Sum.elim (fun p => p.1.val) (fun _ => o)
  let w := Function.extend e target (fun _ => o)
  have we (i : I) : w (e i) = target i := e.injective.extend_apply _ _ _
  let group := fun x => Finset.univ.filter fun i => w i = x
  have large (x : A) (hx : x ∈ a) (ne : x ≠ o) : high u t ≤ (group x).card := by
    let f := fun i : Fin (high u t) => e (.inl (⟨x, Finset.mem_erase.mpr ⟨ne, hx⟩⟩, i))
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sum.inl.inj (e.injective h))
    have sub : Finset.univ.image f ⊆ group x := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, we _⟩
    simpa only [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
      using Finset.card_le_card sub
  obtain ⟨sum, le, _⟩ := halves u t
  have small (x : A) (hx : x ∈ a) : low u t ≤ (group x).card := by
    by_cases ne : x ≠ o
    · exact le.trans (large x hx ne)
    rw [not_ne_iff.mp ne]
    let f := fun i : Fin (low u t) => e (.inr i)
    have inj : Function.Injective f := fun _ _ h => Sum.inr.inj (e.injective h)
    have sub : Finset.univ.image f ⊆ group o := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, we _⟩
    simpa only [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
      using Finset.card_le_card sub
  refine ⟨fun i => probe (w i), corrects_iff.mpr ?_⟩
  intro x hx y hy ne
  refine ⟨group x ∪ group y, ?_, ?_⟩
  · have dis : Disjoint (group x) (group y) := Finset.disjoint_left.mpr fun i hi hj =>
      ne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [Finset.card_union_of_disjoint dis, ← sum]
    by_cases h : x = o
    · rw [Nat.add_comm]
      exact Nat.add_le_add (small x hx) (large y hy (h ▸ ne.symm))
    exact Nat.add_le_add (large x hx h) (small y hy)
  intro i hi
  dsimp only
  rcases Finset.mem_union.mp hi with hi | hi
  · rw [(Finset.mem_filter.mp hi).2, propext (ok x hx x hx), propext (ok x hx y hy)]
    exact fun eq => ne.symm (eq.mp rfl)
  rw [(Finset.mem_filter.mp hi).2, propext (ok y hy x hx), propext (ok y hy y hy)]
  exact fun eq => ne (eq.mpr rfl)

end Max.RobustProbes
