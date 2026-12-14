import Max.Heat.ParityProbes

/-!
# Parity readings without a promise on pool size

At each deletion charge a leaf's private positive readings. The last
leaf must still be distinguishable from the empty pool. Universal probes
let the leaves share part of this cost.
-/

namespace Max.ParityProbes

open RobustProbes
open scoped Classical symmDiff

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {a : Finset A} {k h l u t d : ℕ}
  {q : Fin k → Q}

def unrestricted (a : Finset A) : Set (Finset A) := {b | b ⊆ a}

private def PrivateHits (ask : Q → A → Prop) (q : Fin k → Q) (b : Finset A)
    (x : A) (f : Finset (Fin k)) : Prop :=
  ∀ i ∈ f, ask (q i) x ∧ ∀ y ∈ b, ask (q i) y → y = x

private theorem positive (hd : Distance (parity ask) q (unrestricted a) d) (x : A) (hx : x ∈ a) :
    ∃ f : Finset (Fin k), d ≤ f.card ∧ ∀ i ∈ f, ask (q i) x := by
  obtain ⟨f, size, sep⟩ := hd {x} (Finset.singleton_subset_iff.mpr hx) ∅
    (Finset.empty_subset _) (by simp)
  refine ⟨f, size, fun i hi => ?_⟩
  by_contra no
  exact sep i hi (by simp [parity, Finset.filter_singleton, no])

/-- For a laminar family it suffices to separate the empty pool and
singletons. In a larger difference, some pair has no interference at
any position separating its members. -/
theorem unrestricted_iff (lam : Laminar ask ↑a) :
    Distance (parity ask) q (unrestricted a) d ↔
      Distance ask q ↑a d ∧ ∀ x ∈ a, ∃ f : Finset (Fin k), d ≤ f.card ∧ ∀ i ∈ f, ask (q i) x := by
  constructor
  · intro hd
    refine ⟨?_, positive hd⟩
    intro x hx y hy ne
    obtain ⟨f, size, sep⟩ := hd {x} (Finset.singleton_subset_iff.mpr hx) {y}
      (Finset.singleton_subset_iff.mpr hy) (by simpa)
    refine ⟨f, size, fun i hi same => sep i hi ?_⟩
    by_cases yes : ask (q i) y <;> simp [parity, Finset.filter_singleton, same, yes]
  rintro ⟨single, pos⟩ b hb c hc ne
  let r := b ∆ c
  have sub : r ⊆ a := Finset.coe_subset.mp (diff_subset (Finset.coe_subset.mpr hb)
    (Finset.coe_subset.mpr hc))
  have nonempty : r.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt Finset.symmDiff_eq_empty.mp ne)
  by_cases big : 1 < r.card
  · obtain ⟨x, hx, y, hy, diff, iso⟩ := isolated (lam.mono (Finset.coe_subset.mpr sub)) big
    obtain ⟨f, size, sep⟩ := single x (sub hx) y (sub hy) diff
    refine ⟨f, size, fun i hi => (changed _ _ _ _).mpr ?_⟩
    have hits : r.filter (ask (q i)) = ({x,y} : Finset A).filter (ask (q i)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, yes⟩
        exact ⟨or_iff_not_imp_left.mpr fun zx => by
          by_contra zy
          exact iso _ (sep i hi) z hz zx zy yes, yes⟩
      rintro ⟨rfl | rfl, yes⟩
      · exact ⟨hx, yes⟩
      exact ⟨hy, yes⟩
    change (r.filter (ask (q i))).card % 2 = 1
    rw [hits]
    exact (parity_pair diff (q i)).mpr (sep i hi)
  obtain ⟨x, eq⟩ := Finset.card_eq_one.mp
    (show r.card = 1 by have := Finset.card_pos.mpr nonempty; omega)
  obtain ⟨f, size, yes⟩ := pos x (sub (by simp [eq]))
  refine ⟨f, size, fun i hi => (changed _ _ _ _).mpr ?_⟩
  change parity ask (q i) r
  simp [parity, eq, Finset.filter_singleton, yes i hi]

/-- The three outcomes 11, 10 and 01 distinguish all singletons from
one another and the empty pool, but their XOR vanishes. -/
theorem unrestricted_transfer_iff {s : Set A} :
    (∀ a : Finset A, (a : Set A) ⊆ s → ∀ (k d : ℕ) (q : Fin k → Q),
      Distance ask q ↑a d →
      (∀ x ∈ a, ∃ f : Finset (Fin k), d ≤ f.card ∧ ∀ i ∈ f, ask (q i) x) →
      Distance (parity ask) q (unrestricted a) d) ↔ Laminar ask s := by
  constructor
  · intro transfer p q x hx y hy z hz px py qx qz pz
    by_contra qy
    let a : Finset A := {x,y,z}
    have sub : (a : Set A) ⊆ s := by
      intro i hi
      simp [a] at hi
      grind
    let batch : Fin 2 → Q := fun i => if i = 0 then p else q
    have sep : Distance ask batch ↑a 1 := by
      intro i hi j hj ne
      by_cases h : ask p i = ask p j
      · refine ⟨{1}, by simp, ?_⟩
        simp [a] at hi hj
        simp [batch]
        grind
      exact ⟨{0}, by simp, by simpa [batch] using h⟩
    have hd := transfer a sub 2 1 batch sep (by
      intro i hi
      by_cases h : ask p i
      · exact ⟨{0}, by simp, by simp [batch, h]⟩
      refine ⟨{1}, by simp, ?_⟩
      simp [a] at hi
      simp [batch]
      grind)
    have xy : x ≠ y := by grind
    have xz : x ≠ z := by grind
    obtain ⟨f, size, hit⟩ := hd a Finset.Subset.rfl ∅ (Finset.empty_subset _) (by simp [a])
    obtain ⟨i, hi⟩ := Finset.card_pos.mp size
    apply hit i hi
    by_cases h : i = 0 <;> simp [a, batch, h, parity, Finset.filter_insert,
      Finset.filter_singleton, px, py, pz, qx, qy, qz, xy, xz]
  exact fun lam _ sub _ _ _ single pos => (unrestricted_iff (lam.mono sub)).mpr ⟨single, pos⟩

private theorem charge (ne : a.Nonempty) (hd : Distance (parity ask) q (unrestricted a) (h+l))
    (peel : ∀ b ⊆ a, 1 < b.card → ∃ x ∈ b, ∃ f, h ≤ f.card ∧ PrivateHits ask q b x f) :
    a.card * h + l ≤ k := by
  have count (b : Finset A) (sub : b ⊆ a) (some : b.Nonempty) :
      ∃ f : Finset (Fin k), b.card * h + l ≤ f.card ∧ ∀ i ∈ f, ∃ x ∈ b, ask (q i) x := by
    induction b using Finset.strongInductionOn with
    | _ b ih =>
      by_cases big : 1 < b.card
      · obtain ⟨x, hx, f, size, solo⟩ := peel b sub big
        have pos : (b.erase x).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hx]
          omega)
        obtain ⟨g, lower, hit⟩ := ih _ (Finset.erase_ssubset hx)
          ((Finset.erase_subset ..).trans sub) pos
        have dis : Disjoint f g := by
          apply Finset.disjoint_left.mpr
          intro i hi hj
          obtain ⟨y, hy, yes⟩ := hit i hj
          obtain ⟨diff, mem⟩ := Finset.mem_erase.mp hy
          exact diff ((solo i hi).2 y mem yes)
        refine ⟨f ∪ g, ?_, fun i hi => ?_⟩
        · rw [Finset.card_union_of_disjoint dis, ← Finset.card_erase_add_one hx, Nat.succ_mul]
          omega
        rcases Finset.mem_union.mp hi with hi | hi
        · exact ⟨x, hx, (solo i hi).1⟩
        obtain ⟨y, hy, yes⟩ := hit i hi
        exact ⟨y, (Finset.mem_erase.mp hy).2, yes⟩
      obtain ⟨x, hx⟩ := some
      obtain ⟨f, size, yes⟩ := positive hd x (sub hx)
      have one : b.card = 1 := by have := Finset.card_pos.mpr (show b.Nonempty from ⟨x, hx⟩); omega
      exact ⟨f, by rwa [one, Nat.one_mul], fun i hi => ⟨x, hx, yes i hi⟩⟩
  obtain ⟨f, size, _⟩ := count a Finset.Subset.rfl ne
  exact size.trans (by simpa using f.card_le_univ)

theorem laminar_lower (lam : Laminar ask ↑a) (ne : a.Nonempty)
    (batch : Batch (parity ask) (unrestricted a) k u t) :
    a.card * high u t + low u t ≤ k := by
  obtain ⟨q, corr⟩ := batch
  have hd := corrects_iff.mp corr
  have eq : high u t + low u t = u + 2*t + 1 := by unfold high low; omega
  apply charge ne (q := q) (ask := ask) (by rwa [eq])
  intro b sub big
  obtain ⟨x, hx, y, hy, diff, iso⟩ := isolated (lam.mono (Finset.coe_subset.mpr sub)) big
  obtain ⟨f, size, separated⟩ := ((unrestricted_iff lam).mp hd).1 x (sub hx) y (sub hy) diff
  let p := fun i => ask (q i) x
  have count := Finset.card_filter_add_card_filter_not (s := f) p
  by_cases many : high u t ≤ (f.filter p).card
  · refine ⟨x, hx, f.filter p, many, ?_⟩
    intro i hi
    obtain ⟨mem, yes⟩ := Finset.mem_filter.mp hi
    have no : ¬ask (q i) y := fun h => separated i mem (propext ⟨fun _ => h, fun _ => yes⟩)
    refine ⟨yes, fun z hz hit => ?_⟩
    by_contra zx
    exact iso _ (separated i mem) z hz zx (fun e => no (e ▸ hit)) hit
  refine ⟨y, hy, f.filter (fun i => ¬p i), by unfold high at *; omega, ?_⟩
  intro i hi
  obtain ⟨mem, no⟩ := Finset.mem_filter.mp hi
  change ¬ask (q i) x at no
  refine ⟨by simpa [no] using separated i mem, fun z hz hit => ?_⟩
  by_contra zy
  exact iso _ (separated i mem) z hz (fun e => no (e ▸ hit)) zy hit

theorem singleton_lower (unique : ∀ p, {x ∈ (a : Set A) | ask p x}.Subsingleton)
    (ne : a.Nonempty) (batch : Batch (parity ask) (unrestricted a) k u t) :
    a.card * (u + 2*t + 1) ≤ k := by
  obtain ⟨q, corr⟩ := batch
  have hd := corrects_iff.mp corr
  apply charge (l := 0) ne hd
  intro b sub big
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < b.card by omega)
  obtain ⟨f, size, yes⟩ := positive hd x (sub hx)
  exact ⟨x, hx, f, size, fun i hi => ⟨yes i hi, fun y hy hit =>
    unique _ ⟨sub hy, hit⟩ ⟨sub hx, yes i hi⟩⟩⟩

/-- Use h private readings per candidate and l universal readings.
If l vanishes, the spare probe can be arbitrary. -/
theorem unrestricted_upper (sel : ∀ x ∈ a, ∃ p, ∀ y ∈ a, ask p y ↔ y = x)
    (base : Q) (all : 0 < l → ∀ x ∈ a, ask base x)
    (le : l ≤ h) (eq : h + l = u + 2*t + 1) (budget : a.card * h + l ≤ k) :
    Batch (parity ask) (unrestricted a) k u t := by
  haveI : Nonempty Q := ⟨base⟩
  choose! probe ok using sel
  let I := (↥a × Fin h) ⊕ Fin l
  have size : Fintype.card I ≤ Fintype.card (Fin k) := by
    simpa only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      using budget
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let p : I → Q := Sum.elim (fun i => probe i.1.val) (fun _ => base)
  let q := Function.extend e p (fun _ => base)
  have test (i : I) : q (e i) = p i := e.injective.extend_apply _ _ _
  refine ⟨q, corrects_iff.mpr ?_⟩
  intro b hb c hc ne
  let r := b ∆ c
  have sub : r ⊆ a := Finset.coe_subset.mp (diff_subset (Finset.coe_subset.mpr hb)
    (Finset.coe_subset.mpr hc))
  have single (x : A) (hx : x ∈ r) : parity ask (probe x) r := by
    have hit : r.filter (ask (probe x)) = {x} := by
      ext y
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => (ok x (sub hx) y (sub h.1)).mp h.2, fun e =>
        e.symm ▸ ⟨hx, (ok x (sub hx) x (sub hx)).mpr rfl⟩⟩
    rw [parity, hit, Finset.card_singleton]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Finset.symmDiff_eq_empty.mp ne)
  let f : Fin h → I := fun i => .inl (⟨x, sub hx⟩, i)
  have fi : Function.Injective f := fun _ _ he => congrArg Prod.snd (Sum.inl.inj he)
  have more : ∃ g : Fin l → I, Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧ ∀ j, parity ask (p (g j)) r := by
    by_cases second : ∃ y ∈ r, y ≠ x
    · obtain ⟨y, hy, diff⟩ := second
      refine ⟨fun j => .inl (⟨y, sub hy⟩, j.castLE le), ?_, ?_, fun _ => single y hy⟩
      · intro i j he
        exact Fin.ext (congrArg (@Fin.val h) (congrArg Prod.snd (Sum.inl.inj he)))
      exact fun _ _ he => diff (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj he))).symm
    refine ⟨Sum.inr, fun _ _ he => Sum.inr.inj he, (fun _ _ he => by cases he), fun j => ?_⟩
    have only : r = {x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy => Classical.byContradiction fun h => second ⟨y, hy, h⟩⟩
    change parity ask base r
    rw [only]
    simp [parity, Finset.filter_singleton, all (Nat.zero_lt_of_lt j.isLt) x (sub hx)]
  obtain ⟨g, gi, dis, yes⟩ := more
  let both := Sum.elim f g
  have inj : Function.Injective both := by
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (fi he)
    · exact (dis i j he).elim
    · exact (dis j i he.symm).elim
    exact congrArg Sum.inr (gi he)
  refine ⟨Finset.univ.image (e ∘ both), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (e.injective.comp inj), Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, eq]
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  rw [Function.comp_apply, test, changed]
  cases j with
  | inl i => exact single x hx
  | inr i => exact yes i

end Max.ParityProbes
