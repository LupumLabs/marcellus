import Max.Heat.HarmonicLiftMixed

/-!
# Consecutive heavy blocks

A truthful outsider raises the triangular requirement for a full mixed
tree by one. Orienting cuts away from that leaf lets two disjoint fresh
arms play the role of the two children of one fresh tree.
-/

namespace Max.HarmonicLiftConsecutive

open AdaptiveProbes BatchedProbes TreeLies HarmonicLiftBatches HarmonicLiftAdaptive
open HarmonicLiftRobust
open scoped Classical

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {w : A → ℕ} {k m h : ℕ}
  {f s t : Set A} {z : A}

private theorem restrict_apart {u v : Set A} (sep : Apart ask s t)
    (us : u ⊆ s) (vt : v ⊆ t) : Apart ask u v :=
  ⟨sep.1.mono us vt, fun q a b x hx => sep.2 q (a.imp fun _ r => ⟨us r.1, r.2⟩)
    (b.imp fun _ r => ⟨vt r.1, r.2⟩) x (Set.union_subset_union us vt hx)⟩

/-- Siblings on the path from the fresh subtree to the full live tree. -/
private inductive Path (ask : Q → A → Prop) (h : ℕ) (f : Set A) : ℕ → Set A → Prop
  | root (tree : Tree ask h f) : Path ask h f h f
  | up {m : ℕ} {s t : Set A} (inner : Path ask h f m s)
      (other : Tree ask m t) (split : Apart ask s t) : Path ask h f (m+1) (s ∪ t)

private theorem Path.data (path : Path ask h f m s) :
    h ≤ m ∧ f ⊆ s ∧ Tree ask h f ∧ Tree ask m s := by
  induction path with
  | root tr => exact ⟨le_rfl, Set.Subset.rfl, tr, tr⟩
  | up _ tr split ih =>
    exact ⟨Nat.le_succ_of_le ih.1, ih.2.1.trans Set.subset_union_left, ih.2.2.1,
      _, _, Set.subset_union_left, Set.subset_union_right, split.1, ih.2.2.2, tr, split.2⟩

private theorem Path.replace {d : ℕ} {u v : Set A} (path : Path ask h f m s)
    (sub : v ⊆ f) (lower : Path ask d u h v) :
    ∃ a ⊆ s, Path ask d u m a := by
  induction path with
  | root => exact ⟨_, sub, lower⟩
  | up _ tr split ih =>
    obtain ⟨a, ha, pa⟩ := ih
    exact ⟨_, Set.union_subset_union ha Set.Subset.rfl,
      .up pa tr (restrict_apart split ha Set.Subset.rfl)⟩

/-- Meeting both the fresh part and its complement forces a probe to
accept the entire fresh part and at least one full sibling. -/
private theorem Path.cross {q : Q} (path : Path ask h f m s)
    (hit : ∃ x ∈ f, ask q x) (other : ∃ y ∈ s, y ∉ f ∧ ask q y) :
    (∀ x ∈ f, ask q x) ∧ ∃ b t, h ≤ b ∧ Tree ask b t ∧ Apart ask f t ∧
      t ⊆ s ∧ ∀ x ∈ t, ask q x := by
  induction path with
  | root =>
    obtain ⟨_, hy, out, _⟩ := other
    exact (out hy).elim
  | @up m s t path tr sep ih =>
    obtain ⟨y, hy, out, yes⟩ := other
    rcases hy with hy | hy
    · obtain ⟨all, b, v, le, tv, split, sub, full⟩ := ih ⟨y, hy, out, yes⟩
      exact ⟨all, b, v, le, tv, split, sub.trans Set.subset_union_left, full⟩
    have sub := path.data.2.1
    have both := sep.2 q (hit.imp fun _ hx => ⟨sub hx.1, hx.2⟩) ⟨y, hy, yes⟩
    exact ⟨fun x hx => both x (.inl (sub hx)), m, t, path.data.1, tr,
      restrict_apart sep sub Set.Subset.rfl, Set.subset_union_right, fun x hx => both x (.inr hx)⟩

private theorem extra (tr : Tree ask m s) (live : ∀ x ∈ s, 0 < w x)
    (out : z ∉ s) (pos : 0 < w z) (win : Wins ask k 0 w) : m < k := by
  obtain ⟨a, sub, size⟩ := leaves tr
  have bound := TreeLies.count win (insert z a) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact pos
    exact live x (sub hx))
  rw [Finset.card_insert_of_notMem (fun hx => out (sub hx)), size] at bound
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound

/-- The exterior leaf is never accepted. This orientation preserves it
through every proper cut of the fresh tree. -/
private theorem Path.bound (path : Path ask h f m s)
    (live : ∀ x ∈ s, 0 < w x) (fresh : ∀ x ∈ f, 1 < w x)
    (out : z ∉ s) (pos : 0 < w z) (away : ∀ q, ¬ask q z)
    (win : Wins ask k 0 w) : m+1 ≤ capacity (k-h) := by
  induction k generalizing m h f s w with
  | zero => exact (Nat.not_lt_zero _ (extra path.data.2.2.2 live out pos win)).elim
  | succ k ih =>
    obtain ⟨le, sub, heavy, tr⟩ := path.data
    have size : m < k+1 := extra tr live out pos win
    rw [show k+1-h = (k-h)+1 by omega, capacity]
    rcases win with stop | ⟨q, _, next⟩
    · exact (Nat.not_lt_zero _ (extra tr live out pos (k := 0) stop)).elim
    have keep : 0 < update ask w q False z := by simpa [update, away q]
    by_cases other : ∃ y ∈ s, y ∉ f ∧ ask q y
    · by_cases hit : ∃ x ∈ f, ask q x
      · obtain ⟨full, b, t, large, tv, sep, ts, yes⟩ := path.cross hit other
        have bound := weighted_apart heavy (w := update ask w q True)
          (fun x hx => by simpa [update, full x hx] using fresh x hx) sep tv
          (fun x hx => by simpa [update, yes x hx] using live x (ts hx)) (by omega) (next True)
        omega
      have retain (x) (hx : x ∈ f) : 1 < update ask w q False x := by
        have no : ¬ask q x := fun h => hit ⟨x, hx, h⟩
        simpa [update, no] using fresh x hx
      suffices m ≤ capacity (k-h) by
        by_cases eq : k-h = 0
        · rw [eq, capacity] at this
          cases path with
          | root =>
            obtain ⟨_, hy, bad, _⟩ := other
            exact (bad hy).elim
          | up => omega
        omega
      cases path with
      | root =>
        obtain ⟨_, hy, bad, _⟩ := other
        exact (bad hy).elim
      | @up d a b lower tv sep =>
        have fa := lower.data.2.1
        by_cases side : ∃ x ∈ b, ask q x
        · have no (x) (hx : x ∈ a) : ¬ask q x := by
            intro hq
            obtain ⟨y, hy⟩ := TreeLies.nonempty heavy
            exact hit ⟨y, hy, sep.2 q ⟨x, hx, hq⟩ side y (.inl (fa hy))⟩
          exact ih lower (w := update ask w q False)
            (fun x hx => by simpa [update, no x hx] using live x (.inl hx))
            retain (fun hz => out (.inl hz)) keep (next False)
        have valid (x) (hx : x ∈ b) : 0 < update ask w q False x := by
          have no : ¬ask q x := fun h => side ⟨x, hx, h⟩
          simpa [update, no] using live x (.inr hx)
        exact (weighted_apart heavy retain (restrict_apart sep fa Set.Subset.rfl) tv
          valid le (next False)).2
    have all (x) (hx : x ∈ s) : 0 < update ask w q False x := by
      by_cases hf : x ∈ f
      · have := fresh x hf
        unfold update
        split <;> omega
      have no : ¬ask q x := fun h => other ⟨x, hx, hf, h⟩
      simpa [update, no] using live x hx
    rcases query heavy q with ⟨u, uf, tu, b, same⟩ |
      ⟨d, rfl, u, v, uf, vf, sep, tu, tv, no, _⟩
    · have bound := weighted tu (w := update ask w q b) (fun x hx => by
        rw [update, if_pos (same x hx)]
        exact fresh x (uf hx)) (next b)
      have more := extra tr all out keep (next False)
      omega
    obtain ⟨a, ha, pa⟩ := path.replace (Set.union_subset uf vf) (.up (.root tu) tv sep)
    have bound := ih pa (w := update ask w q False) (fun x hx => all x (ha hx))
      (fun x hx => by simpa [update, no x hx] using fresh x (uf hx))
      (fun hz => out (ha hz)) keep (next False)
    rw [show k-d = (k-(d+1))+1 by omega, capacity] at bound
    exact bound

/-- Orient each probe so that the exterior leaf receives a negative bit. -/
private def orient (ask : Q → A → Prop) (z : A) (q : Q) (x : A) : Prop :=
  if ask q z then ¬ask q x else ask q x

private theorem oriented_win (z : A) (win : Wins ask k 0 w) :
    Wins (orient ask z) k 0 w := by
  induction k generalizing w with
  | zero => exact win
  | succ k ih =>
    rcases win with stop | ⟨q, _, next⟩
    · exact done stop
    apply step q
    intro b
    by_cases hz : ask q z
    · have eq : update (orient ask z) w q b = update ask w q (¬b) := by
        funext x
        by_cases a : ask q x <;> simp [update, orient, hz, a]
      rw [eq]
      exact ih (next _)
    have eq : update (orient ask z) w q b = update ask w q b := by
      funext x
      simp [update, orient, hz]
    rw [eq]
    exact ih (next _)

/-- On an arm disjoint from the exterior, a flipped probe is constant. -/
private theorem oriented_apart (sep : Apart ask s t)
    (left : Apart ask s {z}) (right : Apart ask t {z}) :
    Apart (orient ask z) s t := by
  refine ⟨sep.1, ?_⟩
  intro q a b
  by_cases hz : ask q z
  · simp only [orient, if_pos hz] at a b ⊢
    obtain ⟨x, hx, no⟩ := a
    obtain ⟨y, hy, miss⟩ := b
    rintro u (hu | hu) yes
    · exact no (left.2 q ⟨u, hu, yes⟩ ⟨z, rfl, hz⟩ x (.inl hx))
    exact miss (right.2 q ⟨u, hu, yes⟩ ⟨z, rfl, hz⟩ y (.inl hy))
  simp only [orient, if_neg hz] at a b ⊢
  exact sep.2 q a b

private theorem oriented_tree (tr : Tree ask h s) (sep : Apart ask s {z}) :
    Tree (orient ask z) h s := by
  induction h generalizing s with
  | zero => exact tr
  | succ h ih =>
    obtain ⟨u, v, us, vs, dis, tu, tv, cross⟩ := tr
    have a := restrict_apart sep us Set.Subset.rfl
    have b := restrict_apart sep vs Set.Subset.rfl
    exact ⟨u, v, us, vs, dis, ih tu a, ih tv b, (oriented_apart ⟨dis, cross⟩ a b).2⟩

private theorem oriented_bound (tr : Tree (orient ask z) h s)
    (fresh : ∀ x ∈ s, 1 < w x) (out : z ∉ s) (pos : 0 < w z)
    (win : Wins ask k 0 w) : h < k ∧ h+1 ≤ capacity (k-h) := by
  have live (x) (hx : x ∈ s) := Nat.zero_lt_one.trans (fresh x hx)
  have play := oriented_win z win
  exact ⟨extra tr live out pos play,
    (Path.root tr).bound live fresh out pos (by simp [orient]) play⟩

/-- Any live leaf outside a fresh block increases its required triangular
capacity by one. -/
theorem outsider (tr : Tree ask h s) (sep : Apart ask s {z})
    (fresh : ∀ x ∈ s, 1 < w x) (pos : 0 < w z)
    (win : Wins ask k 0 w) : h < k ∧ h+1 ≤ capacity (k-h) :=
  oriented_bound (oriented_tree tr sep) fresh (Set.disjoint_singleton_right.mp sep.1) pos win

/-- A full mixed tree with one fresh child and a live outsider.
The three sets need only be pairwise apart. -/
theorem mixed_outsider (a : Tree ask h s) (b : Tree ask h t) (sep : Apart ask s t)
    (left : Apart ask s {z}) (right : Apart ask t {z})
    (fresh : ∀ x ∈ s, 1 < w x) (live : ∀ x ∈ t, 0 < w x) (pos : 0 < w z)
    (win : Wins ask k 0 w) : h+2 ≤ capacity (k-h) := by
  have path : Path (orient ask z) h s (h+1) (s ∪ t) :=
    .up (.root (oriented_tree a left)) (oriented_tree b right) (oriented_apart sep left right)
  exact path.bound (fun x hx => hx.elim (fun h => Nat.zero_lt_one.trans (fresh x h)) (live x))
    fresh (fun hz => hz.elim (Set.disjoint_singleton_right.mp left.1)
      (Set.disjoint_singleton_right.mp right.1)) pos (by simp [orient]) (oriented_win z win)

/-- Reroot at the live leaf. The two fresh arms now form one taller tree. -/
theorem tripod (a : Tree ask h s) (b : Tree ask h t) (sep : Apart ask s t)
    (left : Apart ask s {z}) (right : Apart ask t {z})
    (fresh : ∀ x ∈ s, 1 < w x) (other : ∀ x ∈ t, 1 < w x) (pos : 0 < w z)
    (win : Wins ask k 0 w) : h+1 < k ∧ h+2 ≤ capacity (k-(h+1)) := by
  have tr : Tree (orient ask z) (h+1) (s ∪ t) :=
    ⟨s, t, Set.subset_union_left, Set.subset_union_right, sep.1,
      oriented_tree a left, oriented_tree b right, (oriented_apart sep left right).2⟩
  exact oriented_bound tr (fun x hx => hx.elim (fresh x) (other x))
    (fun hz => hz.elim (Set.disjoint_singleton_right.mp left.1)
      (Set.disjoint_singleton_right.mp right.1)) pos win

/-- Every first probe leaves either a full fresh block and a live
outsider, or two equal fresh arms and a live leaf on the third arm. -/
theorem consecutive (a : Tree ask (h+1) s) (b : Tree ask h t) (sep : Apart ask s t)
    (fresh : ∀ x ∈ s, 1 < w x) (other : ∀ x ∈ t, 1 < w x)
    (win : Wins ask k 0 w) : h+2 ≤ k ∧ h+2 ≤ capacity (k-(h+2)) := by
  obtain ⟨z, hz⟩ := TreeLies.nonempty b
  have pos := other z hz
  have hard : ¬ Done w := by
    obtain ⟨x, hx⟩ := TreeLies.nonempty a
    intro stop
    have eq : x = z := stop (Nat.zero_lt_one.trans (fresh x hx)) (Nat.zero_lt_one.trans pos)
    exact Set.disjoint_left.mp sep.1 hx (eq.symm ▸ hz)
  cases k with
  | zero => exact (hard win).elim
  | succ k =>
    obtain ⟨q, _, next⟩ := Or.resolve_left win hard
    rw [Nat.succ_sub_succ_eq_sub]
    rcases query a q with ⟨u, us, tu, c, same⟩ |
      ⟨d, eq, u, v, us, vs, split, tu, _, miss, y, hy, yes⟩
    · have keep (x) (hx : x ∈ u) : 1 < update ask w q c x := by
        rw [update, if_pos (same x hx)]
        exact fresh x (us hx)
      have bound := outsider tu (restrict_apart sep us (Set.singleton_subset_iff.mpr hz))
        keep (by unfold update; split <;> omega) (next c)
      exact ⟨by omega, bound.2⟩
    have dh : d = h := by omega
    subst d
    have keep (x) (hx : x ∈ u) : 1 < update ask w q False x := by
      simpa [update, miss x hx] using fresh x (us hx)
    have second (x) (hx : x ∈ t) : 1 < update ask w q False x := by
      obtain ⟨l, hl⟩ := TreeLies.nonempty tu
      have no : ¬ask q x := fun hit =>
        miss l hl (sep.2 q ⟨y, vs hy, yes⟩ ⟨x, hx, hit⟩ l (.inl (us hl)))
      simpa [update, no] using other x hx
    have rev : Apart ask t s :=
      ⟨sep.1.symm, fun p l r x hx => sep.2 p r l x (by rwa [Set.union_comm])⟩
    have live : 0 < update ask w q False y := by
      have := fresh y (vs hy)
      unfold update
      split <;> omega
    have bound := tripod tu b (restrict_apart sep us Set.Subset.rfl)
      (restrict_apart split Set.Subset.rfl (Set.singleton_subset_iff.mpr hy))
      (restrict_apart rev Set.Subset.rfl (Set.singleton_subset_iff.mpr (vs hy)))
      keep second live (next False)
    exact ⟨by omega, bound.2⟩

/-- Two disjoint full heavy prefixes of consecutive heights force the
full heavy budget one level above the taller prefix. No condition is
needed on any other weight. -/
theorem necessary {ask : Q → Word → Prop} {n : ℕ} {p r : Word} {w : Word → ℕ}
    (model : Represented ask n) (large : p.length + (h+1) = n) (small : r.length + h = n)
    (dis : Disjoint (extensions p (h+1)) (extensions r h))
    (left : ∀ x ∈ extensions p (h+1), 1 < w x) (right : ∀ x ∈ extensions r h, 1 < w x)
    (win : Wins ask k 0 w) : h+2 ≤ k ∧ h+2 ≤ capacity (k-(h+2)) :=
  consecutive (tree p (h+1) (by rwa [large])) (tree r h (by rwa [small]))
    (HarmonicLiftMixed.apart model large small dis) left right win

end Max.HarmonicLiftConsecutive
