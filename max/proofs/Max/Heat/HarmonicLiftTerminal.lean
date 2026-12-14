import Max.Heat.HarmonicLiftConsecutive

/-!
# Terminal obstructions after forced halving

At the last height, a large island supplies a second fresh arm. Even a
single heavy island leaf forces the remaining budget to exceed the
height of the original tree by at least two if the strategy wins.
-/

namespace Max.HarmonicLiftTerminal

open AdaptiveProbes BatchedProbes HarmonicLiftBatches HarmonicLiftConsecutive TreeLies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h s b e : ℕ}
  {r a p z : Word} {w : Word → ℕ}

private theorem size (len : a.length + h = n) {x : Word} (hx : x ∈ extensions a h) :
    x.length = n := by
  obtain ⟨v, hv, rfl⟩ := hx
  simp [hv, len]

private theorem sub (outer : r.length + m = n) (inner : a.length + h = n)
    (inside : r <+: a) : extensions a h ⊆ extensions r m := by
  obtain ⟨u, rfl⟩ := inside
  rw [List.length_append] at inner
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨u ++ v, by rw [List.length_append]; omega, List.append_assoc ..⟩

theorem point_apart (model : Represented ask n) (len : a.length + h = n)
    (lz : z.length = n) (out : z ∉ extensions a h) : Apart ask (extensions a h) {z} := by
  have eq : extensions z 0 = {z} := by ext; simp [extensions]
  rw [← eq]
  exact HarmonicLiftMixed.apart model len lz (by rw [eq]; exact Set.disjoint_singleton_right.mpr out)

theorem miss_outside {q : Q} (model : Represented ask n) (len : a.length + h = n)
    (hit : ∃ x ∈ extensions a h, ask q x) (miss : ∃ y ∈ extensions a h, ¬ask q y)
    (lz : z.length = n) (out : z ∉ extensions a h) : ¬ask q z := by
  obtain ⟨y, hy, no⟩ := miss
  exact fun hz => no ((point_apart model len lz out).2 q hit ⟨z, rfl, hz⟩ y (.inl hy))

private theorem sibling (len : a.length + h = n) (pos : 0 < a.length) :
    ∃ t : Word, t.length + h = n ∧
      extensions a.dropLast (h+1) = extensions a h ∪ extensions t h ∧
      Disjoint (extensions a h) (extensions t h) := by
  induction a using List.reverseRecOn with
  | nil => simp at pos
  | append_singleton a c =>
    refine ⟨a ++ [!c], by simpa using len, ?_, ?_⟩
    · simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]
      apply Set.Subset.antisymm
      · rintro _ ⟨_ | ⟨d, u⟩, hu, rfl⟩
        · simp at hu
        have size : u.length = h := by simpa using hu
        by_cases eq : d = c
        · exact .inl ⟨u, size, by simp [eq]⟩
        have other : d = !c := by cases c <;> cases d <;> simp_all
        exact .inr ⟨u, size, by simp [other]⟩
      have child (i : Bool) : extensions (a ++ [i]) h ⊆ extensions a (h+1) := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨i :: u, by simp [hu], by simp⟩
      exact Set.union_subset (child c) (child (!c))
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, eq⟩
    simp at eq

/-- A large island supplies a second arm. The other child of the parent
is a live witness outside both arms. -/
private theorem island (model : Represented ask n)
    (large : a.length + h = n) (small : p.length + s = n)
    (boundary : h+1 = capacity (e-1)) (sep : Disjoint (extensions a h) (extensions p s))
    (out : z ∉ extensions a h) (away : z ∉ extensions p s) (lz : z.length = n) (lz' : 0 < w z)
    (fresh : ∀ x ∈ extensions a h, 1 < w x) (other : ∀ x ∈ extensions p s, 1 < w x)
    (win : Wins ask (h+e) 0 w) : s < h := by
  by_contra! le
  let t := p ++ List.replicate (s-h) false
  have len : t.length + h = n := by simp [t]; omega
  have inc := sub small len (List.prefix_append ..)
  have pair := HarmonicLiftMixed.apart model large len (sep.mono_right inc)
  have bound := (tripod (tree a h (by rwa [large])) (tree t h (by rwa [len])) pair
    (point_apart model large lz out) (point_apart model len lz (fun hx => away (inc hx)))
    fresh (fun x hx => other x (inc hx)) lz' win).2
  rw [show h+e-(h+1) = e-1 by omega] at bound
  omega

/-- If the probe is constant on the parent, keep that whole mixed
parent and one live island candidate. -/
private theorem constant {q : Q} {ans : Prop} {t : Word}
    (model : Represented ask n) (large : a.length + h = n) (other : t.length + h = n)
    (split : Disjoint (extensions a h) (extensions t h))
    (out : z ∉ extensions a h) (away : z ∉ extensions t h) (lz : z.length = n)
    (island : 1 < w z) (fresh : ∀ x ∈ extensions a h, 1 < w x)
    (live : ∀ x ∈ extensions t h, 0 < w x)
    (same : ∀ x ∈ extensions a h ∪ extensions t h, ask q x = ans)
    (win : Wins ask (h+(e-1)) 0 (update ask w q ans)) : h+2 ≤ capacity (e-1) := by
  have bound := mixed_outsider (tree a h (by rwa [large])) (tree t h (by rwa [other]))
    (HarmonicLiftMixed.apart model large other split)
    (point_apart model large lz out) (point_apart model other lz away)
    (w := update ask w q ans)
    (fun x hx => by rw [update, if_pos (same x (.inl hx))]; exact fresh x hx)
    (fun x hx => by rw [update, if_pos (same x (.inr hx))]; exact live x hx)
    (by unfold update; split <;> omega) win
  simpa using bound

private theorem last (model : Represented ask n) (outer : r.length + m = n)
    (large : a.length + h = n) (small : p.length + s = n)
    (boundary : h+1 = capacity (e-1)) (tall : h+1 < m)
    (inside : r <+: a) (nested : r <+: p)
    (sep : Disjoint (extensions a.dropLast (h+1)) (extensions p s))
    (live : ∀ x ∈ extensions r m, 0 < w x)
    (fresh : ∀ x ∈ extensions a h, 1 < w x) (other : ∀ x ∈ extensions p s, 1 < w x)
    (win : Wins ask (h+e) 0 w) : s < h ∧ m+2 ≤ h+e := by
  have parent : a.dropLast.length + (h+1) = n := by rw [List.length_dropLast]; omega
  have cover := List.prefix_of_prefix_length_le inside (List.dropLast_prefix a) (by omega)
  have inParent := sub outer parent cover
  obtain ⟨t, len, children, split⟩ := sibling large (by omega)
  have left : extensions a h ⊆ extensions a.dropLast (h+1) := by
    rw [children]
    exact Set.subset_union_left
  have right : extensions t h ⊆ extensions a.dropLast (h+1) := by
    rw [children]
    exact Set.subset_union_right
  have valid (x) (hx : x ∈ extensions t h) := live x (inParent (right hx))
  constructor
  · obtain ⟨z, hz⟩ := TreeLies.nonempty (tree t h (ask := ask) (by rwa [len]))
    exact island model large small boundary (sep.mono_left left) (Set.disjoint_left.mp split.symm hz)
      (Set.disjoint_left.mp sep (right hz)) (size len hz) (valid z hz) fresh other win
  have ep : 0 < e := by
    by_contra! small
    rw [show e-1 = 0 by omega, capacity] at boundary
    omega
  rw [show h+e = h+(e-1)+1 by omega] at win
  rcases win with stop | ⟨q, _, next⟩
  · have := (HarmonicLiftMixed.necessary model outer small nested (by omega)
      live other (k := 0) stop).1
    omega
  obtain ⟨z, hz⟩ := TreeLies.nonempty (tree p s (ask := ask) (by rwa [small]))
  have close (ans : Prop) (same : ∀ x ∈ extensions a.dropLast (h+1), ask q x = ans) : False := by
    rw [children] at same
    have out := Set.disjoint_left.mp sep.symm hz
    have := constant model large len split (fun hx => out (left hx)) (fun hx => out (right hx))
      (size small hz) (other z hz) fresh valid same (next ans)
    omega
  by_cases hit : ∃ x ∈ extensions a.dropLast (h+1), ask q x
  case neg => exact (close False (fun x hx => eq_false fun yes => hit ⟨x, hx, yes⟩)).elim
  by_cases miss : ∃ y ∈ extensions a.dropLast (h+1), ¬ask q y
  case neg => exact (close True (fun x hx => eq_true (by_contra fun no => miss ⟨x, hx, no⟩))).elim
  have outside := fun {x : Word} => miss_outside (q := q) (z := x) model parent hit miss
  by_cases cut : ∃ x ∈ extensions a h, ask q x
  · have no (x) (hx : x ∈ extensions r m) (out : x ∉ extensions a h) : ¬ask q x := by
      by_cases here : x ∈ extensions a.dropLast (h+1)
      · rw [children] at here
        intro yes
        have all := (HarmonicLiftMixed.apart model large len split).2 q cut
          ⟨x, here.resolve_left out, yes⟩
        obtain ⟨y, hy, no⟩ := miss
        exact no (all y (by rwa [← children]))
      exact outside (size outer hx) here
    have full (x) (hx : x ∈ extensions r m) : 0 < update ask w q False x := by
      by_cases ha : x ∈ extensions a h
      · have := fresh x ha
        unfold update
        split <;> omega
      simpa [update, no x hx ha] using live x hx
    have keep (x) (hx : x ∈ extensions p s) : 1 < update ask w q False x := by
      have nq := outside (size small hx) (Set.disjoint_left.mp sep.symm hx)
      simpa [update, nq] using other x hx
    have := (HarmonicLiftMixed.necessary model outer small nested (by omega)
      full keep (next False)).1
    omega
  obtain ⟨d, ld, fork, apart⟩ := sibling parent (by omega)
  have top : a.dropLast.dropLast.length + (h+2) = n := by rw [List.length_dropLast]; omega
  have within := List.prefix_of_prefix_length_le cover (List.dropLast_prefix a.dropLast) (by omega)
  have inc := sub outer top within
  rw [fork] at inc
  have safe (x) (hx : x ∈ extensions d (h+1)) : 0 < update ask w q False x := by
    have nq := outside (size ld hx) (Set.disjoint_left.mp apart.symm hx)
    simpa [update, nq] using live x (inc (.inr hx))
  have keep (x) (hx : x ∈ extensions a h) : 1 < update ask w q False x := by
    have nq : ¬ask q x := fun yes => cut ⟨x, hx, yes⟩
    simpa [update, nq] using fresh x hx
  have bound := (weighted_apart (tree a h (by rwa [large])) keep
    (HarmonicLiftMixed.apart model large ld (apart.mono_left left))
    (tree d (h+1) (by rwa [ld])) safe (by omega) (next False)).2
  rw [Nat.add_sub_cancel_left] at bound
  omega

/-- After the forced rejections both terminal inequalities are necessary.
The outer prefix may itself be a proper subtree of the physical tree.
No upper bounds on weights or support are needed. -/
theorem necessary (model : Represented ask n) (outer : r.length + m = n)
    (large : a.length + (b-1) = n) (small : p.length + s = n)
    (boundary : b = capacity (e-1)) (pos : 0 < b) (tall : b < m)
    (inside : r <+: a) (nested : r <+: p)
    (sep : Disjoint (extensions a.dropLast b) (extensions p s))
    (live : ∀ x ∈ extensions r m, 0 < w x)
    (fresh : ∀ x ∈ extensions a (b-1), 1 < w x) (other : ∀ x ∈ extensions p s, 1 < w x)
    (win : Wins ask (b-1+e) 0 w) : s+2 ≤ b ∧ m+3 ≤ b+e := by
  obtain _ | h := b
  · omega
  have := last model outer large small boundary tall inside nested sep live fresh other win
  omega

end Max.HarmonicLiftTerminal
