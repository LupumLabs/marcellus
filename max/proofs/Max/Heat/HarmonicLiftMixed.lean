import Max.Heat.HarmonicLiftParity
import Max.Heat.HarmonicLiftRolling

/-!
# Exact cost of a mixed one-error residual

Only the distinguished subtree and the opposite outer child need
survive. Missing candidates elsewhere do not lower the budget.
-/

namespace Max.HarmonicLiftMixed

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRobust
open HarmonicLiftRolling TreeLies
open scoped Classical

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h k : ℕ} {r p : Word} {w : Word → ℕ}

/-- Only extensions of the certified prefix are possible. Among them,
exactly the extensions of the tentative prefix can absorb one lie. -/
noncomputable def weight (r p : Word) (m h : ℕ) (x : Word) : ℕ :=
  if x ∈ extensions r m then (if x ∈ extensions p h then 2 else 1) else 0

private theorem checkpoint : Checkpoint r p m h 2 (weight r p m h) := by
  constructor
  · intro x
    unfold weight
    split_ifs <;> decide
  · intro x hx
    by_contra out
    simp [weight, out] at hx
  intro x hx
  by_contra out
  simp [weight, out] at hx
  split at hx <;> omega

/-- A certified leaf needs no further questions. -/
theorem terminal (r : Word) : Done (weight r r 0 0) :=
  HarmonicLiftOneLie.finished checkpoint.live

private theorem length_eq (len : p.length + h = n) {x : Word} (hx : x ∈ extensions p h) :
    x.length = n := by
  obtain ⟨u, hu, rfl⟩ := hx
  simp [hu, len]

/-- A represented test hitting two disjoint prefixes accepts both in full. -/
theorem apart (model : Represented ask n) (left : r.length + m = n)
    (right : p.length + h = n) (dis : Disjoint (extensions r m) (extensions p h)) :
    Apart ask (extensions r m) (extensions p h) := by
  have fill {t x y z : Word} {d : ℕ} {q : Q} (len : t.length + d = n)
      (hx : x ∈ extensions t d) (hy : y ∈ extensions t d) (lz : z.length = n)
      (out : z ∉ extensions t d) (hit : ask q x) (other : ask q z) : ask q y := by
    have lx := length_eq len hx
    have ly := length_eq len hy
    rcases model q with ⟨a, b, c, test⟩ | empty
    case inr => exact (empty _ lx hit).elim
    obtain ⟨probe, sel⟩ := mixed_selects n t (by omega)
    have lam := HarmonicLiftParity.laminar (ask := mixed) (n := n)
      (fun ⟨e, f, g⟩ => .inl ⟨e, f, g, fun _ _ => Iff.rfl⟩)
    exact (test y ly).mpr (lam probe (a, b, c) x (mem_words.mpr lx) y (mem_words.mpr ly)
      z (mem_words.mpr lz) ((sel x lx).mpr ((prefix_iff (lx.trans len.symm)).mpr hx))
      ((sel y ly).mpr ((prefix_iff (ly.trans len.symm)).mpr hy))
      ((test x lx).mp hit) ((test z lz).mp other)
      (fun yes => out ((prefix_iff (lz.trans len.symm)).mp ((sel z lz).mp yes))))
  refine ⟨dis, ?_⟩
  rintro q ⟨x, hx, hit⟩ ⟨z, hz, other⟩ y (hy | hy)
  · exact fill left hx hy (length_eq right hz) (Set.disjoint_left.mp dis.symm hz) hit other
  exact fill right hz hy (length_eq left hx) (Set.disjoint_left.mp dis hx) other hit

/-- The opposite child alone supplies the live witness for the triangular bound. -/
theorem necessary_opposite (model : Represented ask n) (outer : r.length + m = n)
    (inner : p.length + h = n) (nested : r <+: p) (pos : 0 < m)
    (live : ∀ x ∈ extensions r m, x.take (r.length+1) ≠ p.take (r.length+1) → 0 < w x)
    (fresh : ∀ x ∈ extensions p h, 1 < w x)
    (win : Wins ask k 0 w) : m+1 ≤ k ∧ 2*m ≤ (k-h)*(k-h-1) := by
  rw [← twice_capacity]
  suffices bound : m+1 ≤ k ∧ m ≤ capacity (k-h) from
    ⟨bound.1, Nat.mul_le_mul_left _ bound.2⟩
  have heavy := tree p h (ask := ask) (by rwa [inner])
  obtain ⟨t, rfl⟩ := nested
  cases t with
  | nil =>
    simp only [List.append_nil] at inner
    have eq : h = m := by omega
    subst h
    have bound := (weighted heavy fresh win).2
    refine ⟨?_, bound⟩
    by_contra! small
    rw [show k-m = 0 by omega, capacity] at bound
    omega
  | cons b t =>
    let v := r ++ [!b]
    simp only [List.length_append, List.length_cons] at inner
    have size : v.length + (m-1) = n := by simp [v]; omega
    have dis : Disjoint (extensions (r ++ b :: t) h) (extensions v (m-1)) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨u, _, rfl⟩ ⟨z, _, eq⟩
      simp [v] at eq
    have other (x) (hx : x ∈ extensions v (m-1)) : 0 < w x := by
      obtain ⟨u, hu, rfl⟩ := hx
      apply live _ ⟨(!b) :: u, by simp [hu]; omega, by simp [v]⟩
      simp [v, List.take_append]
    have split := apart model (by simpa using inner) size dis
    have spare := tree v (m-1) (ask := ask) (by rwa [size])
    have bound := weighted_apart heavy fresh split spare other (by omega) win
    omega

/-- The lower bound only needs live and fresh witnesses. Other candidates
may have arbitrary weights. -/
theorem necessary (model : Represented ask n) (outer : r.length + m = n)
    (inner : p.length + h = n) (nested : r <+: p) (pos : 0 < m)
    (live : ∀ x ∈ extensions r m, 0 < w x) (fresh : ∀ x ∈ extensions p h, 1 < w x)
    (win : Wins ask k 0 w) : m+1 ≤ k ∧ 2*m ≤ (k-h)*(k-h-1) :=
  necessary_opposite model outer inner nested pos (fun x hx _ => live x hx) fresh win

/-- Holes on the distinguished side outside the fresh subtree are immaterial.
Visible erasures cost one probe each. -/
theorem sparse_budget (model : Represented ask n) (sel : Selects ask n)
    (outer : r.length + m = n) (inner : p.length + h = n) (nested : r <+: p)
    (pos : 0 < m) (state : Checkpoint r p m h 2 w)
    (live : ∀ x ∈ extensions r m, x.take (r.length+1) ≠ p.take (r.length+1) → 0 < w x)
    (fresh : ∀ x ∈ extensions p h, 1 < w x) (k u : ℕ) :
    Wins ask k u w ↔ m+1+u ≤ k ∧ 2*m ≤ (k-u-h)*(k-u-h-1) := by
  have lower := fun {b : ℕ} => necessary_opposite (k := b) model outer inner nested pos live fresh
  constructor
  · intro win
    have hard : ¬ Done w := fun stop => by
      have := (lower (b := 0) stop).1
      omega
    obtain ⟨_, clean⟩ := win.strip hard
    obtain ⟨size, room⟩ := lower clean
    exact ⟨by omega, room⟩
  rintro ⟨size, room⟩
  have le : h ≤ m := by have := nested.length_le; omega
  have clean := (mixed_budget sel outer inner le room state).pad (m := k-u) (by omega)
  simpa only [Nat.sub_add_cancel (show u ≤ k by omega)] using clean.retry u

/-- Exact budget at a positive outer height, for any particular nested pair. -/
theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    (outer : r.length + m = n) (inner : p.length + h = n) (nested : r <+: p)
    (pos : 0 < m) (k : ℕ) :
    Wins ask k 0 (weight r p m h) ↔ m+1 ≤ k ∧ 2*m ≤ (k-h)*(k-h-1) := by
  refine sparse_budget model sel outer inner nested pos checkpoint ?_ ?_ k 0
  · intro x hx _
    rw [weight, if_pos hx]
    split <;> decide
  intro x hx
  have sub : x ∈ extensions r m := by
    obtain ⟨t, rfl⟩ := nested
    obtain ⟨u, hu, rfl⟩ := hx
    rw [List.length_append] at inner
    exact ⟨t ++ u, by rw [List.length_append]; omega, List.append_assoc ..⟩
  rw [weight, if_pos sub, if_pos hx]
  decide

/-- With the full tree live, the value depends only on the height of the
distinguished prefix. -/
theorem full_budget (model : Represented ask m) (sel : Selects ask m)
    (inner : p.length + h = m) (pos : 0 < m) (k : ℕ) :
    Wins ask k 0 (weight [] p m h) ↔ m+1 ≤ k ∧ 2*m ≤ (k-h)*(k-h-1) :=
  exact_budget model sel (by simp) inner List.nil_prefix pos k

/-- Two digits separate a uniform restart from both mixed residuals.
Each additional tentative digit saves one question in this example. -/
theorem two_digits (model : Represented ask 2) (sel : Selects ask 2) (k : ℕ) :
    (Wins ask k 0 (weight [] [] 2 2) ↔ 5 ≤ k) ∧
    (Wins ask k 0 (weight [] [false] 2 1) ↔ 4 ≤ k) ∧
    (Wins ask k 0 (weight [] [false, false] 2 0) ↔ 3 ≤ k) := by
  have threshold (e : ℕ) : 2*2 ≤ e*(e-1) ↔ 3 ≤ e := by
    constructor
    · intro room
      by_contra! small
      have := Nat.mul_le_mul (show e ≤ 2 by omega) (show e-1 ≤ 1 by omega)
      omega
    intro large
    exact le_trans (by decide : 2*2 ≤ 3*2) (Nat.mul_le_mul large (by omega))
  rw [full_budget model sel rfl (by decide), full_budget model sel rfl (by decide),
    full_budget model sel rfl (by decide), threshold, threshold, threshold]
  omega

end Max.HarmonicLiftMixed
