import Max.Heat.HarmonicLiftMixed

/-!
# Tightening a two-error ancestor check

Every proper ancestor check covering the weight-two and weight-three
candidates has the same rejection cost. Tightening it can only help
on acceptance. No shape assumption on the weight-two layer is needed.
-/

namespace Max.HarmonicLiftAncestor

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRolling

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h k u : ℕ}
  {r p c a : Word} {w : Word → ℕ}

/-- Only the weight-three layer is required to be a full subtree.
The opposite half of the outer tree must still be live. -/
structure Residual (r p : Word) (m h : ℕ) (w : Word → ℕ) : Prop where
  cap : ∀ x, w x ≤ 3
  outer : ∀ x, 0 < w x → x ∈ extensions r m
  fresh : ∀ x, 2 < w x ↔ x ∈ extensions p h
  opposite : ∀ x ∈ extensions r m, x.take (r.length+1) ≠ p.take (r.length+1) → 0 < w x

private theorem length_eq (outer : r.length + m = n) (state : Residual r p m h w)
    {x : Word} (live : 0 < w x) : x.length = n := by
  obtain ⟨v, hv, rfl⟩ := state.outer x live
  simp [hv, outer]

private theorem take_eq {x y : Word} {i : ℕ} (pre : x <+: y) (le : i ≤ x.length) :
    y.take i = x.take i := by
  obtain ⟨v, rfl⟩ := pre
  exact List.take_append_of_le_length le

/-- A rejection may leave holes where the probe hit truthful candidates.
The entire opposite child survives and the fresh subtree loses exactly one unit. -/
theorem rejection_budget (model : Represented ask n) (sel : Selects ask n)
    (outer : r.length + m = n) (inner : p.length + h = n) (nested : r <+: p)
    (state : Residual r p m h w) (proper : r.length < a.length) (above : a <+: p)
    (cover : ∀ x, 1 < w x → a <+: x) {q : Q}
    (test : ∀ x : Word, x.length = n → (ask q x ↔ x.take a.length = a)) (k u : ℕ) :
    Wins ask k u (update ask w q False) ↔ m+1+u ≤ k ∧ 2*m ≤ (k-u-h)*(k-u-h-1) := by
  have pos : 0 < m := by have := above.length_le; omega
  have hit (x) (heavy : 1 < w x) : ask q x :=
    (test x (length_eq outer state (by omega))).mpr (List.prefix_iff_eq_take.mp (cover x heavy)).symm
  have high (x) (hx : 1 < update ask w q False x) : 2 < w x := by
    have yes := hit x (hx.trans_le (update_le q False x))
    simp [update, yes] at hx
    omega
  refine HarmonicLiftMixed.sparse_budget model sel outer inner nested pos ?_ ?_ ?_ k u
  · refine ⟨?_, fun x hx => state.outer x (hx.trans_le (update_le q False x)),
      fun x hx => (state.fresh x).mp (high x hx)⟩
    intro x
    by_cases heavy : 1 < w x
    · have := state.cap x
      simp [update, hit x heavy]
      omega
    exact (update_le q False x).trans (by omega)
  · intro x hx diff
    have live := state.opposite x hx diff
    have miss : ¬ ask q x := by
      intro yes
      have pre : a <+: x := List.prefix_iff_eq_take.mpr ((test x (length_eq outer state live)).mp yes).symm
      exact diff ((take_eq pre proper).trans (take_eq above proper).symm)
    simpa [update, miss] using live
  intro x hx
  have := (state.fresh x).mpr hx
  unfold update
  split <;> omega

/-- Replace a coarser first probe with any tighter prefix still covering
every candidate that can absorb a lie. Each answer remains feasible at its
original budget. Acceptance may become strictly cheaper. An erasure
leaves the original state unchanged for either probe. -/
theorem tighten (model : Represented ask n) (sel : Selects ask n)
    (outer : r.length + m = n) (inner : p.length + h = n) (nested : r <+: p)
    (state : Residual r p m h w) (proper : r.length < a.length)
    (chain : a <+: c) (above : c <+: p) (cover : ∀ x, 1 < w x → c <+: x)
    {wide tight : Q}
    (broad : ∀ x : Word, x.length = n → (ask wide x ↔ x.take a.length = a))
    (narrow : ∀ x : Word, x.length = n → (ask tight x ↔ x.take c.length = c))
    (b : Prop) (win : Wins ask k u (update ask w wide b)) :
    Wins ask k u (update ask w tight b) := by
  by_cases yes : b
  · apply win.weaken
    intro x
    by_cases live : 0 < w x
    · have len := length_eq outer state live
      by_cases hit : ask tight x
      · have pre : c <+: x := List.prefix_iff_eq_take.mpr ((narrow x len).mp hit).symm
        have both := (broad x len).mpr (List.prefix_iff_eq_take.mp (chain.trans pre)).symm
        simp [update, yes, hit, both]
      simp [update, yes, hit]
      split <;> omega
    exact (update_le tight b x).trans (by omega)
  rw [eq_false yes] at win ⊢
  rw [rejection_budget model sel outer inner nested state
    (lt_of_lt_of_le proper chain.length_le) above cover narrow]
  exact (rejection_budget model sel outer inner nested state proper (chain.trans above)
    (fun x hx => chain.trans (cover x hx)) broad k u).mp win

end Max.HarmonicLiftAncestor
