import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleTarget

/-! # Several specific donors at the same retained starts

The simultaneous test counts original positions of one sign. It
keeps the actual donor names and the full coincidence relation on
their opposite mates. Each donor separately has distinct mates.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedShared

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedNetwork JointMixedStar JointMixedMinority JointMixedMate JointMixedWalk
open JointMixedStationary JointMixedRepeat JointMixedScales JointMixedWalkCopies
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n r m a k L l : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)}
  {x y : Space} {D : Fin r → Fin n}

structure Shared (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) (T : Finset Space)
    (D : Fin r → Fin n) (F : Finset (Edge n)) (L : ℕ) (x y : Space) : Prop where
  kept : y ∈ T
  inside : y ∈ small p q L
  same : cell p q L y = cell p q L x
  sign : plus p q y = plus p q x
  all : ∀ s, donor i D s ∈ donors T y F
  mates : ∀ s t, mate p q (donor i D s) j y = mate p q (donor i D t) j y ↔
    mate p q (donor i D s) j x = mate p q (donor i D t) j x
  back : ∀ s t, donor i D t ∈ donors T (mate p q (donor i D s) j x) F →
    donor i D t ∈ donors T (mate p q (donor i D s) j y) F

theorem shared (h : Copy p q j i T D F L (m+1) x y)
    (all : ∀ s, donor i D s ∈ donors T x F) : Shared p q j i T D F L x y := by
  refine ⟨h.kept,h.inside,h.same,?_,?_,?_,?_⟩
  · simpa only [begin_at] using h.signs (stay (m+1) r)
  · intro s
    have use := h.used (stay (m+1) r) s
    rw [begin_at,begin_at] at use
    exact use (all s)
  · intro s t
    simpa only [JointMixedWalk.next] using h.equal (step m s) (step m t)
  intro s t
  simpa only [JointMixedWalk.next] using h.used (step m s) t

theorem count (h : Family p q j T I k a (m+1) F) (le : l ≤ a) (hr : r ≤ JointMixedScaleBudget.order a - 3*l)
    (all : ∀ s, donor i D s ∈ donors T x F) :
    ∃ U : Finset Space, allowance n a l r < U.card ∧
      ∀ y ∈ U, Shared p q j i T D F (bits n l) x y := by
  obtain ⟨U,large,ok⟩ := copies h le hr (all none) D
  exact ⟨U,large,fun y hy => shared (ok y hy) all⟩

theorem four (h : Family p q j T I k 18 (m+1) F) (D : Fin 3 → Fin n)
    (all : ∀ s, donor i D s ∈ donors T x F) :
    (∃ U : Finset Space, n^48 < U.card ∧
      ∀ y ∈ U, Shared p q j i T D F (10*n+76) x y) ∧
    ∃ V : Finset Space, n^12 < V.card ∧
      ∀ y ∈ V, Shared p q j i T D F (10*n^13+76) x y := by
  constructor
  · have e : bits n 1 = 10*n+76 := by simp [bits]
    rw [← e]
    exact count h (l := 1) (by decide) (by decide) all
  exact count h (l := 13) (by decide) (by decide) all

theorem opposite (ready : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : Family p q j T I k a m F) {U : Finset Space}
    (all : ∀ y ∈ U, Shared p q j i T D F L x y) (s : Slot r) :
    let d := donor i D s
    let Y := U.image (mate p q d j)
    Y.card = U.card ∧ Y ⊆ T ∧ (∀ z ∈ Y, plus p q z ≠ plus p q x) ∧
      (∀ y ∈ U, Paired p q d j y (mate p q d j y)) := by
  have sub := h.mixed.trans (JointMixedScales.sub hi)
  have used (y) (hy : y ∈ U) := JointMixedMate.used ready big sub ((all y hy).all s)
  refine ⟨Finset.card_image_iff.mpr (fun y hy z hz =>
    JointMixedMate.injective ready big sub ((all y hy).all s) ((all z hz).all s)),?_,?_,
      fun y hy => (used y hy).1⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact (used y hy).2.1
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  rw [← (all y hy).sign]
  exact (JointMixedMate.opposite (used y hy).1).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedShared
