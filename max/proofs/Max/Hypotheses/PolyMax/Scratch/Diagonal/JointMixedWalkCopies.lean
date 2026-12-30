import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWalk
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSeparate

/-! # Copies of a whole finite family of walks

All the copies start in one connected region of the original
small-force, small-determinant set. A copy preserves every requested
edge still in use, and both equality and inequality of endpoints.
Different copies can be chosen disjoint even across different walks.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWalkCopies

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedNetwork JointMixedStar JointMixedMinority JointMixedMate JointMixedWalk
open JointMixedStationary JointMixedRepeat JointMixedScales
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n r m a k L l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)}
  {x y : Space} {D : Fin r → Fin n}

theorem injective (ready : Ready p q) (h : ∀ s, Directed q (donor i D s) j)
    (u : Walk m r) : Function.Injective (fun z => visit p q j i D z u) := by
  unfold visit
  generalize List.ofFn u = v
  induction v with
  | nil => exact Function.injective_id
  | cons b v ih =>
    cases b with
    | none => exact ih
    | some s => exact ih.comp (involutive ready (h s)).injective

variable [NeZero n]

structure Copy (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) (T : Finset Space)
    (D : Fin r → Fin n) (F : Finset (Edge n)) (L m : ℕ) (x y : Space) : Prop where
  kept : y ∈ T
  inside : y ∈ small p q L
  same : cell p q L y = cell p q L x
  signs : ∀ u : Walk m r, plus p q (visit p q j i D y u) = plus p q (visit p q j i D x u)
  equal : ∀ u v : Walk m r, visit p q j i D y u = visit p q j i D y v ↔
    visit p q j i D x u = visit p q j i D x v
  regions : ∀ u v : Walk m r,
    cell p q L (visit p q j i D y u) = cell p q L (visit p q j i D y v) ↔
    cell p q L (visit p q j i D x u) = cell p q L (visit p q j i D x v)
  used : ∀ (u : Walk m r) s, donor i D s ∈ donors T (visit p q j i D x u) F →
    donor i D s ∈ donors T (visit p q j i D y u) F

theorem copies (h : Family p q j T I k a m F) (le : l ≤ a) (hr : r ≤ JointMixedScaleBudget.order a - 3*l)
    (hx : i ∈ donors T x F) (D : Fin r → Fin n) :
    ∃ U : Finset Space, allowance n a l r < U.card ∧
      ∀ y ∈ U, Copy p q j i T D F (bits n l) m x y := by
  obtain ⟨e,he,ei⟩ := Finset.mem_image.mp hx
  obtain ⟨mem,inside⟩ := Finset.mem_filter.mp he
  subst i
  let L := bits n l
  let v := visit (m := m) p q j e.1 D x
  let b : Code m r := (record p q L v,wants T F e.1 D v)
  have yes : rule p q j T m r L e.1 D b x F :=
    ⟨rfl,fun _ _ hw => of_decide_eq_true hw⟩
  have large := h.copies l le r hr e mem x inside D b yes
  refine ⟨_,large,?_⟩
  intro y hy
  obtain ⟨keep,lo,same,_,recEq,more⟩ := Finset.mem_filter.mp hy
  change record p q L (visit (m := m) p q j e.1 D y) = record p q L v at recEq
  have sig (u : Walk m r) := congrArg Prod.fst (congrFun recEq u)
  have tags (u w : Walk m r) := congrFun (congrArg Prod.snd (congrFun recEq u)) w
  refine ⟨keep,lo,same,sig,?_,?_,fun u s g => more u s (decide_eq_true g)⟩
  · intro u w
    simpa only [record,decide_eq_decide] using congrArg Prod.fst (tags u w)
  intro u w
  simpa only [record,decide_eq_decide] using congrArg Prod.snd (tags u w)

theorem disjoint (ready : Ready p q) (h : Family p q j T I k a m F) (le : l ≤ a)
    (hr : r ≤ JointMixedScaleBudget.order a - 3*l) (hx : i ∈ donors T x F) (dir : ∀ s, Directed q (donor i D s) j) :
    ∃ U : Finset Space, allowance n a l r < U.card * (r+2)^(2*m) ∧
      (∀ y ∈ U, Copy p q j i T D F (bits n l) m x y) ∧
      ∀ y ∈ U, ∀ z ∈ U, ∀ u v : Walk m r, visit p q j i D y u = visit p q j i D z v → y = z := by
  obtain ⟨V,large,ok⟩ := copies h le hr hx D
  obtain ⟨U,sub,apart,pay⟩ := JointMixedSeparate.pack (injective (m := m) ready dir) V
  refine ⟨U,large.trans_le (pay.trans_eq ?_),fun _ hy => ok _ (sub hy),apart⟩
  simp only [Walk,Slot,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWalkCopies
