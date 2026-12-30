import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleJoin

/-! # Return to the same retained start pair or exchange between two cells

A loop has a genuine physical connection between the two roots of
its one spatial join. A two-cycle through an initial pair has four
different original roots. The other edge need not survive the
exclusions. Neither spatial join is thereby a new physical edge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleJoin.Book

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeletePolynomialContact
open JointCycleEnds JointCycleFlux JointCycleComponent JointCycleCover JointMixedMinority
open JointMixedLocus JointWeakDeletePairs
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m L : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
  {i j : Fin (m+1)} {r : Ready p q} {d : Directed q i j}
  {B : Book r d L} {a b : B.Slot} {x y z u : old p q} {T : Finset Space}

structure Initial (B : Book r d L) (a : B.Slot) (x y : old p q) : Prop where
  enter : B.origin a = .inl x
  exit : B.incoming a = .inl y

theorem Initial.block_eq (h : B.Initial a x y) : B.block a = component p q i j x.val := by
  have e := h.enter
  unfold origin at e
  rw [block,edge,e]
  rfl

theorem Initial.link (h : B.Initial a x y) : Link p q i j x.val y.val := by
  have left := B.positive a
  have right := B.negative a
  have along := (B.meet a).1
  rw [h.enter] at left
  rw [h.exit] at right along
  rw [h.block_eq] at along
  exact (JointMixedComponent.link r d).mpr
    ⟨((before r).zeros _).mp x.property,left,right,along⟩

theorem retained (ha : B.block a ∈ mixed p q i j T) :
    ∃ x y : old p q, x.val ∈ T ∧ y.val ∈ T ∧ B.Initial a x y := by
  obtain ⟨x,hx,y,hy,ln,eq⟩ := (JointMixedMinority.member r d).mp ha
  let X : old p q := ⟨x,((before r).zeros _).mpr ln.1⟩
  let Y : old p q := ⟨y,((before r).zeros _).mpr ln.2.1⟩
  have inside : (point r d (.inl Y)).val ∈ B.block a := by
    rw [eq]
    exact ((JointMixedComponent.link r d).mp ln).2.2.2
  have enter : B.origin a = .inl X := congrArg Subtype.val
    (JointCycleComponent.injective r d (a₁ := a.val) (a₂ := ⟨.inl X,ln.2.2.1⟩) eq)
  refine ⟨X,Y,hx,hy,enter,?_⟩
  rcases only B.pairing a.val inside with same|same
  · have bad : (Sum.inl Y : Ends p q i j) = .inl X := same.trans enter
    exact (JointMixedComponent.distinct ln (congrArg Subtype.val (Sum.inl.inj bad)).symm).elim
  exact same.symm

theorem Initial.loop (h : B.Initial a x y) :
    B.succ a = a ↔ cell p q L x.val = cell p q L y.val := by
  constructor
  · intro eq
    have lab := (B.meet a).2.2
    rw [outgoing,eq,h.enter,h.exit] at lab
    simpa [label] using lab.symm
  intro eq
  apply B.short.loop
  change label L (B.origin a) = label L (B.incoming a)
  rw [h.enter,h.exit,label,label,eq]

theorem Initial.one (h : B.Initial a x y) (same : B.succ a = a) :
    B.incoming a = .inl y ∧ B.outgoing a = .inl x ∧ Together p q L y.val x.val ∧
      Link p q i j x.val y.val := by
  have ln := h.link
  exact ⟨h.exit,by rw [outgoing,same,h.enter],together ⟨i,r.prepared.active i⟩ ln.2.1 ln.1
    (JointMixedComponent.distinct ln).symm (h.loop.mp same).symm,ln⟩

theorem Initial.two (h : B.Initial a x y) (next : B.succ a = b) (back : B.succ b = a) (ne : a ≠ b) :
    cell p q L x.val ≠ cell p q L y.val ∧
    ∃ z u : old p q, B.Initial b z u ∧ Link p q i j x.val y.val ∧ Link p q i j z.val u.val ∧
      Disjoint ({x,y} : Finset (old p q)) {z,u} ∧
      Together p q L y.val z.val ∧ Together p q L u.val x.val := by
  refine ⟨fun eq => ne ((h.loop.mpr eq).symm.trans next),?_⟩
  have first : ∃ z : old p q, B.origin b = .inl z ∧ Together p q L y.val z.val := by
    have pair := B.roots a
    rw [h.exit,outgoing,next] at pair
    simpa only [Sum.inl.injEq,existsAndEq,true_and,reduceCtorEq,
      false_and,exists_false,or_false] using pair
  have last : ∃ u : old p q, B.incoming b = .inl u ∧ Together p q L u.val x.val := by
    have pair := B.roots b
    rw [outgoing,back,h.enter] at pair
    simp only [Sum.inl.injEq,reduceCtorEq,false_and,and_false,exists_false,or_false] at pair
    obtain ⟨u,v,e,rfl,g⟩ := pair
    exact ⟨u,e,g⟩
  obtain ⟨z,enter,yz⟩ := first
  obtain ⟨u,exit,ux⟩ := last
  have hb : B.Initial b z u := ⟨enter,exit⟩
  have xz : x ≠ z := fun e => ne
    (B.origin_once (h.enter.trans ((congrArg Sum.inl e).trans enter.symm)))
  have yu : y ≠ u := fun e => ne
    (B.incoming_once (h.exit.trans ((congrArg Sum.inl e).trans exit.symm)))
  have xu : x ≠ u := fun e => ux.1 (congrArg Subtype.val e.symm)
  have yz' : y ≠ z := fun e => yz.1 (congrArg Subtype.val e)
  refine ⟨z,u,hb,h.link,hb.link,Finset.disjoint_left.mpr ?_,yz,ux⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  grind

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleJoin.Book
