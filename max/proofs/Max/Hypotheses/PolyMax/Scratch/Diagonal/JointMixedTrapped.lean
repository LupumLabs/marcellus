import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChamber

/-! # The two starting ends of a component missing time one

For an initial root, failure to meet time one anywhere on its component
is equivalent to an opposite-sign link. This says nothing about whether
a regular arc reaches time one without turning. Count both ends of each
link, including the pairs that lose one or both labels on restriction.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTrapped

open Electrostatics Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeletePolynomialContact
open JointMixedChamber JointMixedLocus JointMixedComponent JointMixedMinority
open Max.Hypotheses.PolyMax.Diagonal.JointMixedCageInitial
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x y : Space}
  {C : Set (ℝ × Space)} {T : Finset Space}

def trapped (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  T.filter (Trapped p q i j)

theorem missing (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T) :
    ∀ y, ((1:ℝ),y) ∉ C := by
  obtain ⟨x,_,z,_,l,rfl⟩ := (member r d).mp h
  exact fun y hy => lt_irrefl (1:ℝ)
    ((exhausted r d l.1 (distinct l) ((link r d).mp l).2.2.2).2 (1,y) hy).1

theorem opposite (r : Ready p q) (d : Directed q i j) (hx : Equilibrium p q x) :
    Trapped p q i j x ↔
      ∃ u v, Link p q i j u v ∧ component p q i j x = component p q i j u := by
  constructor
  · intro h
    obtain ⟨K,cp,guard,exactly⟩ := chamber r d hx h
    obtain ⟨k,f,g,num,_,_,both⟩ := Max.Hypotheses.PolyMax.Diagonal.JointMixedCage.pair
      cp zero_lt_one guard (fun y _ => r.prepared.initial y)
    have pos : 0 < (roots p q K).encard :=
      Set.encard_pos.mpr ⟨x,(exactly x).mpr (seated hx i j)⟩
    rw [num] at pos
    have hk : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at pos
    let a : Fin k := ⟨0,hk⟩
    obtain ⟨u,v,plus,minus,_⟩ := both a
    have eq : component p q i j x = component p q i j (f a) :=
      connectedComponentIn_eq ((exactly _).mp u)
    exact ⟨_,_,(link r d).mpr ⟨u.2,plus,minus,eq ▸ (exactly _).mp v⟩,eq⟩
  rintro ⟨u,v,l,eq⟩
  unfold Trapped
  rw [eq]
  exact missing r d ((member r d).mpr ⟨u,Finset.mem_insert_self u {v},v,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self v),l,rfl⟩)

theorem either_end (r : Ready p q) (d : Directed q i j) (hx : Equilibrium p q x) :
    (∃ y, ((1:ℝ),y) ∈ component p q i j x) ↔
      ∀ z, ((0:ℝ),z) ∈ component p q i j x → z = x := by
  constructor
  · rintro ⟨y,hy⟩ z hz
    exact by_contra fun ne => lt_irrefl (1:ℝ)
      ((exhausted r d hx (Ne.symm ne) hz).2 (1,y) hy).1
  intro only
  by_contra! miss
  obtain ⟨u,v,l,eq⟩ := (opposite r d hx).mp miss
  rw [eq] at only
  exact distinct l ((only _ (seated l.1 i j)).trans
    (only _ ((link r d).mp l).2.2.2).symm)

theorem two (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T) :
    (starts T C).card = 2 := by
  obtain ⟨u,hu,v,hv,l,rfl⟩ := (member r d).mp h
  have eq : starts T (component p q i j u) = {u,v} := by
    ext z
    simp only [starts,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨fun a => JointMixedComponent.singleton r d l a.2,?_⟩
    rintro (rfl|rfl)
    · exact ⟨hu,seated l.1 _ _⟩
    exact ⟨hv,((link r d).mp l).2.2.2⟩
  rw [eq,Finset.card_pair (distinct l)]

def covered (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  (mixed p q i j T).biUnion (starts T)

theorem paired (r : Ready p q) (d : Directed q i j) (T : Finset Space) :
    (covered p q i j T).card = 2 * JointMixedPacking.count p q i j T := by
  have disj : Set.PairwiseDisjoint (↑(mixed p q i j T) : Set _) (starts T) := by
    intro a ha b hb ne
    exact Finset.disjoint_left.mpr fun _ h g => ne
      (shared (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2)
  rw [covered,Finset.card_biUnion disj,cardinality r d,
    Finset.sum_congr rfl (fun _ h => two r d h),Finset.sum_const,smul_eq_mul,mul_comm]

theorem subset (r : Ready p q) (d : Directed q i j) (T : Finset Space) :
    covered p q i j T ⊆ trapped p q i j T := by
  intro z h
  obtain ⟨C,m,a⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hz,inside⟩ := Finset.mem_filter.mp a
  have eq := recover (Finset.mem_filter.mp m).1 inside
  exact Finset.mem_filter.mpr ⟨hz,by unfold Trapped; rw [← eq]; exact missing r d m⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTrapped
