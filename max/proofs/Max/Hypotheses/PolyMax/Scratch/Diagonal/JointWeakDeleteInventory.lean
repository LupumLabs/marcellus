import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStops

/-! # Partition the full old inventory by first events

The equality counts actual regular trajectories ending at each
event. Every incoming family is disjoint from every other family,
including the one at the removed pole. The complementary family
continues regularly through time one.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteInventory

open Electrostatics
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeletePartition
open JointWeakDeleteFirst JointWeakDeleteGeneric JointWeakDeleteArrival
open JointWeakDeleteMultiplicity JointWeakDeleteIndex JointWeakDeleteStops
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x : Space}
  {u : unitInterval × Space}

def incoming (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (u : unitInterval × Space) :=
  (all p q).filter (Hits p q i j u.1 u.2)

def stops (r : Ready p q) (d : Directed q i j) :=
  insert ((1:unitInterval),p i) (events r d)

def lost (r : Ready p q) (d : Directed q i j) :=
  (stops r d).biUnion (incoming p q i j)

def through (r : Ready p q) (d : Directed q i j) :=
  all p q \ lost r d

theorem hit (r : Ready p q) :
    x ∈ incoming p q i j u ↔ Hits p q i j u.1 u.2 x := by
  rw [incoming,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨reg,_⟩ := h
  exact (member r.prepared.initial).mpr reg.1

theorem listed (r : Ready p q) (d : Directed q i j) :
    x ∈ lost r d ↔ ∃ t y, Hits p q i j t y x := by
  rw [lost,Finset.mem_biUnion]
  constructor
  · rintro ⟨u,_,mem⟩
    exact ⟨_,_,(hit r).mp mem⟩
  rintro ⟨t,y,h⟩
  refine ⟨(t,y),?_,(hit r).mpr h⟩
  obtain ⟨reg,f⟩ := h
  rcases place r d f with e|⟨rfl,rfl⟩
  · exact Finset.mem_insert_of_mem ((mem r d).mpr ⟨e,x,reg,f⟩)
  · exact Finset.mem_insert_self ..

theorem continued (r : Ready p q) (d : Directed q i j) :
    x ∈ through r d ↔ ∃ h : Nondegenerate p q x, ∃ y, (1,y) ∈ arc h (merge q i j) := by
  rw [through,Finset.mem_sdiff,member r.prepared.initial,listed]
  constructor
  · rintro ⟨eq,no⟩
    have h := r.prepared.initial x eq
    refine ⟨h,?_⟩
    rcases classify h (compact r.prepared.inj r.prepared.active r.net d h) with a|⟨t,y,f⟩
    · exact a
    exact (no ⟨t,y,h,f⟩).elim
  rintro ⟨h,y,yes⟩
  refine ⟨h.1,?_⟩
  rintro ⟨t,_,_,f⟩
  have bad : 1 ∈ Prod.fst '' arc h (merge q i j) := ⟨_,yes,rfl⟩
  rw [f.2] at bad
  exact (unitInterval.le_one t).not_gt bad

theorem balance (r : Ready p q) (d : Directed q i j) :
    (all p q).card = (through r d).card + (incoming p q i j (1,p i)).card +
      ∑ u ∈ events r d, (incoming p q i j u).card := by
  have sub : lost r d ⊆ all p q := by
    intro x hx
    obtain ⟨_,_,mem⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp mem).1
  have disjoint : Set.PairwiseDisjoint (stops r d : Set (unitInterval × Space))
      (incoming p q i j) := by
    intro u _ v _ ne
    exact Finset.disjoint_left.mpr fun _ hu hv => ne
      (JointWeakDeleteStops.unique r d ((hit r).mp hu) ((hit r).mp hv))
  have out : ((1:unitInterval),p i) ∉ events r d := by
    intro bad
    exact lt_irrefl (1:unitInterval) ((mem r d).mp bad).1.1.2
  calc
    _ = (through r d).card + (lost r d).card := (Finset.card_sdiff_add_card_eq_card sub).symm
    _ = _ := by rw [lost,Finset.card_biUnion disjoint,stops,Finset.sum_insert out,Nat.add_assoc]

theorem price (r : Ready p q) (d : Directed q i j) :
    (all p q).card ≤ (through r d).card + 2 * (events r d).card + 1 := by
  have pole : (incoming p q i j (1,p i)).card ≤ 1 :=
    one r d (fun _ h => (hit r).mp h)
  have sum : (∑ u ∈ events r d, (incoming p q i j u).card) ≤ 2 * (events r d).card :=
    (Finset.sum_le_sum (s := events r d) fun u hu =>
      two r d ((mem r d).mp hu).1 (fun _ h => (hit r).mp h)).trans_eq
        (by simp [Nat.mul_comm])
  rw [balance r d]
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteInventory
