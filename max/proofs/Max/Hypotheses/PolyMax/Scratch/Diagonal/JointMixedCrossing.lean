import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTrapped

/-! # Exact loss when only some starting labels are retained

Each mixed component on the full list contributes two labels if
both remain, one if the pair crosses the cut, and none if both are
discarded. The same crossing count is visible from either side.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrossing

open Electrostatics Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedLocus JointMixedComponent
open JointMixedMinority JointMixedTrapped
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {A T : Finset Space} {C : Set (ℝ × Space)}

theorem mono (r : Ready p q) (d : Directed q i j) (h : T ⊆ A) :
    mixed p q i j T ⊆ mixed p q i j A := by
  intro C hc
  obtain ⟨x,u,y,v,l,eq⟩ := (member r d).mp hc
  exact (member r d).mpr ⟨x,h u,y,h v,l,eq⟩

theorem both (r : Ready p q) (d : Directed q i j) (h : T ⊆ A)
    (hc : C ∈ mixed p q i j A) :
    C ∈ mixed p q i j T ↔ (starts T C).card = 2 := by
  refine ⟨two r d,fun num => ?_⟩
  have eq : starts T C = starts A C :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ h) (by rw [num,two r d hc])
  obtain ⟨x,u,y,v,l,rfl⟩ := (member r d).mp hc
  have keep (z) (hz : z ∈ A) (hit : ((0:ℝ),z) ∈ component p q i j x) : z ∈ T :=
    (Finset.mem_filter.mp (show z ∈ starts T (component p q i j x) from
      eq.symm ▸ Finset.mem_filter.mpr ⟨hz,hit⟩)).1
  exact (member r d).mpr ⟨x,keep x u (seated l.1 _ _),y,keep y v ((link r d).mp l).2.2.2,l,rfl⟩

theorem partition (r : Ready p q) (d : Directed q i j) (h : T ⊆ A)
    (full : ∀ x, x ∈ A ↔ Equilibrium p q x) :
    (trapped p q i j T).card = ∑ C ∈ mixed p q i j A, (starts T C).card := by
  have eq : trapped p q i j T = (mixed p q i j A).biUnion (starts T) := by
    ext x
    constructor
    · intro hx
      obtain ⟨keep,miss⟩ := Finset.mem_filter.mp hx
      have root := (full x).mp (h keep)
      obtain ⟨u,v,l,e⟩ := (opposite r d root).mp miss
      exact Finset.mem_biUnion.mpr ⟨component p q i j x,(member r d).mpr
        ⟨u,(full u).mpr l.1,v,(full v).mpr l.2.1,l,e⟩,
        Finset.mem_filter.mpr ⟨keep,seated root i j⟩⟩
    intro hx
    obtain ⟨C,m,a⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨keep,inside⟩ := Finset.mem_filter.mp a
    have e := recover (Finset.mem_filter.mp m).1 inside
    exact Finset.mem_filter.mpr ⟨keep,by unfold JointMixedChamber.Trapped; rw [← e]; exact missing r d m⟩
  rw [eq,Finset.card_biUnion]
  intro a ha b hb ne
  exact Finset.disjoint_left.mpr fun _ u v => ne
    (shared (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp v).2)

theorem split (r : Ready p q) (d : Directed q i j) (h : T ⊆ A)
    (full : ∀ x, x ∈ A ↔ Equilibrium p q x) :
    (trapped p q i j T).card + JointMixedPacking.count p q i j (A \ T) =
      JointMixedPacking.count p q i j A + JointMixedPacking.count p q i j T := by
  have cell (C) (hc : C ∈ mixed p q i j A) :
      (starts T C).card + (if C ∈ mixed p q i j (A \ T) then 1 else 0) =
        1 + (if C ∈ mixed p q i j T then 1 else 0) := by
    have dis : starts (A \ T) C = starts A C \ starts T C := by
      ext x
      simp only [starts,Finset.mem_sdiff,Finset.mem_filter]
      tauto
    have size := Finset.card_sdiff_add_card_eq_card
      (show starts T C ⊆ starts A C from Finset.filter_subset_filter _ h)
    rw [← dis,two r d hc] at size
    simp only [both r d (show A \ T ⊆ A from Finset.sdiff_subset) hc,both r d h hc]
    split_ifs <;> omega
  have sum := Finset.sum_congr rfl cell
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (mono r d Finset.sdiff_subset),
    Finset.inter_eq_right.mpr (mono r d h),Finset.sum_const,smul_eq_mul,mul_one] at sum
  rw [partition r d h full,cardinality r d,cardinality r d,cardinality r d]
  simpa using sum

theorem total (r : Ready p q) (d : Directed q i j)
    (full : ∀ x, x ∈ A ↔ Equilibrium p q x) :
    (trapped p q i j A).card = 2 * JointMixedPacking.count p q i j A := by
  rw [partition r d (Finset.Subset.refl A) full,cardinality r d,
    Finset.sum_congr rfl (fun _ h => two r d h),Finset.sum_const,smul_eq_mul,mul_comm]

def crossing (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  trapped p q i j T \ covered p q i j T

theorem balance (r : Ready p q) (d : Directed q i j) (h : T ⊆ A)
    (full : ∀ x, x ∈ A ↔ Equilibrium p q x) :
    JointMixedPacking.count p q i j A = JointMixedPacking.count p q i j T +
      JointMixedPacking.count p q i j (A \ T) + (crossing p q i j T).card := by
  have le := Finset.card_sdiff_add_card_eq_card (JointMixedTrapped.subset r d T)
  rw [paired r d] at le
  have g := split r d h full
  unfold crossing
  omega

theorem symmetry (r : Ready p q) (d : Directed q i j) (h : T ⊆ A)
    (full : ∀ x, x ∈ A ↔ Equilibrium p q x) :
    (crossing p q i j T).card = (crossing p q i j (A \ T)).card := by
  have g := balance r d h full
  have f := balance r d (T := A \ T) Finset.sdiff_subset full
  rw [Finset.sdiff_sdiff_eq_self h] at f
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrossing
