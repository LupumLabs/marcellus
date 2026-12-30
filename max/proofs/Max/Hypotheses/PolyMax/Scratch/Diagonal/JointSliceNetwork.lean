import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceDouble

/-! # A finite cover whose intersections persist on a time interval

Project the separate charts only after bounding their components.
The lists of bad times are formed once, before choosing an interval.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceNetwork

open Set JointSliceClosed JointSliceFreeze JointSlicePanel JointSliceDouble JointSliceSweep
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {X σ ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype σ] [Fintype ι]
  {D : ℕ} {J : Set ℝ}

abbrev Region (X : Type*) := Set (ℝ × X)

structure Network (W : Region X) (J : Set ℝ) (F : Finset (Region X)) : Prop where
  cover : ∀ w ∈ window W J, ∃ A ∈ F, w ∈ A
  piece : ∀ A ∈ F, A ⊆ W ∧ IsClosed A ∧ ∀ t ∈ J, IsConnected (fiber A t)
  meet : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty → ∀ t ∈ J, ∃ x, (t,x) ∈ A ∩ B

def area (P : ι → Panel σ X D) : Region X := ⋃ i, (P i).image

theorem gather {α β : Type*} [Fintype α] (F : α → Finset β) {k : ℕ}
    (size : ∀ a, (F a).card ≤ k) :
    (Finset.univ.biUnion F).card ≤ Fintype.card α * k := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => size i).trans ?_)
  simp

theorem assemble (P : ι → Panel σ X D) (hd : 0 < D) (ne : J.Nonempty)
    (good : ∀ i, Stable (P i).body J)
    (link : ∀ i j, Sweeps none (overlap (P i) (P j)) J) :
    ∃ F : Finset (Region X), F.card ≤ Fintype.card ι * D ^ Fintype.card σ ∧
      Network (area P) J F := by
  choose E size eq using fun i => (P i).pieces hd (good i) ne
  let patches i := (E i).image (fun C => (P i).proj '' C)
  let F := Finset.univ.biUnion patches
  have mem (A) : A ∈ F ↔ ∃ i, ∃ C ∈ parts ((P i).domain J), (P i).proj '' C = A := by
    simp only [F,patches,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,← eq,
      Finset.mem_coe]
  refine ⟨F,gather patches (fun i => Finset.card_image_le.trans (size i)),?_,?_,?_⟩
  · rintro w ⟨hw,hj⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    obtain ⟨x,hx,rfl⟩ := hi
    have h : x ∈ (P i).domain J := ⟨hx,hj⟩
    exact ⟨_,(mem _).mpr ⟨i,_,⟨x,h,rfl⟩,rfl⟩,x,mem_connectedComponentIn h,rfl⟩
  · intro A ha
    obtain ⟨i,C,hc,rfl⟩ := (mem _).mp ha
    refine ⟨?_,(((P i).part_compact (good i).1 hc).image (P i).continuous).isClosed,
      fun _ ht => (P i).slice_connected (good i) hc ht⟩
    obtain ⟨x,_,rfl⟩ := hc
    exact (image_mono ((connectedComponentIn_subset _ x).trans inter_subset_left)).trans
      (subset_iUnion (fun j => (P j).image) i)
  intro A ha B hb hit t ht
  obtain ⟨i,C,hc,rfl⟩ := (mem _).mp ha
  obtain ⟨j,E,he,rfl⟩ := (mem _).mp hb
  exact JointSliceDouble.meet (P i) (P j) hd (good i) (good j) (link i j) hc he hit ht

def events (m r D : ℕ) := m * D^(r+1) + m^2 * (4*D+10)^(2*r+1)

theorem construct (P : ι → Panel σ X D) (hd : 0 < D)
    (compat : ∀ i j, Compatible (P i) (P j)) :
    ∃ B : Finset ℝ, B.card ≤ events (Fintype.card ι) (Fintype.card σ) D ∧
      ∀ J ⊆ UnitTime, IsClosed J → Convex ℝ J → J.Nonempty →
        (J.Subsingleton ∨ Disjoint J (B : Set ℝ)) →
        ∃ F : Finset (Region X), F.card ≤ Fintype.card ι * D ^ Fintype.card σ ∧
          Network (area P) J F := by
  choose R bd reaches using fun a : ι × ι =>
    JointSliceDouble.events (P a.1) (P a.2) (compat _ _)
  let B := (Finset.univ.biUnion fun i => (P i).bad) ∪ Finset.univ.biUnion R
  refine ⟨B,?_,?_⟩
  · refine (Finset.card_union_le ..).trans
      (Nat.add_le_add (gather _ fun i => (P i).size) ((gather R bd).trans ?_))
    simp [sq]
  intro J sub cl iv ne ok
  refine assemble P hd ne (fun i => (P i).stable cl iv ?_) ?_
  · exact ok.imp_right fun h => h.mono_right fun t ht =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩)
  intro i j
  rcases ok with one|apart
  · intro U V _ _ _ _ x hx hu t ht
    exact ⟨x,hx,hu,one hx.2 ht⟩
  exact reaches (i,j) J sub cl iv (apart.mono_right fun t ht =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,ht⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceNetwork
