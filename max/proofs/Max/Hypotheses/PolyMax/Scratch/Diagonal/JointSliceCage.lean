import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceNetwork

/-! # Separating the cover by spatial components

Group together the labels that belong to the same spatial component
at every time. Persistence of intersections makes the two groups
closed and disjoint. A connected trajectory coming from earlier than
the interval must therefore reach at least one end in the same group.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCage

open Set JointSliceNetwork JointSlicePanel
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] {W A B U C : Region X}
  {F : Finset (Region X)} {J : Set ℝ} {w : ℝ × X}

def Same (W : Region X) (J : Set ℝ) (A B : Region X) :=
  ∀ t ∈ J, ∀ x ∈ fiber A t, fiber B t ⊆ connectedComponentIn (fiber W t) x

structure Cage (W : Region X) (J : Set ℝ) (U : Region X) : Prop where
  closed : IsClosed U
  separate : ∃ V, IsClosed V ∧ Disjoint U V ∧ window W J ⊆ U ∪ V
  same : Same W J U U

theorem group (net : Network W J F) (ha : A ∈ F) :
    ∃ U, A ⊆ U ∧ Cage W J U := by
  let L := F.filter (Same W J A)
  let R := F.filter fun B => ¬ Same W J A B
  let U := ⋃ B ∈ L, B
  let V := ⋃ B ∈ R, B
  have self : Same W J A A := by
    intro t ht x hx
    exact ((net.piece A ha).2.2 t ht).isPreconnected.subset_connectedComponentIn hx
      (fun _ hy => (net.piece A ha).1 hy)
  have sub : A ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨A,Finset.mem_filter.mpr ⟨ha,self⟩,hx⟩
  have cls (E : Finset (Region X)) (he : E ⊆ F) : IsClosed (⋃ B ∈ E, B) :=
    E.finite_toSet.isClosed_biUnion fun B hb => (net.piece B (he hb)).2.1
  have sep : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨B,hb,bz⟩ := mem_iUnion₂.mp hz
    obtain ⟨C,hc,cz⟩ := mem_iUnion₂.mp h
    obtain ⟨ib,sb⟩ := Finset.mem_filter.mp hb
    obtain ⟨ic,sc⟩ := Finset.mem_filter.mp hc
    apply sc
    intro t ht x hx
    obtain ⟨y,hy,cy⟩ := net.meet B ib C ic ⟨z,bz,cz⟩ _ ht
    rw [connectedComponentIn_eq (sb t ht x hx hy)]
    exact ((net.piece C ic).2.2 t ht).isPreconnected.subset_connectedComponentIn cy
      (fun _ hw => (net.piece C ic).1 hw)
  refine ⟨U,sub,cls L (Finset.filter_subset ..),⟨V,cls R (Finset.filter_subset ..),sep,?_⟩,?_⟩
  · intro z hz
    obtain ⟨B,hb,bz⟩ := net.cover z hz
    by_cases ok : Same W J A B
    · exact .inl (mem_iUnion₂.mpr ⟨B,Finset.mem_filter.mpr ⟨hb,ok⟩,bz⟩)
    exact .inr (mem_iUnion₂.mpr ⟨B,Finset.mem_filter.mpr ⟨hb,ok⟩,bz⟩)
  intro t ht x hx y hy
  obtain ⟨a,za⟩ := ((net.piece A ha).2.2 t ht).nonempty
  have reach (b) (hb : b ∈ fiber U t) : b ∈ connectedComponentIn (fiber W t) a := by
    obtain ⟨B,ib,bz⟩ := mem_iUnion₂.mp hb
    exact (Finset.mem_filter.mp ib).2 t ht a za bz
  rw [← connectedComponentIn_eq (reach x hx)]
  exact reach y hy

def Touch (C U : Region X) (t : ℝ) := ∃ x, (t,x) ∈ C ∩ U

def Down (C U : Region X) (J : Set ℝ) (s : ℝ) := ∀ t ∈ J, t ≤ s → Touch C U t
def Up (C U : Region X) (J : Set ℝ) (s : ℝ) := ∀ t ∈ J, s ≤ t → Touch C U t

theorem passage (cage : Cage W J U) (iv : Convex ℝ J) (con : IsPreconnected C)
    (early : ∃ z ∈ C, ∀ t ∈ J, z.1 < t) (cover : window C J ⊆ W)
    (here : w ∈ C ∩ U) :
    Down C U J w.1 ∨ Up C U J w.1 := by
  by_contra! bad
  obtain ⟨down,up⟩ := bad
  unfold Down at down
  unfold Up at up
  push Not at down up
  obtain ⟨a,ha,aw,ma⟩ := down
  obtain ⟨b,hb,wb,mb⟩ := up
  obtain ⟨V,cv,dis,sub⟩ := cage.separate
  let H : Region X := U ∩ {z | z.1 ∈ Icc a b}
  let O : Region X := V ∪ {z | z.1 ≤ a} ∪ {z | b ≤ z.1}
  have ch : IsClosed H := cage.closed.inter (isClosed_Icc.preimage continuous_fst)
  have co : IsClosed O := (cv.union (isClosed_le continuous_fst continuous_const)).union
    (isClosed_le continuous_const continuous_fst)
  have all : C ⊆ H ∪ O := by
    intro z hz
    by_cases l : z.1 ≤ a
    · exact .inr (.inl (.inr l))
    by_cases r : b ≤ z.1
    · exact .inr (.inr r)
    have h : z.1 ∈ Icc a b := ⟨le_of_not_ge l,le_of_not_ge r⟩
    have j := iv.ordConnected.out ha hb h
    rcases sub ⟨cover ⟨hz,j⟩,j⟩ with u|v
    · exact .inl ⟨u,h⟩
    exact .inr (.inl (.inl v))
  have apart : C ∩ (H ∩ O) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨s,x⟩ ⟨hc,⟨hu,l,r⟩,(v|lo)|hi⟩
    · exact disjoint_left.mp dis hu v
    · obtain rfl : s = a := le_antisymm lo l
      exact ma ⟨x,hc,hu⟩
    obtain rfl : s = b := le_antisymm r hi
    exact mb ⟨x,hc,hu⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp con H O ch co all apart with l|r
  · obtain ⟨z,hz,low⟩ := early
    exact (low a ha).not_ge (l hz).2.1
  exact (notMem_empty w) (apart ▸ (show w ∈ C ∩ (H ∩ O) from
    ⟨here.1,⟨here.2,aw,wb⟩,r here.1⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCage
