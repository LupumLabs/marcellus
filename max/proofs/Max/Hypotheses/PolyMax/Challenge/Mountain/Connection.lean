import Max.Hypotheses.PolyMax.Challenge.Mountain.Peaks
import Mathlib.Topology.Separation.Regular

/-! # Joining peaks through common boundary points

At the supremum level connecting opposite colors, no strict upper
component contains both. If their closures do not touch at that level,
compactness separates the colors even slightly below the supremum.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {P : Finset X}
  {A : Set P} {t : ℝ} {x : X}

/-- Add the peak itself even when it is below the threshold. -/
private def side (f : X → ℝ) (A : Set P) (t : ℝ) : Set X :=
  ⋃ p : A, insert (p.val : X) (closure (branch f t p.val))

private theorem side_closed (f : X → ℝ) (A : Set P) (t : ℝ) [T1Space X] :
    IsClosed (side f A t) :=
  isClosed_iUnion_of_finite fun _ => by rw [insert_eq]; exact isClosed_singleton.union isClosed_closure

private theorem peak_side {p : P} (hp : p ∈ A) : (p : X) ∈ side f A t :=
  mem_iUnion.mpr ⟨⟨p,hp⟩,Or.inl rfl⟩

private def mixed (f : X → ℝ) (A : Set P) (t : ℝ) : Prop :=
  ∃ p ∈ A, ∃ q ∈ Aᶜ, (q : X) ∈ branch f t p

private theorem lower [CompactSpace X] (ct : Continuous f) {U : Set X}
    (op : IsOpen U) (cover : ∀ x, t ≤ f x → x ∈ U) :
    ∃ d < t, ∀ x, d < f x → x ∈ U := by
  rcases eq_empty_or_nonempty Uᶜ with empty|full
  · exact ⟨t-1,sub_one_lt _,fun x _ => by
      by_contra h
      exact Set.notMem_empty x (empty ▸ (show x ∈ Uᶜ from h))⟩
  obtain ⟨x,hx,h⟩ := op.isClosed_compl.isCompact.exists_isMaxOn full ct.continuousOn
  exact ⟨f x,lt_of_not_ge fun hi => hx (cover x hi),fun y hy =>
    by_contradiction fun miss => hy.not_ge (h miss)⟩

variable [LocallyConnectedSpace X]

private theorem enters (H : Peaks f P) {p : P}
    (hi : x ∈ insert (p : X) (closure (branch f t p))) (hx : t < f x) :
    x ∈ branch f t p := by
  rcases hi with rfl|inClosure
  · exact mem_branch hx
  exact reenter H.ct inClosure hx

omit [LocallyConnectedSpace X] in
private theorem boundary (H : Peaks f P) {p : P}
    (hx : x ∈ closure (branch f t p)) (low : f x ≤ t) :
    x ∉ P ∧ f x = t := by
  refine ⟨fun peak => ?_,low.antisymm (at_least H.ct hx)⟩
  obtain ⟨y,hy,h⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (H.peak _ peak)).exists
  exact (above hy).not_ge (h.trans low)

private theorem separate (H : Peaks f P)
    (same : ∀ z, f z = t → ∀ p q : P, p ∈ A → q ∉ A → z ∈ closure (branch f (f z) p) →
      z ∉ closure (branch f (f z) q)) (single : ¬ mixed f A t) :
    Disjoint (side f A t) (side f Aᶜ t) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨⟨p,hp⟩,h⟩ := mem_iUnion.mp hz
  obtain ⟨⟨q,hq⟩,h'⟩ := mem_iUnion.mp hz'
  by_cases hi : t < f z
  · have l := enters H (p := p) h hi
    have r := enters H (p := q) h' hi
    apply single
    refine ⟨p,hp,q,hq,?_⟩
    rw [coincide l,← coincide r]
    exact mem_branch (base_above r)
  have low := le_of_not_gt hi
  rcases h with rfl|a
  · rcases h' with e|b
    · have eq : p = q := Subtype.ext e
      exact hq (eq ▸ hp)
    exact (boundary H (p := q) b low).1 p.property
  obtain ⟨out,eq⟩ := boundary H (p := p) a low
  rcases h' with rfl|b
  · exact out q.property
  subst t
  exact same z rfl p q hp hq a b

variable [CompactSpace X] [T2Space X]

private theorem sides_cover (H : Peaks f P) (A : Set P) (hi : t ≤ f x) :
    x ∈ side f A t ∪ side f Aᶜ t := by
  have closed := (side_closed f A t).union (side_closed f Aᶜ t)
  have above' (y : X) (hy : t < f y) : y ∈ side f A t ∪ side f Aᶜ t := by
    obtain ⟨p,hp⟩ := H.representative hy
    by_cases a : p ∈ A
    · exact Or.inl (mem_iUnion.mpr ⟨⟨p,a⟩,Or.inr (subset_closure hp)⟩)
    exact Or.inr (mem_iUnion.mpr ⟨⟨p,a⟩,Or.inr (subset_closure hp)⟩)
  by_cases member : x ∈ P
  · by_cases a : (⟨x,member⟩ : P) ∈ A
    · exact Or.inl (peak_side a)
    exact Or.inr (peak_side (A := Aᶜ) a)
  apply closed.closure_subset
  exact mem_closure_iff_frequently.mpr ((H.rise x member).mono fun y hy =>
    above' y (hi.trans_lt hy))

/-- Any two-coloring that separates peaks separates upper components
that touch at a common level. -/
theorem Peaks.contact [PreconnectedSpace X] (H : Peaks f P) (A : Set P)
    (left : A.Nonempty) (right : Aᶜ.Nonempty) :
    ∃ z, (∀ p ∈ A, ∀ q ∈ Aᶜ, (q : X) ∉ branch f (f z) p) ∧
      ∃ p ∈ A, ∃ q ∈ Aᶜ, z ∈ closure (branch f (f z) p) ∧
      z ∈ closure (branch f (f z) q) := by
  obtain ⟨p,hp⟩ := left
  obtain ⟨q,hq⟩ := right
  let M := {t | mixed f A t}
  have ne : M.Nonempty := by
    obtain ⟨y,_,min⟩ := isCompact_univ.exists_isMinOn ⟨(p:X),mem_univ _⟩ H.ct.continuousOn
    refine ⟨f y-1,p,hp,q,hq,?_⟩
    exact isPreconnected_univ.subset_connectedComponentIn (mem_univ (p:X))
      (fun z hz => show f y - 1 < f z from (sub_one_lt (f y)).trans_le (min hz)) (mem_univ (q:X))
  have bd : BddAbove M := by
    obtain ⟨y,_,max⟩ := isCompact_univ.exists_isMaxOn ⟨(p:X),mem_univ _⟩ H.ct.continuousOn
    refine ⟨f y,?_⟩
    rintro r ⟨u,_,v,_,h⟩
    exact (above h).le.trans (max (mem_univ v.val))
  let t := sSup M
  have single : ¬ mixed f A t := by
    rintro ⟨u,hu,v,hv,h⟩
    obtain ⟨r,rt,hr⟩ := higher H.ct h
    exact rt.not_ge (le_csSup bd (show r ∈ M from ⟨u,hu,v,hv,hr⟩))
  by_contra! bad
  have sep := separate H (A := A) (t := t) (fun x eq u v hu hv h =>
    bad x (fun a ha b hb e => single ⟨a,ha,b,hb,by rw [← eq]; exact e⟩) u hu v hv h) single
  obtain ⟨U,V,op,op',left,right,dis⟩ :=
    normal_separation (side_closed _ _ _) (side_closed _ _ _) sep
  obtain ⟨d,dt,wide⟩ := lower H.ct (t := t) (op.union op') fun _ hi =>
    union_subset_union left right (sides_cover H A hi)
  obtain ⟨r,⟨u,hu,v,hv,h⟩,dr⟩ := exists_lt_of_lt_csSup ne dt
  have cover : branch f r u ⊆ U ∪ V := fun y hy => wide _ (dr.trans (above hy))
  have hit : (branch f r u ∩ U).Nonempty :=
    ⟨u,mem_branch (base_above h),left (peak_side hu)⟩
  have sub := isPreconnected_connectedComponentIn.subset_left_of_subset_union op op' dis cover hit
  exact Set.disjoint_left.mp dis (sub h) (right (peak_side hv))

end Max.Hypotheses.PolyMax.Challenge.Mountain
