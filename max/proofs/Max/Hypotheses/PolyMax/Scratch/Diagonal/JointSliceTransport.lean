import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRelation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # No change of slice components over a regular time interval

For a compact space the fiber-component quotient is Hausdorff. Under
the local connection hypothesis its time projection is a covering.
A component of the total space therefore meets every time in a single
connected component of the fiber.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRelation

open Set Topology Filter
set_option autoImplicit false
noncomputable section

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {f : X → T}

def time (f : X → T) : Quotient (parts f) → T :=
  Quotient.lift f (fun _ _ h => Together.time h)

theorem chart (ct : Continuous f) (op : IsOpenMap f) (loc : Local f) :
    IsLocalHomeomorph (time f) := by
  have c : Continuous (time f) := continuous_quot_lift (fun _ _ h => Together.time h) ct
  have o : IsOpenMap (time f) := by
    intro S h
    have eq : time f '' S = f '' (name f ⁻¹' S) := by
      ext t
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨x,rfl⟩ := onto f a
        exact ⟨x,ha,rfl⟩
      rintro ⟨x,hx,rfl⟩
      exact ⟨name f x,hx,rfl⟩
    rw [eq]
    exact op _ (h.preimage (continuous_name f))
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro a
  obtain ⟨x,rfl⟩ := onto f a
  obtain ⟨U,u,s⟩ := loc x
  have openV := open_name ct op loc _ (isOpen_interior (s := U))
  refine ⟨_,openV.mem_nhds (mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr u)),
    .of_continuous_injective_isOpenMap (c.comp continuous_subtype_val)
      (injOn_iff_injective.mp ?_) (o.comp openV.isOpenMap_subtype_val)⟩
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ e
  exact names.mpr (s y (interior_subset hy) z (interior_subset hz) e)

variable [CompactSpace X] [T2Space X] [T2Space T]

private theorem closed (ct : Continuous f) :
    IsClosed {q : X × X | name f q.1 = name f q.2} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨x,y⟩ miss
  by_cases same : f x = f y
  · let A := f ⁻¹' {f x}
    haveI : CompactSpace A := isCompact_iff_compactSpace.mp
      (isClosed_singleton.preimage ct).isCompact
    let a : A := ⟨x,rfl⟩
    let b : A := ⟨y,same.symm⟩
    have other : b ∉ connectedComponent a := by
      intro h
      apply miss
      apply names.mpr
      rw [Together,connectedComponentIn_eq_image (show x ∈ A from rfl)]
      exact mem_image_of_mem _ h
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at other
    obtain ⟨V,hv⟩ := not_forall.mp other
    obtain ⟨U,W,ou,ow,l,r,apart⟩ := normal_separation
      (V.property.1.1.isCompact.image continuous_subtype_val).isClosed
      (V.property.1.compl.1.isCompact.image continuous_subtype_val).isClosed
      (Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
    have ux : x ∈ U := l (mem_image_of_mem _ V.property.2)
    have wy : y ∈ W := r ⟨b,hv,rfl⟩
    have cover : A ⊆ U ∪ W := by
      intro z hz
      rcases em ((⟨z,hz⟩ : A) ∈ V.val) with h|h
      · exact .inl (l (mem_image_of_mem _ h))
      exact .inr (r ⟨⟨z,hz⟩,h,rfl⟩)
    have avoid : (f '' (U ∪ W)ᶜ)ᶜ ∈ 𝓝 (f x) :=
      (ct.isClosedMap _ (ou.union ow).isClosed_compl).isOpen_compl.mem_nhds
        (by rintro ⟨z,hz,e⟩; exact hz (cover e))
    filter_upwards [prod_mem_nhds (inter_mem (ou.mem_nhds ux)
      ((ct.continuousAt (x := x)).preimage_mem_nhds avoid)) (ow.mem_nhds wy)] with p hp
    intro e
    have h : Together f p.1 p.2 := names.mp e
    have sub : connectedComponentIn (f ⁻¹' {f p.1}) p.1 ⊆ U ∪ W := by
      intro z hz
      by_contra no
      exact hp.1.2 ⟨z,no,connectedComponentIn_subset (f ⁻¹' {f p.1}) p.1 hz⟩
    rcases IsPreconnected.subset_or_subset ou ow apart sub
      isPreconnected_connectedComponentIn with m|m
    · exact disjoint_left.mp apart (m h) hp.2
    exact disjoint_left.mp apart hp.1.1 (m (refl f p.1))
  have ne : ∀ᶠ p : X × X in 𝓝 (x,y), f p.1 ≠ f p.2 :=
    ((ct.comp continuous_fst).continuousAt.ne_iff_eventually_ne
      (ct.comp continuous_snd).continuousAt).mp same
  exact ne.mono fun _ e h => e (names.mp h).time

theorem separated (ct : Continuous f) (op : IsOpenMap f) (loc : Local f) :
    T2Space (Quotient (parts f)) :=
  (t2Space_iff_of_isOpenQuotientMap (show IsOpenQuotientMap (name f) from
    ⟨onto f,continuous_name f,open_name ct op loc⟩)).mpr (closed ct)

variable [SimplyConnectedSpace T] [LocPathConnectedSpace T]

theorem transport (ct : Continuous f) (op : IsOpenMap f) (loc : Local f) (x : X) :
    (∀ y ∈ connectedComponent x, f x = f y → Together f x y) ∧
    ∀ t, ∃ y ∈ connectedComponent x, f y = t := by
  letI := separated ct op loc
  have home := chart ct op loc
  have cov : IsCoveringMap (time f) :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (.of_openPartialHomeomorph home.continuous fun y _ => by
        obtain ⟨e,h,e'⟩ := home y
        exact ⟨e,h,e'.symm⟩)
  obtain ⟨g,⟨start,lift⟩,_⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id T) (f x) (name f x) rfl
  have c := continuous_name f
  have right (t) : time f (g t) = t := congrFun lift t
  constructor
  · have agree : (connectedComponent x).EqOn (g ∘ f) (name f) :=
      cov.eqOn_of_comp_eqOn isPreconnected_connectedComponent
        (g.continuous.comp ct).continuousOn c.continuousOn (fun y _ => right (f y))
        mem_connectedComponent start
    intro y hy e
    exact names.mp (start.symm.trans ((congrArg g e).trans (agree hy)))
  have quotient : IsCoinducing (name f) := isQuotientMap_quotient_mk'.isCoinducing
  have fibers (a : Quotient (parts f)) : IsConnected (name f ⁻¹' {a}) := by
    obtain ⟨y,rfl⟩ := onto f a
    have eq : name f ⁻¹' {name f y} = connectedComponentIn (f ⁻¹' {f y}) y := by
      ext z
      exact ⟨fun e => (names.mp e).symm, fun h => (names.mpr h).symm⟩
    rw [eq]
    exact ⟨⟨y,refl f y⟩,isPreconnected_connectedComponentIn⟩
  intro t
  have mem : g t ∈ name f '' connectedComponent x := by
    rw [quotient.image_connectedComponent fibers,← start]
    exact g.continuous.mapsTo_connectedComponent _
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  obtain ⟨y,hy,h⟩ := mem
  exact ⟨y,hy,(congrArg (time f) h).trans (right t)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRelation
