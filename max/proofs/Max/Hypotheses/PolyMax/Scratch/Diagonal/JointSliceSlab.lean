import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRefuge
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTransport

/-! # Following components of a spatial superlevel through time -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSlab

open Set Topology Filter Metric JointSliceRefuge JointSliceRelation

set_option autoImplicit false
noncomputable section

variable {σ : Type*} {i : σ} {K : Set (σ → ℝ)} {J : Set ℝ} {x y : σ → ℝ}

def slab (i : σ) (K : Set (σ → ℝ)) (J : Set ℝ) := K ∩ {x | x i ∈ J}

def clock (i : σ) (K : Set (σ → ℝ)) (J : Set ℝ) (z : slab i K J) : J := ⟨z.val i,z.property.2⟩

theorem continuous_clock (i : σ) (K : Set (σ → ℝ)) (J : Set ℝ) :
    Continuous (clock i K J) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

theorem compact (cp : IsCompact K) (i : σ) (cl : IsClosed J) : IsCompact (slab i K J) :=
  cp.inter_right (cl.preimage (continuous_apply _))

theorem open_clock (all : ∀ x ∈ slab i K J, Rise i K x) : IsOpenMap (clock i K J) := by
  classical
  intro S op
  obtain ⟨W,o,rfl⟩ := isOpen_induced_iff.mp op
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,a,vi,_,⟨g,h⟩,_⟩ := all x.val x.property W (o.mem_nhds hx)
  let b := x.val + a • v
  have bi : b i = x.val i := by simp [b,vi]
  let f (t : J) := Function.update b i t.val
  have ct : Continuous f := by
    apply continuous_pi
    intro j
    by_cases e : j = i
    · simpa only [f,e,Function.update_self] using (continuous_subtype_val (p := (· ∈ J)))
    simp only [f,Function.update_of_ne e]
    exact continuous_const
  have eq : f (clock i K J x) = b := by
    change Function.update b i (x.val i) = b
    rw [← bi,Function.update_eq_self]
  have near : ∀ᶠ t in 𝓝 (clock i K J x), f t ∈ K ∩ W :=
    ct.continuousAt.eventually (by
      rw [eq]
      exact inter_mem (mem_interior_iff_mem_nhds.mp g) (o.mem_nhds h))
  filter_upwards [near] with t ht
  have e : f t i = t.val := Function.update_self ..
  exact ⟨⟨f t,ht.1,(show f t i ∈ J by rw [e]; exact t.property)⟩,ht.2,Subtype.ext e⟩

private theorem join {D : Set (σ → ℝ)} (c : IsPreconnected D) (sub : D ⊆ K)
    {x y : slab i K J} (hx : x.val ∈ D) (hy : y.val ∈ D)
    (same : ∀ z ∈ D, z i = x.val i) : Together (clock i K J) x y := by
  haveI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp c
  let f (z : D) : slab i K J :=
    ⟨z.val,sub z.property,(show z.val i ∈ J by rw [same _ z.property]; exact x.property.2)⟩
  have ct : Continuous f := continuous_subtype_val.subtype_mk _
  have mem : x ∈ range f := ⟨⟨_,hx⟩,rfl⟩
  apply (isPreconnected_range ct).subset_connectedComponentIn mem ?_
    (show y ∈ range f from ⟨⟨_,hy⟩,rfl⟩)
  rintro _ ⟨z,rfl⟩
  exact Subtype.ext (same _ z.property)

variable [Fintype σ]

theorem local_clock (all : ∀ x ∈ slab i K J, Rise i K x) : Local (clock i K J) := by
  intro x
  obtain ⟨v,a,vi,pos,⟨inside,_⟩,line⟩ := all x.val x.property univ univ_mem
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let b := x.val + a • v
  let f (y : slab i K J) := y.val + a • v
  let A := {y : slab i K J | f y ∈ ball b r}
  let B := {y : slab i K J | ∀ s ∈ Icc (0:ℝ) a, y.val + s • v ∈ K}
  have nA : A ∈ 𝓝 x :=
    (continuous_subtype_val.add continuous_const).continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ rp)
  have nB : B ∈ 𝓝 x := (continuous_subtype_val.continuousAt.eventually line).mono
    fun y h => h y.property.1
  let endpt (y : slab i K J) (h : y ∈ A ∩ B) : slab i K J :=
    ⟨f y,sub h.1,by simpa [f,vi] using (show y.val i ∈ J from y.property.2)⟩
  have step (y : slab i K J) (h : y ∈ A ∩ B) : Together (clock i K J) y (endpt y h) := by
    let u (s : ℝ) := y.val + s • v
    have ct : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
    apply join (isPreconnected_Icc.image u ct.continuousOn) (i := i) (J := J) ?_
      (show y.val ∈ u '' Icc (0:ℝ) a from ⟨0,left_mem_Icc.mpr pos.le,by simp [u]⟩)
      (mem_image_of_mem _ (right_mem_Icc.mpr pos.le))
    · rintro _ ⟨s,_,rfl⟩
      simp [u,vi]
    rintro _ ⟨s,hs,rfl⟩
    exact h.2 s hs
  refine ⟨_,inter_mem nA nB,?_⟩
  intro y hy z hz same
  apply (step y hy).trans
  refine Together.trans ?_ (step z hz).symm
  have t : y.val i = z.val i := congrArg Subtype.val same
  have h : Convex ℝ {w : σ → ℝ | w i = y.val i} :=
    convex_hyperplane (f := fun w : σ → ℝ => w i) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ _
  apply join (x := endpt y hy) (y := endpt z hz) ((convex_ball b r).inter h).isPreconnected
    (fun _ g => sub g.1) ⟨hy.1,by simp [endpt,f,vi]⟩ ⟨hz.1,by simp [endpt,f,vi,t]⟩
  intro w hw
  simpa [endpt,f,vi] using hw.2

def slice (i : σ) (K : Set (σ → ℝ)) (t : ℝ) := K ∩ {x | x i = t}

/-- Every component of the closed slab has exactly one connected piece
at each time. A singleton slab is also allowed. -/
theorem regular (cp : IsCompact K) (cl : IsClosed J) (iv : Convex ℝ J)
    (all : ∀ x ∈ slab i K J, Rise i K x) (hx : x ∈ slab i K J)
    {t : ℝ} (ht : t ∈ J) :
    IsConnected (slice i (connectedComponentIn (slab i K J) x) t) := by
  let A := slab i K J
  let f := clock i K J
  let a : A := ⟨x,hx⟩
  let b : J := ⟨t,ht⟩
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp (compact cp i cl)
  haveI := iv.locPathConnectedSpace
  haveI := iv.contractibleSpace ⟨t,ht⟩
  have get := transport (continuous_clock i K J) (open_clock all) (local_clock all)
  obtain ⟨z,hz,atTime⟩ := (get a).2 b
  let V := connectedComponentIn (f ⁻¹' {f z}) z
  have e : slice i (connectedComponentIn A x) t = Subtype.val '' V := by
    rw [slice,connectedComponentIn_eq_image hx]
    ext w
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,eq⟩
      have h : y ∈ connectedComponent z := by rwa [← connectedComponent_eq hz]
      exact ⟨y,(get z).1 y h (atTime.trans (show f y = b from Subtype.ext eq).symm),rfl⟩
    rintro ⟨y,hy,rfl⟩
    have mem : y ∈ connectedComponent z :=
      isPreconnected_connectedComponentIn.subset_connectedComponent (refl f z) hy
    exact ⟨⟨y,(connectedComponent_eq hz).symm ▸ mem,rfl⟩,
      congrArg Subtype.val ((Together.time (f := f) (x := z) (y := y) hy).symm.trans atTime)⟩
  rw [e]
  exact (show IsConnected V from ⟨⟨z,refl f z⟩,isPreconnected_connectedComponentIn⟩).image
    _ continuous_subtype_val.continuousOn

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSlab
