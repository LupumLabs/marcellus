import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionEvent

/-! # The projected closed annulus has at most four boundary points

Only observations on one of the two bounding spheres can give a
boundary point of the scalar domain. Each sphere has at most two
positions on the chosen field line. Interior points admit actual
local continuation in the open annulus.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTrace

open Electrostatics RayAngle JointTailChord JointTailSection RayPruneSectionWide
open RayPruneSectionGraph RayPruneSectionLift RayPruneSectionAnalytic
open Set Metric Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R u : ℝ} {y : Space}

def Complete (f : Frame p q) (r R : ℝ) :=
  ∀ t ∈ Icc r R, Wide p q f.c f.s (bits f.L f.K) t

def strip (f : Frame p q) (r R : ℝ) := {y | dist y f.c ∈ Icc r R}

def patch (f : Frame p q) (r R : ℝ) :=
  axial f '' (strip f r R ∩ line f)

theorem subset : patch f r R ⊆ domain f := image_mono inter_subset_right

theorem bounded (f : Frame p q) (r R : ℝ) : IsCompact (strip f r R) := by
  have eq : strip f r R = closedBall f.c R ∩ {y | r ≤ dist y f.c} := by
    ext y
    simp [strip,and_comm]
  rw [eq]
  exact (isCompact_closedBall ..).inter_right (isClosed_le continuous_const
    (continuous_id.dist continuous_const))

theorem closed (h : Complete f r R) : IsCompact (strip f r R ∩ line f) := by
  let S := strip f r R
  let g (y : Space) := field p q y - field p q y 0 • dir f.a
  have sub : S ⊆ region f := fun _ hv => h _ hv
  have eq : strip f r R ∩ line f = S ∩ g ⁻¹' {0} := by
    ext v
    constructor
    · exact fun hv => ⟨hv.1,sub_eq_zero.mpr (ray f hv.2)⟩
    exact fun hv => ⟨hv.1,sub hv.1,field p q v 0,(sub_eq_zero.mp hv.2).symm⟩
  have cf : ContinuousOn (field p q) S := fun v hv =>
    (analyticAt_field (off f (sub hv)) q).continuousAt.continuousWithinAt
  have cg : ContinuousOn g S := by unfold g; fun_prop
  have cp := bounded f r R
  rw [eq]
  exact cp.of_isClosed_subset
    (cg.preimage_isClosed_of_isClosed cp.isClosed isClosed_singleton) inter_subset_left

theorem compact (h : Complete f r R) : IsCompact (patch f r R) :=
  (closed h).image (innerSL ℝ f.e).continuous

theorem inside (h : Complete f r R) (hy : y ∈ line f)
    (hr : dist y f.c ∈ Ioo r R) : axial f y ∈ interior (patch f r R) := by
  obtain ⟨g,G⟩ := local_graph f (show axial f y ∈ domain f from mem_image_of_mem _ hy)
  have at_y : (g (axial f y)).2 = y := by rw [G.through,values,recover f hy]
  have near := (G.smooth.continuousAt.snd.dist (continuousAt_const (y := f.c))).eventually
    (isOpen_Ioo.mem_nhds (show dist (g (axial f y)).2 f.c ∈ Ioo r R from at_y.symm ▸ hr))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near,G.physical] with t ht eq
  have a : (g t).2 ∈ strip f r R := Ioo_subset_Icc_self ht
  refine ⟨(g t).2,⟨a,h _ a,(g t).1,?_⟩,congrArg Prod.fst eq⟩
  exact (sub_eq_zero.mp (congrArg Prod.snd eq)).symm

theorem boundary (h : Complete f r R) : (frontier (patch f r R)).encard ≤ 4 := by
  by_cases ord : r ≤ R
  · let S (t : ℝ) := axial f '' fiber p q (sphere f.c t) f.a
    have size (t) (ht : t ∈ Icc r R) : (S t).encard ≤ 2 :=
      (encard_image_le ..).trans
        (RayPruneSectionExteriorCap.two f.lay f.here (h t ht) f.test)
    have sub : frontier (patch f r R) ⊆ S r ∪ S R := by
      intro v hv
      obtain ⟨z,⟨hz,hf⟩,rfl⟩ := (compact h).isClosed.frontier_subset hv
      rcases hz.1.eq_or_lt with eq|lo
      · exact .inl ⟨z,⟨mem_sphere.mpr eq.symm,hf.2⟩,rfl⟩
      rcases hz.2.eq_or_lt with eq|hi
      · exact .inr ⟨z,⟨mem_sphere.mpr eq,hf.2⟩,rfl⟩
      exact (hv.2 (inside h hf ⟨lo,hi⟩)).elim
    apply (encard_mono sub).trans ((encard_union_le ..).trans _)
    exact (add_le_add (size r ⟨le_rfl,ord⟩) (size R ⟨ord,le_rfl⟩)).trans_eq (by norm_num)
  simp [patch,strip,Icc_eq_empty_of_lt (lt_of_not_ge ord)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTrace
