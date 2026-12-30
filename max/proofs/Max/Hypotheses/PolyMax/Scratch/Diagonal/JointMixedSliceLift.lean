import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceChannel

/-! # A section through a prescribed moving component

The section plane and its radius move continuously with the point
under observation. The section equations are regular in the whole
comparison ball. Track membership in a compact, relatively open part
of the exact locus, allowing that part to turn in time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceLift

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set Filter Topology
open JointWeakDeleteSpine JointMixedSliceMap JointMixedSliceSpeed JointMixedSliceGain
open JointMixedForm JointMixedTube JointMixedSliceBarrier JointMixedSliceChannel
open JointMixedRegions

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {w z : Point} {k : Axis} {C : Block}

def meets (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ) (C : Block) :=
  {w : sectionTube p q Q k m | ∃ u, ‖u‖ ≤ limit p w.val.2 m ∧ atPoint k (view p q Q w.val) u ∈ C}

theorem view_cont (live : ActiveLine q Q) :
    Continuous (fun w : sectionTube p q Q k m => view p q Q w.val) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  exact continuous_subtype_val.continuousAt.prodMk_nhds
    ((JointMixedSliceSpeed.continuousAt live w.property.1 w.property.2.1.1).comp
      continuous_subtype_val.continuousAt)

theorem size_cont :
    Continuous (fun w : sectionTube p q Q k m => limit p w.val.2 m) :=
  continuous_const.mul ((RayLayers.gap_cont p).comp continuous_subtype_val.snd)

theorem size_pos (w : sectionTube p q Q k m) : 0 < limit p w.val.2 m :=
  mul_pos (frac_pos _) (gap_pos w.property.2.1.1)

omit [NeZero n] in
theorem eval_cont (k : Axis) : Continuous (Function.uncurry (atPoint k)) := by
  unfold Function.uncurry atPoint
  fun_prop

theorem closed (live : ActiveLine q Q) (cl : IsClosed C) :
    IsClosed (meets p q Q k m C) := by
  let W := sectionTube p q Q k m
  let D := Metric.closedBall (0:Space) 1
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let H := fun a : W × D => atPoint k (view p q Q a.1.val)
    (limit p a.1.val.2 m • a.2.val)
  have ct : Continuous H := (eval_cont k).comp
    (((view_cont live).comp continuous_fst).prodMk
      ((size_cont.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))
  have eq : meets p q Q k m C = Prod.fst '' (H ⁻¹' C) := by
    ext w
    let r := limit p w.val.2 m
    have rp : 0 < r := size_pos w
    constructor
    · rintro ⟨u,le,h⟩
      have mem : r⁻¹ • u ∈ D := by
        rw [show D = Metric.closedBall (0:Space) 1 from rfl,Metric.mem_closedBall,dist_zero_right,
          norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),inv_mul_eq_div,div_le_one rp]
        exact le
      refine ⟨(w,⟨_,mem⟩),?_,rfl⟩
      change atPoint k (view p q Q w.val) (r • r⁻¹ • u) ∈ C
      rwa [smul_inv_smul₀ rp.ne']
    rintro ⟨⟨w,u⟩,h,rfl⟩
    refine ⟨_,?_,h⟩
    change ‖limit p w.val.2 m • u.val‖ ≤ limit p w.val.2 m
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (size_pos w)]
    exact mul_le_of_le_one_right (size_pos w).le (by
      simpa only [D,Metric.mem_closedBall,dist_zero_right] using u.property)
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (cl.preimage ct)

theorem opened (sign : Aligned q Q) (live : ActiveLine q Q) (sub : C ⊆ surface p q Q)
    (apart : Disjoint C (closure (surface p q Q \ C))) :
    IsOpen (meets p q Q k m C) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro w ⟨u,close,h⟩
  let v := view p q Q w.val
  have safe := usable sign live w.property.1 w.property.2.1.1
  obtain ⟨ht,off,reg⟩ := local_control sign live w.property close
  have zero : model p q Q k v u = 0 := ((sub h).2.resolve_right fun g => ht.2.ne g.1).2
  have lt : ‖u‖ < limit p w.val.2 m :=
    strict safe w.property.2.2 w.property.2.1 close zero
  obtain ⟨g,gu,cg,ok,_⟩ := JetPersistence.persistence_unique_at (smooth k off q Q) zero reg
  let W := sectionTube p q Q k m
  let f := fun y : W => view p q Q y.val
  have ct : Continuous f := view_cont live
  have cg' : ContinuousAt (g ∘ f) w := cg.comp (f := f) ct.continuousAt
  have inside : ∀ᶠ y in 𝓝 w, ‖g (f y)‖ < limit p y.val.2 m :=
    cg'.norm.eventually_lt size_cont.continuousAt (by
      change ‖g v‖ < _
      rwa [gu])
  have stay : ∀ᶠ y in 𝓝 w, atPoint k (f y) (g (f y)) ∉ closure (surface p q Q \ C) := by
    have h' : atPoint k (f w) (g (f w)) ∉ closure (surface p q Q \ C) := by
      change atPoint k v (g v) ∉ _
      rw [gu]
      exact disjoint_left.mp apart h
    exact ((eval_cont k).continuousAt.comp (ct.continuousAt.prodMk_nhds cg')).eventually
      (isClosed_closure.isOpen_compl.eventually_mem h')
  filter_upwards [inside,stay,ct.continuousAt.eventually ok] with y hy yes root
  obtain ⟨time,away,_⟩ := local_control sign live y.property hy.le
  have actual : atPoint k (f y) (g (f y)) ∈ surface p q Q :=
    ⟨⟨time.1.le,time.2.le⟩,Or.inl ⟨away,root.1⟩⟩
  exact ⟨_,hy.le,by_contra fun no => yes (subset_closure ⟨actual,no⟩)⟩

theorem separator (sign : Aligned q Q) (live : ActiveLine q Q)
    (sub : C ⊆ surface p q Q) (cp : IsCompact C)
    (apart : Disjoint C (closure (surface p q Q \ C))) (hw : w ∈ hits p q Q k m) (inside : w ∈ C)
    (hz : z ∈ hits p q Q k m) (near : z ∈ connectedComponentIn (sectionTube p q Q k m) w) :
    z ∈ C := by
  have clop : IsClopen (meets p q Q k m C) :=
    ⟨closed live cp.isClosed,opened sign live sub apart⟩
  let a : sectionTube p q Q k m := ⟨w,JointMixedSliceChannel.subset live hw⟩
  have first : a ∈ meets p q Q k m C :=
    ⟨0,by rw [norm_zero]; exact (size_pos a).le,by rw [view,JointMixedSliceChannel.center]; exact inside⟩
  rw [connectedComponentIn_eq_image a.property] at near
  obtain ⟨v,hv,rfl⟩ := near
  obtain ⟨u,close,mem⟩ := clop.connectedComponent_subset first hv
  have zero : model p q Q k (view p q Q v.val) u = 0 :=
    ((sub mem).2.resolve_right fun bad =>
      (local_control sign live v.property close).1.2.ne bad.1).2
  have eq := JointMixedSliceBarrier.unique (usable sign live hz.1 hz.2.1.1)
    v.property.2.2 hz.2.1.2 close zero
  rw [eq,view,JointMixedSliceChannel.center] at mem
  exact mem

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceLift
