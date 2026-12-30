import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSafe

/-! # Origins of points approaching a singularity

For the general physical merge, a singular limit ends the incoming
component. By finiteness a common neighborhood contains no points from
old trajectories other than those actually ending there.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOrigin

open Electrostatics SignSpread Graph Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteFirst JointWeakDeleteMerge
open JointWeakDeleteSafe JointWeakDeleteGeneric JointWeakDeleteArrival
open JointWeakDeleteIndex JointWeakDeleteMultiplicity

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {t : unitInterval} {x y : Space} {h : Nondegenerate p q x}

theorem alone {a b : unitInterval × Space} (lim : a ∈ closure (arc h Q))
    (on : b ∈ arc h Q) (at_time : b.1 = a.1) : b = a := by
  obtain ⟨u,hu,rfl⟩ := on
  by_contra ne
  obtain ⟨U,V,ou,ov,uu,av,dis⟩ := t2_separation ne
  have ch := chart (p := p) (JointWeakDeleteRoute.cont q Q)
  let D := connectedComponent (base h Q) ∩ (Subtype.val ⁻¹' U)
  have op : IsOpen D := (Interval.components ch _).inter (ou.preimage continuous_subtype_val)
  have near : time '' D ∈ 𝓝 a.1 := (ch.isOpenMap _ op).mem_nhds ⟨u,⟨hu,uu⟩,at_time⟩
  have around : ∀ᶠ z in 𝓝 a, z.1 ∈ time '' D ∧ z ∈ V :=
    (continuousAt_fst.eventually near).and (ov.eventually_mem av)
  obtain ⟨z,hz,⟨w,hw,eq⟩,hv⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually around).exists
  have same := JointWeakDeleteFirst.unique (show w.val ∈ arc h Q from ⟨w,hw.1,rfl⟩) hz eq
  exact disjoint_left.mp dis hw.2 (by rwa [same])

theorem terminal (lim : (t,y) ∈ closure (arc h Q)) (bad : ¬ Nondegenerate p (w q Q t) y) :
    First h Q t y := by
  refine ⟨lim,Subset.antisymm ?_ (fun _ lt => reach lim lt)⟩
  rintro _ ⟨z,hz,rfl⟩
  change z.1 < t
  apply lt_of_not_ge
  intro le
  have pre : IsPreconnected (arc h Q) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  obtain ⟨a,ha,same⟩ := pre.intermediate_value (initial h Q) hz continuous_fst.continuousOn
    (show t ∈ Icc (0:unitInterval) z.1 from ⟨unitInterval.nonneg t,le⟩)
  have eq := alone lim ha same
  apply bad
  rw [eq] at ha
  exact regular ha

theorem nearby (r : Ready p q) (e : Event p q i j t y) :
    ∀ᶠ a : unitInterval × Space in 𝓝 (t,y),
      ∀ z, At p q i j a.1 z a.2 → Hits p q i j t y z := by
  have one (z : all p q) :
      ∀ᶠ a : unitInterval × Space in 𝓝 (t,y),
        At p q i j a.1 z a.2 → Hits p q i j t y z := by
    have g := r.prepared.initial z
      ((JointWeakDeletePartition.member r.prepared.initial).mp z.property)
    by_cases lim : (t,y) ∈ closure (arc g (merge q i j))
    · exact Eventually.of_forall fun _ _ => ⟨g,terminal lim e.2.2⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds lim] with a out obs
    obtain ⟨_,on⟩ := obs
    exact (out (subset_closure on)).elim
  filter_upwards [eventually_all.mpr one] with a ok z h
  have old := (JointWeakDeletePartition.member r.prepared.initial).mpr h.choose.1
  exact ok ⟨z,old⟩ h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOrigin
