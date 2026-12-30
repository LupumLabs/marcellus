import Mathlib.Topology.Homotopy.Lifting

/-! # Compact components over the time interval

In a Hausdorff space locally homeomorphic to the interval by a fixed
time map, a compact component over time zero carries a full section
through its initial point. The restriction to that component is a
covering by compactness. No uniform cardinality bound is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Interval

open Set Topology Filter

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] {f : X → unitInterval}

theorem components (h : IsLocalHomeomorph f) (a : X) : IsOpen (connectedComponent a) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨e,ex,_⟩ := h x
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source ex)
  let V := Metric.ball (e x) r
  have op : IsOpen V := Metric.isOpen_ball
  have mem : e x ∈ V := Metric.mem_ball_self pos
  have convex : OrdConnected V := by
    constructor
    intro a ha b hb c hc
    change ((a : ℝ) ≤ (c : ℝ)) ∧ ((c : ℝ) ≤ (b : ℝ)) at hc
    have ha' : |(a : ℝ)-(e x : ℝ)| < r := by rw [← Real.dist_eq]; exact ha
    have hb' : |(b : ℝ)-(e x : ℝ)| < r := by rw [← Real.dist_eq]; exact hb
    change dist (c : ℝ) (e x : ℝ) < r
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [abs_lt.mp ha',abs_lt.mp hb']
  have img := convex.isPreconnected.image e.symm (e.continuousOn_symm.mono sub)
  have point : x ∈ e.symm '' V := ⟨_,mem,e.left_inv ex⟩
  have near := (e.symm.isOpen_image_of_subset_source op sub).mem_nhds point
  rw [connectedComponent_eq hx]
  exact Filter.mem_of_superset near (img.subset_connectedComponent point)

variable [T2Space X]

theorem section_of_compact (h : IsLocalHomeomorph f) {x : X} (zero : f x = 0)
    (compact : IsCompact (connectedComponent x)) :
    ∃ g : unitInterval → X, Continuous g ∧ g 0 = x ∧ ∀ t, f (g t) = t := by
  let S := connectedComponent x
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let a : S := ⟨x,mem_connectedComponent⟩
  have chart : IsLocalHomeomorph (S.restrict f) :=
    h.comp (components h x).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have cover : IsCoveringMap (S.restrict f) :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (.of_openPartialHomeomorph chart.continuous fun y _ => by
        obtain ⟨e,mem,eq⟩ := chart y
        exact ⟨e,mem,eq.symm⟩)
  obtain ⟨g,lift,start⟩ := cover.exists_path_lifts (ContinuousMap.id unitInterval) a zero.symm
  refine ⟨fun t => (g t).val,continuous_subtype_val.comp g.continuous,?_,?_⟩
  · exact congrArg Subtype.val start
  exact fun t => congrFun lift t

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Interval
