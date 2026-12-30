import Max.Hypotheses.PolyMax.Challenge.Mountain.Local.Ascent

/-! # Connecting near-superlevel points by ascending segments -/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain.Local

open Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {D K : Set Space} {f : Space → ℝ} {x v : Space} {r : ℝ}

abbrev high (D : Set Space) (f : Space → ℝ) (x : Space) := {y ∈ D | f x < f y}

theorem Rays.frequently (h : Rays D K f x r) (mem : v ∈ K)
    (slope : 0 ≤ fderiv ℝ f x v) : ∃ᶠ y in 𝓝 x, f x < f y := by
  have inc := (h.2.self_of_nhds v mem).2 slope
  have cont : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  apply cont.frequently
  exact ((eventually_mem_nhdsWithin.and (eventually_mem_set.mpr (Icc_mem_nhdsGT h.1))).mono
    fun t ht => inc t ⟨ht.1,ht.2.2⟩).frequently

private theorem neighborhood (op : IsOpen D) {y : Space} (dom : y ∈ D)
    (cont : ContinuousAt f y) (pos : f x < f y) :
    connectedComponentIn (high D f x) y ∈ 𝓝 y := by
  have inside : high D f x ∈ 𝓝 y := inter_mem (op.mem_nhds dom) (cont (lt_mem_nhds pos))
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp inside
  exact mem_of_superset (ball_mem_nhds y hδ)
    ((convex_ball y δ).isPreconnected.subset_connectedComponentIn (mem_ball_self hδ) sub)

/-- Slide to the endpoint, then move the base of the segment back to the
critical point inside its endpoint neighborhood. -/
theorem Rays.reach (h : Rays D K f x r) (op : IsOpen D) (mem : v ∈ K)
    (slope : 0 ≤ fderiv ℝ f x v) :
    ∀ᶠ y in 𝓝 x, f x < f y → 0 ≤ fderiv ℝ f y v →
      y ∈ connectedComponentIn (high D f x) (x + r • v) := by
  have tip := h.2.self_of_nhds v mem
  have top := tip.1 r (right_mem_Icc.mpr h.1.le)
  have nb := neighborhood op top.1 top.2 (tip.2 slope r ⟨h.1,le_rfl⟩)
  have cont : ContinuousAt (fun y : Space => y + r • v) x :=
    continuousAt_id.add continuousAt_const
  filter_upwards [h.2,cont.preimage_mem_nhds nb] with y hy hit blue nonneg
  rw [connectedComponentIn_eq hit]
  let g (t : ℝ) := y + t • v
  have C : IsPreconnected (g '' Icc 0 r) :=
    isPreconnected_Icc.image g (show Continuous g by unfold g; fun_prop).continuousOn
  have sub : g '' Icc 0 r ⊆ high D f x := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨((hy v mem).1 t ht).1,?_⟩
    rcases ht.1.eq_or_lt with eq | lt
    · simpa [g,← eq] using blue
    exact blue.trans ((hy v mem).2 nonneg t ⟨lt,ht.2⟩)
  exact C.subset_connectedComponentIn ⟨r,right_mem_Icc.mpr h.1.le,rfl⟩ sub
    ⟨0,left_mem_Icc.mpr h.1.le,by simp [g]⟩

/-- A connected family of ascending directions joins the two ends. -/
theorem Rays.join (h : Rays D K f x r) (con : IsPreconnected K)
    (initial : ∀ v ∈ K, 0 ≤ fderiv ℝ f x v) (mem : v ∈ K) (opp : -v ∈ K) :
    connectedComponentIn (high D f x) (x + r • v) =
      connectedComponentIn (high D f x) (x + r • (-v)) := by
  let g (w : Space) := x + r • w
  have C := con.image g (show Continuous g by unfold g; fun_prop).continuousOn
  have sub : g '' K ⊆ high D f x := by
    rintro _ ⟨w,hw,rfl⟩
    have ray := h.2.self_of_nhds w hw
    exact ⟨(ray.1 r (right_mem_Icc.mpr h.1.le)).1,ray.2 (initial w hw) r ⟨h.1,le_rfl⟩⟩
  exact connectedComponentIn_eq (C.subset_connectedComponentIn ⟨v,mem,rfl⟩ sub ⟨-v,opp,rfl⟩)

end
end Max.Hypotheses.PolyMax.Challenge.Mountain.Local
