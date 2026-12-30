import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldCap

/-! # A singular limit is the first endpoint of its own component

The times covered by the regular component through the start are
exactly the half-open interval before the singular time. This rules
out counting a later singularity on an unrelated continuation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Terminal

open Set Topology Filter Electrostatics Transport Component Graph FoldCap FoldWindow

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x y : Space}
  {s t : unitInterval}

theorem absent (h : Nondegenerate p q y) (e : Event p q i t x)
    (lim : (t,x) ∈ closure (arc h i)) :
    t ∉ time '' connectedComponent (base h i) := by
  rintro ⟨a,ha,atTime⟩
  have map := chart (p := p) (continuous q i)
  have reg : Nondegenerate p (move q i (time a)) a.val.2 := a.property
  have ne : a.val.2 ≠ x := by
    intro eq
    rw [atTime,eq] at reg
    exact e.2 reg
  obtain ⟨U,W,u,w,au,xw,dis⟩ := t2_separation ne
  let D := connectedComponent (base h i) ∩
    ((fun z : solutions p (move q i) => z.val.2) ⁻¹' U)
  have op : IsOpen D :=
    (Interval.components map _).inter (u.preimage continuous_subtype_val.snd)
  have near : time '' D ∈ 𝓝 t := (map.isOpenMap _ op).mem_nhds ⟨a,⟨ha,au⟩,atTime⟩
  have box := prod_mem_nhds near (w.mem_nhds xw)
  obtain ⟨_,⟨b,hb,rfl⟩,⟨c,hc,eq⟩,bw⟩ :=
    ((mem_closure_iff_frequently.mp lim).and_eventually box).exists
  have same := Sheet.injective map (base h i) hc.1 hb eq
  exact disjoint_left.mp dis hc.2 (by rwa [same])

theorem times (h : Nondegenerate p q y) (e : Event p q i t x)
    (lim : (t,x) ∈ closure (arc h i)) :
    time '' connectedComponent (base h i) = Iio t := by
  have map := chart (p := p) (continuous q i)
  have between (a : solutions p (move q i)) (ha : a ∈ connectedComponent (base h i))
      (v : unitInterval) (le : v ≤ time a) :
      v ∈ time '' connectedComponent (base h i) :=
    isPreconnected_connectedComponent.intermediate_value mem_connectedComponent ha
      map.continuous.continuousOn
      (show v ∈ Icc (time (base h i)) (time a) from ⟨unitInterval.nonneg _,le⟩)
  ext s
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact lt_of_not_ge (fun le => absent h e lim (between a ha t le))
  intro lt
  have near : ∀ᶠ z : unitInterval × Space in 𝓝 (t,x), s < z.1 :=
    continuousAt_fst.eventually (lt_mem_nhds lt)
  obtain ⟨_,⟨a,ha,rfl⟩,later⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually near).exists
  exact between a ha s (le_of_lt later)

theorem unique (a : Hits p q i s y) (b : Hits p q i t y) : s = t := by
  obtain ⟨h,_,e,l⟩ := a
  obtain ⟨_,_,e',l'⟩ := b
  have eq := (times h e l).symm.trans (times h e' l')
  exact le_antisymm
    (le_of_not_gt fun lt => (lt_irrefl t) (show t ∈ Iio t by rw [← eq]; exact lt))
    (le_of_not_gt fun lt => (lt_irrefl s) (show s ∈ Iio s by rw [eq]; exact lt))

theorem interior (data : Prepared.Data p q) (a : Hits p q i t y) :
    t ∈ Ioo (0 : unitInterval) 1 ∧ (t : ℝ) ≠ 1/2 ∧ (∑ j, move q i t j) ≠ 0 := by
  obtain ⟨h,x,e,lim⟩ := a
  have lt : 0 < t := by
    change (0 : unitInterval) ∈ Iio t
    rw [← times h e lim]
    exact ⟨base h i,mem_connectedComponent,rfl⟩
  have top : t < 1 := lt_of_le_of_ne (unitInterval.le_one _) (by
    intro eq
    subst t
    exact e.2 (data.final i x e.1))
  have no : ¬(Prepared.time q i t = -q i ∨ Prepared.time q i t = -∑ j, q j) := by
    intro sched
    have good := data.regular i _ sched
    rw [Prepared.path] at good
    exact e.2 (good x e.1)
  refine ⟨⟨lt,top⟩,fun eq => no (.inl ?_),fun mass => no (.inr ?_)⟩
  · rw [Prepared.time,eq]
    ring
  have sum := Generic.mass (p,q) i (Prepared.time q i t)
  rw [← Prepared.line,Prepared.path] at sum
  change (∑ j, move q i t j) = (∑ j, q j) + Prepared.time q i t at sum
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Terminal
