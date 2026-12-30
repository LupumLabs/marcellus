import Max.Hypotheses.PolyMax.Splitting.Planar.Rectangle.Basic

/-! # Persistence of strict rectangle tests

Joint eventual inequalities give a single threshold on each compact
face. The parameter filter can be a one-sided small-scale limit or
an ordinary neighborhood of a strength vector.
-/

namespace Max.Hypotheses.PolyMax.Rectangle

open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {A : Type*} {F : A → ℝ × ℝ → ℝ × ℝ} {a b : ℝ}

theorem on_compact {E : Type*} [TopologicalSpace E] {K : Set E} (compact : IsCompact K)
    {l : Filter A} {P : A → E → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ r in l, ∀ x ∈ K, P r x := by
  have all : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 := compact.mem_prod_nhdsSet_of_forall h
  exact all.curry.mono fun _ hx => hx.self_of_nhdsSet

theorem opposite_eventually {l : Filter A}
    (vertical : ∀ y ∈ Icc (0 : ℝ) 1, ∀ᶠ z in l ×ˢ 𝓝 y,
      (F z.1 (a,z.2)).1 * (F z.1 (b,z.2)).1 < 0)
    (horizontal : ∀ x ∈ Icc a b, ∀ᶠ z in l ×ˢ 𝓝 x,
      (F z.1 (z.2,0)).2 * (F z.1 (z.2,1)).2 < 0) :
    ∀ᶠ r in l, Opposite a b (F r) := by
  have vv := on_compact isCompact_Icc
    (P := fun r y => (F r (a,y)).1 * (F r (b,y)).1 < 0) vertical
  have hh := on_compact isCompact_Icc
    (P := fun r x => (F r (x,0)).2 * (F r (x,1)).2 < 0) horizontal
  filter_upwards [vv,hh] with r v h
  exact ⟨v,h⟩

variable [TopologicalSpace A] {q : A}

theorem Opposite.eventually (signs : Opposite a b (F q)) (lt : a < b)
    (joint : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, ContinuousAt (Function.uncurry F) (q,z)) :
    ∀ᶠ r in 𝓝 q, Opposite a b (F r) := by
  apply opposite_eventually
  · intro y hy
    have c (x : ℝ) (hx : x ∈ Icc a b) :
        ContinuousAt (fun z : A × ℝ => F z.1 (x,z.2)) (q,y) :=
      (joint (x,y) ⟨hx,hy⟩).comp (x := (q,y)) (f := fun z : A × ℝ => (z.1,x,z.2))
        (by fun_prop)
    rw [← nhds_prod_eq]
    exact ((c a (left_mem_Icc.mpr lt.le)).fst.mul
      (c b (right_mem_Icc.mpr lt.le)).fst).eventually (gt_mem_nhds (signs.vertical y hy))
  · intro x hx
    have c (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
        ContinuousAt (fun z : A × ℝ => F z.1 (z.2,y)) (q,x) :=
      (joint (x,y) ⟨hx,hy⟩).comp (x := (q,x)) (f := fun z : A × ℝ => (z.1,z.2,y))
        (by fun_prop)
    rw [← nhds_prod_eq]
    exact ((c 0 (left_mem_Icc.mpr zero_le_one)).snd.mul
      (c 1 (right_mem_Icc.mpr zero_le_one)).snd).eventually (gt_mem_nhds (signs.horizontal x hx))

/-- A strict test continues to give an interior zero under parameter
perturbations. The nearby maps only need continuity on the rectangle. -/
theorem Opposite.robust (signs : Opposite a b (F q)) (lt : a < b)
    (joint : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, ContinuousAt (Function.uncurry F) (q,z))
    (cont : ∀ᶠ r in 𝓝 q, ContinuousOn (F r) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ∀ᶠ r in 𝓝 q, ∃ z ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1, F r z = 0 := by
  filter_upwards [signs.eventually lt joint,cont] with r hs hc
  exact hs.zero lt hc

end
end Max.Hypotheses.PolyMax.Rectangle
