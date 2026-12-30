import Max.Hypotheses.PolyMax.Annulus.Survival.Winner

/-! # Harmonic supports for the adaptive sign test -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Blocks

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Selection

variable {n m k B : ℕ} {g : Blocks n m k} {v : ℂ → Fin n → ℝ}
    {r : ℂ → Fin n → ℂ} {w : ℂ}

private theorem peak_support (g : Blocks n m k) (h : ∀ i, SupportedAt (fun z => v z i) w) :
    SupportedAt (fun z => g.peak (v z)) w :=
  SupportedAt.sup' (f := fun i z => v z i) g.nonempty (fun i _ => h i)

private theorem baseline_support (g : Blocks n m k) (B : ℕ)
    (h : ∀ i, SupportedAt (fun z => v z i) w) :
    SupportedAt (fun z => g.baseline B (v z)) w := by
  have top : SupportedAt (fun z => g.largest (v z)) w :=
    SupportedAt.sup' (f := fun i z => v z i)
      (g.nonempty.mono (Finset.subset_univ _)) (fun i _ => h i)
  simpa only [baseline,sub_eq_add_neg] using
    (SupportedAt.const 0 w).max (top.add (SupportedAt.const (-(B:ℝ)) w))

/-- The peak has coefficient εm/(|s|+εm), even when the selected
representatives all lie well below it. -/
private theorem score_support (g : Blocks n m k) (B : ℕ)
    (h : ∀ i, SupportedAt (fun z => v z i) w) (s : Finset (Fin m)) :
    SupportedAt (fun z => g.score B (v z) s) w := by
  have hm := g.count
  have he := fraction_pos B
  have hd := mass_pos hm he s
  have first := (g.peak_support h).scale
    (by positivity : 0 ≤ fraction B * m / mass (fraction B) s)
  have second := (SupportedAt.sum (f := fun i z => v z (g.rep i)) (s := s)
    (fun i _ => h _)).scale (by positivity : 0 ≤ 1 / mass (fraction B) s)
  refine ((first.add second).add (SupportedAt.const
    ((B:ℝ)+4+Real.log (mass (fraction B) s / m)) w)).congr ?_
  filter_upwards with z
  unfold score gain deficit
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp
  unfold mass
  ring

private theorem closed
    (ht : ∀ i, ContinuousAt (fun z => g.deficit (v z) i) w)
    (hr : ∀ i j, ContinuousAt (fun z => g.wallValue (r z) i j) w) (s : Finset (Fin m))
    (bad : ¬ g.eligible (v w) (r w) s) : ∀ᶠ z in 𝓝 w, ¬ g.eligible (v z) (r z) s := by
  unfold eligible at bad
  push Not at bad
  obtain ⟨i,hi,fail⟩ := bad
  by_cases near : g.deficit (v w) i ≤ 8
  · obtain ⟨j,hj⟩ := fail near
    filter_upwards [(hr i j).eventually (gt_mem_nhds hj)] with z hz ok
    exact hz.not_ge ((ok i hi).2 j)
  filter_upwards [(ht i).eventually (lt_mem_nhds (lt_of_not_ge near))] with z hz ok
  exact hz.not_ge (ok i hi).1

theorem Valid.supported (ok : g.Valid B (v w) (r w))
    (h : ∀ i, SupportedAt (fun z => v z i) w)
    (hr : ∀ i j, ContinuousAt (fun z => g.wallValue (r z) i j) w) :
    SupportedAt (fun z => g.value B (v z) (r z)) w := by
  have ht (i) : ContinuousAt (fun z => g.deficit (v z) i) w :=
    (g.peak_support h).continuous.sub (h _).continuous
  refine envelope.supported (allow := fun z => g.eligible (v z) (r z))
    (score := fun z => g.score B (v z)) (g.baseline_support B h) (g.score_support B h)
    (closed ht hr) ?_
  intro s allow better win
  have strict := ok.strict allow better win
  unfold eligible
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i ∈ s
  · obtain ⟨lo,good⟩ := strict i hi
    have signs : ∀ᶠ z in 𝓝 w, ∀ j, 0 ≤ g.wallValue (r z) i j :=
      eventually_all.mpr fun j =>
        ((hr i j).eventually (lt_mem_nhds (good j))).mono fun _ e => e.le
    filter_upwards [(ht i).eventually (gt_mem_nhds lo),signs] with z hz hs using
      fun _ => ⟨hz.le,hs⟩
  exact Eventually.of_forall fun _ e => (hi e).elim

end
end Max.Hypotheses.PolyMax.Annulus.Survival.Blocks
