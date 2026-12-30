import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Short ascending rays

A common step works for a compact family of directions. A positive slope
suffices, as does positive second derivative if the initial slope is
nonnegative. The second case allows the starting point to move to either
side of a critical point.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain.Local

open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {D K : Set Space} {f : Space → ℝ} {x v : Space} {r : ℝ}

/-- The directional second derivative at a point. -/
def curvature (f : Space → ℝ) (x v : Space) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x v v

private theorem ascent (sm : ∀ t ∈ Icc 0 r, ContDiffAt ℝ 2 f (x + t • v))
    (pos : (∀ t ∈ Icc 0 r, 0 < fderiv ℝ f (x + t • v) v) ∨
      (∀ t ∈ Icc 0 r, 0 < curvature f (x + t • v) v))
    (slope : 0 ≤ fderiv ℝ f x v) :
    ∀ t ∈ Ioc 0 r, f x < f (x + t • v) := by
  let g (t : ℝ) := x + t • v
  let d (t : ℝ) := fderiv ℝ f (g t) v
  have dg (s : ℝ) : HasDerivAt g v s := by
    simpa [g] using ((hasDerivAt_id' s).smul_const v).const_add x
  have der (s) (hs : s ∈ Icc 0 r) : HasDerivAt (f ∘ g) (d s) s :=
    ((sm s hs).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := g) s (dg s)
  have inc : StrictMonoOn (f ∘ g) (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun s hs => (der s hs).continuousAt.continuousWithinAt)
    intro t ht
    rw [(der t (interior_subset ht)).deriv]
    rcases pos with up | convex
    · exact up t (interior_subset ht)
    have dd (s) (hs : s ∈ Icc 0 r) : HasDerivAt d (curvature f (g s) v) s := by
      have h := ((sm s hs).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
      simpa only [curvature,d,Function.comp_apply,map_zero,add_zero] using
        (h.hasFDerivAt.comp_hasDerivAt (f := g) s (dg s)).clm_apply (hasDerivAt_const s v)
    have increase : StrictMonoOn d (Icc 0 r) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ..)
        (fun s hs => (dd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [(dd s (interior_subset hs)).deriv]
      exact convex s (interior_subset hs)
    rw [interior_Icc] at ht
    have initial : 0 ≤ d 0 := by simpa [d,g] using slope
    exact initial.trans_lt (increase (left_mem_Icc.mpr (ht.1.trans ht.2).le)
      (Ioo_subset_Icc_self ht) ht.1)
  intro t ht
  simpa [g] using inc (left_mem_Icc.mpr (ht.1.le.trans ht.2)) (Ioc_subset_Icc_self ht) ht.1

private theorem uniform {P : Space → Space → Prop} (compact : IsCompact K)
    (openAt : ∀ v ∈ K, ∀ᶠ z : Space × Space in 𝓝 (x,v), P z.1 z.2) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∀ v ∈ K, ∀ t ∈ Icc (0 : ℝ) r, P (y + t • v) v := by
  have h : ∀ᶠ z : Space × ℝ in 𝓝 (x,0), ∀ v ∈ K, P (z.1 + z.2 • v) v := by
    refine compact.eventually_forall_of_forall_eventually fun v hv => ?_
    have cont : Continuous (fun p : (Space × ℝ) × Space => (p.1.1 + p.1.2 • p.2,p.2)) := by
      fun_prop
    exact (show Tendsto _ (𝓝 ((x,(0 : ℝ)),v)) (𝓝 (x,v)) from by
      simpa using cont.tendsto ((x,0),v)).eventually (openAt v hv)
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨U,hU,I,hI,H⟩ := h
  obtain ⟨l,u,lo,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  obtain ⟨r,hr,lt⟩ := exists_between lo.2
  refine ⟨r,hr,hU.mono fun y hy v hv t ht => H hy ?_ v hv⟩
  exact sub ⟨lo.1.trans_le ht.1,ht.2.trans_lt lt⟩

def Rays (D K : Set Space) (f : Space → ℝ) (x : Space) (r : ℝ) : Prop :=
  0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ v ∈ K,
    (∀ t ∈ Icc 0 r, y + t • v ∈ D ∧ ContinuousAt f (y + t • v)) ∧
    (0 ≤ fderiv ℝ f y v → ∀ t ∈ Ioc 0 r, f y < f (y + t • v))

/-- All starts sufficiently near the base point share a step size. -/
theorem rays (dom : D ∈ 𝓝 x) (sm : ContDiffAt ℝ 2 f x) (compact : IsCompact K)
    (pos : (∀ v ∈ K, 0 < fderiv ℝ f x v) ∨ (∀ v ∈ K, 0 < curvature f x v)) :
    ∃ r, Rays D K f x r := by
  have aux (P : Space → Space → Prop)
      (hp : ∀ v ∈ K, ∀ᶠ z : Space × Space in 𝓝 (x,v), P z.1 z.2)
      (goal : ∀ (y v : Space) (r : ℝ), (∀ t ∈ Icc 0 r, P (y + t • v) v) →
        (∀ t ∈ Icc 0 r, 0 < fderiv ℝ f (y + t • v) v) ∨
          (∀ t ∈ Icc 0 r, 0 < curvature f (y + t • v) v)) :
      ∃ r, Rays D K f x r := by
    obtain ⟨r,hr,h⟩ := uniform (P := fun y v => y ∈ D ∧ ContDiffAt ℝ 2 f y ∧ P y v)
      (x := x) compact fun v hv =>
        (continuousAt_fst.eventually (eventually_mem_set.mpr dom)).and
          ((continuousAt_fst.eventually (sm.eventually (by decide))).and (hp v hv))
    refine ⟨r,hr,h.mono fun y hy v hv => ?_⟩
    have point := hy v hv
    exact ⟨fun t ht => ⟨(point t ht).1,(point t ht).2.1.continuousAt⟩,
      ascent (fun t ht => (point t ht).2.1) (goal y v r (fun t ht => (point t ht).2.2))⟩
  rcases pos with slope | second
  · refine aux (fun y v => 0 < fderiv ℝ f y v) ?_ (fun _ _ _ h => Or.inl h)
    intro v hv
    have hc : ContinuousAt (fun z : Space × Space => fderiv ℝ f z.1 z.2) (x,v) :=
      ((sm.continuousAt_fderiv (by decide)).comp_of_eq continuousAt_fst rfl).clm_apply
        continuousAt_snd
    exact hc.eventually (lt_mem_nhds (slope v hv))
  refine aux (fun y v => 0 < curvature f y v) ?_ (fun _ _ _ h => Or.inr h)
  intro v hv
  have H := (sm.fderiv_right (m := 1) (by decide)).continuousAt_fderiv (by decide)
  have hc : ContinuousAt (fun z : Space × Space => curvature f z.1 z.2) (x,v) :=
    ((H.comp_of_eq continuousAt_fst rfl).clm_apply continuousAt_snd).clm_apply continuousAt_snd
  exact hc.eventually (lt_mem_nhds (second v hv))

end
end Max.Hypotheses.PolyMax.Challenge.Mountain.Local
