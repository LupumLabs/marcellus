import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcContact

/-! # Two linear tests suffice on a nonconstant parametrized curve

If the polar constraint has a nonisolated zero, the height derivative
has an isolated zero. Otherwise analyticity makes that derivative vanish
on an interval, so the accumulating contacts belong to one fixed-charge
fiber. Isolation and local separation of parameters rule this out.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcDichotomy

open Electrostatics Challenge Folds Prepared Filter Topology Set Curve

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {v : Space} {t : ℝ} {H G c : ℝ → ℝ} {w : ℝ → Space} {Y : ℝ → Space}

theorem constant (h : ∀ᶠ y in 𝓝 t, HasDerivAt H 0 y) :
    ∀ᶠ y in 𝓝 t, H y = H t := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  have der : ∀ y ∈ Metric.ball t r, HasDerivAt H 0 y := fun _ hy => sub hy
  filter_upwards [Metric.ball_mem_nhds t pos] with y hy
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
    (fun z hz => (der z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (der z hz).deriv) hy (Metric.mem_ball_self pos)

theorem either (crit : Critical (line p q i (H t)) (w t) v)
    (fold : Fold (line p q i) (H t) (w t) v)
    (dw : DifferentiableAt ℝ w t) (sep : ∀ᶠ y in 𝓝[≠] t, w y ≠ w t)
    (der : ∀ᶠ y in 𝓝 t, HasDerivAt H (c y * G y) y) (nz : c t ≠ 0)
    (an : AnalyticAt ℝ G t)
    (polar : ∀ᶠ y in 𝓝 t, Y y = 0 ↔ force (line p q i) (H y,w y) = 0) :
    Single (fun y => Y y = 0) t ∨ Single (fun y => G y = 0) t := by
  have zero : Y t = 0 := polar.self_of_nhds.mpr crit.root.2
  by_cases done : ∀ᶠ y in 𝓝[≠] t, Y y ≠ 0
  · exact Or.inl ⟨zero,done⟩
  have hit : ∃ᶠ y in 𝓝[≠] t, force (line p q i) (H y,w y) = 0 := by
    have m : ∃ᶠ y in 𝓝[≠] t, Y y = 0 := done
    exact (m.and_eventually (polar.filter_mono nhdsWithin_le_nhds)).mono
      fun _ h => h.2.mp h.1
  obtain ⟨_,_,chart⟩ := FoldHeight.chart crit fold
  have stat := ArcContact.stationary chart der.self_of_nhds.differentiableAt dw hit
  rw [der.self_of_nhds.deriv] at stat
  refine Or.inr ⟨(mul_eq_zero.mp stat).resolve_left nz,
    an.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_⟩
  intro flat
  have fixed := constant (t := t) (H := H) ((der.and flat).mono fun y e => by
    simpa only [e.2,mul_zero] using e.1)
  have iso := dw.continuousAt.eventually (ArcContact.isolated crit fold)
  obtain ⟨y,h,ne,e,inv⟩ := (hit.and_eventually
    (sep.and ((fixed.and iso).filter_mono nhdsWithin_le_nhds))).exists
  rw [e] at h
  exact ne (inv h)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcDichotomy
