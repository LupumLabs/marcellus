import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-! # Cut and paste for graph functionals

For real functions `f`, `g` and their pointwise `min` and `max`: at every point where both are
differentiable, outside a countable set, the pair of (value, derivative) of `min` and `max` is
the pair of `f` and `g`, in order when `f ≤ g` there and swapped otherwise (`paste_pointwise`,
`paste_exceptional_countable`). The exceptional points are the crossings: `f = g` with
different derivatives; each is isolated in `{f = g}`.

Hence for every integrand `F s y w`, with no regularity asked of `F`,
`F(min) + F(max) = F(f) + F(g)` almost everywhere where both are differentiable (`paste_ae`).
-/

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

/-- Equal values and equal derivatives pass to the pointwise minimum. -/
theorem hasDerivAt_min_of_eq {f g : ℝ → ℝ} {c s : ℝ} (hf : HasDerivAt f c s)
    (hg : HasDerivAt g c s) (h : f s = g s) : HasDerivAt (fun t => min (f t) (g t)) c s := by
  rw [hasDerivAt_iff_isLittleO] at hf hg ⊢
  have hsum := hf.norm_left.add hg.norm_left
  refine (isBigO_of_le _ fun t => ?_).trans_isLittleO hsum
  have e : min (f t) (g t) - min (f s) (g s) - (t - s) • c =
      min (f t - f s - (t - s) • c) (g t - g s - (t - s) • c) := by
    rw [← h, min_self, ← min_sub_sub_right, ← min_sub_sub_right, h]
  rw [e]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (f t - f s - (t - s) • c))
    (abs_nonneg (g t - g s - (t - s) • c)))]
  rcases min_choice (f t - f s - (t - s) • c) (g t - g s - (t - s) • c) with h1 | h1 <;>
    rw [h1] <;> linarith [abs_nonneg (f t - f s - (t - s) • c),
      abs_nonneg (g t - g s - (t - s) • c)]

/-- Equal values and equal derivatives pass to the pointwise maximum. -/
theorem hasDerivAt_max_of_eq {f g : ℝ → ℝ} {c s : ℝ} (hf : HasDerivAt f c s)
    (hg : HasDerivAt g c s) (h : f s = g s) : HasDerivAt (fun t => max (f t) (g t)) c s := by
  have hm := hasDerivAt_min_of_eq hf hg h
  have := (hf.add hg).sub hm
  rw [add_sub_cancel_right] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith [min_add_max (f t) (g t)]

/-- **Pointwise cut and paste.** Where both functions are differentiable and the point is not a
crossing, `min` and `max` are differentiable with the derivatives of `f` and `g`: in order if
`f s ≤ g s`, swapped otherwise. -/
theorem paste_pointwise {f g : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) (hcross : f s = g s → deriv f s = deriv g s) :
    (f s ≤ g s → HasDerivAt (fun t => min (f t) (g t)) (deriv f s) s ∧
      HasDerivAt (fun t => max (f t) (g t)) (deriv g s) s) ∧
    (g s < f s → HasDerivAt (fun t => min (f t) (g t)) (deriv g s) s ∧
      HasDerivAt (fun t => max (f t) (g t)) (deriv f s) s) := by
  constructor
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · have ev := hf.continuousAt.eventually_lt hg.continuousAt hlt
      exact ⟨hf.hasDerivAt.congr_of_eventuallyEq (ev.mono fun t ht => min_eq_left ht.le),
        hg.hasDerivAt.congr_of_eventuallyEq (ev.mono fun t ht => max_eq_right ht.le)⟩
    · have hg' : HasDerivAt g (deriv f s) s := by
        rw [hcross heq]
        exact hg.hasDerivAt
      exact ⟨hasDerivAt_min_of_eq hf.hasDerivAt hg' heq,
        (hcross heq) ▸ hasDerivAt_max_of_eq hf.hasDerivAt hg' heq⟩
  · intro hlt
    have ev := hg.continuousAt.eventually_lt hf.continuousAt hlt
    exact ⟨hg.hasDerivAt.congr_of_eventuallyEq (ev.mono fun t ht => min_eq_right ht.le),
      hf.hasDerivAt.congr_of_eventuallyEq (ev.mono fun t ht => max_eq_left ht.le)⟩

/-- Crossings, points with `f = g` and different derivatives, form a countable set. -/
theorem paste_exceptional_countable (f g : ℝ → ℝ) :
    {s | DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ g s ∧ f s = g s ∧
      deriv f s ≠ deriv g s}.Countable := by
  refine (countable_setOf_isolated_right_within (s := {s | f s = g s})).mono ?_
  rintro s ⟨hf, hg, heq, hne⟩
  refine ⟨heq, ?_⟩
  have hd : HasDerivAt (fun t => f t - g t) (deriv f s - deriv g s) s :=
    hf.hasDerivAt.sub hg.hasDerivAt
  have ev := hd.eventually_ne (c := 0) (sub_ne_zero.2 hne)
  have hle : 𝓝[{s | f s = g s} ∩ Ioi s] s ≤ 𝓝[≠] s :=
    nhdsWithin_mono _ fun t ht => ne_of_gt ht.2
  have ev' : ∀ᶠ t in 𝓝[{s | f s = g s} ∩ Ioi s] s, False := by
    filter_upwards [hle ev, self_mem_nhdsWithin] with t ht hmem
    exact ht (sub_eq_zero.2 hmem.1)
  exact Filter.eventually_false_iff_eq_bot.1 ev'

/-- **Cut and paste, almost everywhere.** At almost every point where `f` and `g` are both
differentiable, `min` and `max` are differentiable and carry the values and derivatives of `f`
and `g`: in order where `f ≤ g`, swapped elsewhere. -/
theorem paste_ae_cases (f g : ℝ → ℝ) :
    ∀ᵐ s, DifferentiableAt ℝ f s → DifferentiableAt ℝ g s →
      (f s ≤ g s ∧ HasDerivAt (fun t => min (f t) (g t)) (deriv f s) s ∧
        HasDerivAt (fun t => max (f t) (g t)) (deriv g s) s) ∨
      (g s < f s ∧ HasDerivAt (fun t => min (f t) (g t)) (deriv g s) s ∧
        HasDerivAt (fun t => max (f t) (g t)) (deriv f s) s) := by
  have hnull := (paste_exceptional_countable f g).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with s hs hf hg
  have hcross : f s = g s → deriv f s = deriv g s := fun heq => by
    by_contra hne
    exact hs ⟨hf, hg, heq, hne⟩
  obtain ⟨h1, h2⟩ := paste_pointwise hf hg hcross
  rcases le_or_gt (f s) (g s) with hle | hlt
  · exact Or.inl ⟨hle, h1 hle⟩
  · exact Or.inr ⟨hlt, h2 hlt⟩

/-- For any integrand `F`, with no regularity asked of it, at almost every point where `f` and
`g` are both differentiable,
`F s (min) (min)' + F s (max) (max)' = F s f f' + F s g g'`. -/
theorem paste_ae (F : ℝ → ℝ → ℝ → ℝ) (f g : ℝ → ℝ) :
    ∀ᵐ s, DifferentiableAt ℝ f s → DifferentiableAt ℝ g s →
      F s (min (f s) (g s)) (deriv (fun t => min (f t) (g t)) s) +
        F s (max (f s) (g s)) (deriv (fun t => max (f t) (g t)) s) =
      F s (f s) (deriv f s) + F s (g s) (deriv g s) := by
  filter_upwards [paste_ae_cases f g] with s hs hf hg
  rcases hs hf hg with ⟨hle, e1, e2⟩ | ⟨hlt, e1, e2⟩
  · rw [e1.deriv, e2.deriv, min_eq_left hle, max_eq_right hle]
  · rw [e1.deriv, e2.deriv, min_eq_right hlt.le, max_eq_left hlt.le, add_comm]

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
