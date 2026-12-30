import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # A Taylor expansion with a moving transverse coordinate

Taylor's formula on each horizontal segment samples the highest
derivative at an intermediate point. Any such choices tend to
the origin as the two coordinates tend to zero.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

open Set

variable {F : ℝ × ℝ → ℝ}

private theorem slice {x y : ℝ} (h : AnalyticAt ℝ F (x,y)) :
    AnalyticAt ℝ (fun t => F (t,y)) x := by
  have an : AnalyticAt ℝ (fun t : ℝ => (t,y)) x := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (f := fun t : ℝ => (t,y)) (x := x) h an

private theorem iterate_slice {x y : ℝ} (h : AnalyticAt ℝ F (x,y)) (i : ℕ) :
    iteratedDeriv i (fun t => F (t,y)) x = (dx^[i]) F (x,y) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,Function.iterate_succ_apply']
    have ne : iteratedDeriv i (fun t => F (t,y)) =ᶠ[𝓝 x] fun t => (dx^[i]) F (t,y) := by
      filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        h.eventually_analyticAt] with t ht using ih ht
    have curve : HasDerivAt (fun t => (t,y)) (1,0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact ne.deriv_eq.trans
      ((analytic_iterate_dx h i).differentiableAt.hasFDerivAt.comp_hasDerivAt x curve).deriv

private theorem bound {x t : ℝ} (ht : t ∈ uIcc 0 x) : |t| ≤ |x| := by
  rcases mem_uIcc.mp ht with h | h
  · rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]
    exact h.2
  rw [abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2),neg_le_neg_iff]
  exact h.1

private theorem taylor_aux {x y : ℝ} (h : ∀ t ∈ uIcc 0 x, AnalyticAt ℝ F (t,y)) (d : ℕ) :
    ∃ ξ : ℝ, |ξ| ≤ |x| ∧
      F (x,y) = (∑ i ∈ Finset.range d, coef F i y * x^i) +
        ((dx^[d]) F (ξ,y) / d.factorial) * x^d := by
  cases d with
  | zero => exact ⟨x,le_rfl,by simp⟩
  | succ d =>
    by_cases hx : 0 = x
    · subst x
      exact ⟨0,le_rfl,by simp [Finset.sum_range_succ',coef]⟩
    let g : ℝ → ℝ := fun t => F (t,y)
    have smooth : ContDiffOn ℝ (d+1) g (uIcc 0 x) :=
      fun t ht => (slice (h t ht)).contDiffAt.contDiffWithinAt
    obtain ⟨ξ,hξ,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx smooth
    have closed : ξ ∈ uIcc 0 x := ⟨hξ.1.le,hξ.2.le⟩
    have hu : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_Icc (by grind)
    have poly : taylorWithinEval g d (uIcc 0 x) 0 x =
        ∑ i ∈ Finset.range (d+1), coef F i y * x^i := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 := h 0 left_mem_uIcc
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (slice h0).contDiffAt left_mem_uIcc,
        iterate_slice h0,smul_eq_mul,sub_zero,coef]
      ring
    refine ⟨ξ,bound closed,?_⟩
    rw [poly,sub_zero,iterate_slice (h ξ closed)] at eq
    rw [← sub_eq_iff_eq_add',eq]
    ring

/-- The remainder coefficient tends to the next Taylor coefficient
even if the transverse coordinate varies arbitrarily. -/
theorem expansion (h : AnalyticAt ℝ F 0) (d : ℕ) :
    ∃ R : ℝ × ℝ → ℝ, Tendsto R (𝓝 0) (𝓝 (coef F d 0)) ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), F z = (∑ i ∈ Finset.range d, coef F i z.2 * z.1^i) +
        R z * z.1^d := by
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  have near (z : ℝ × ℝ) (hz : z ∈ Metric.ball (0 : ℝ × ℝ) ε) :
      ∀ t ∈ uIcc 0 z.1, AnalyticAt ℝ F (t,z.2) := by
    intro t ht
    apply sub
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def] at hz ⊢
    exact lt_of_le_of_lt (max_le_max (show ‖t‖ ≤ ‖z.1‖ from bound ht) le_rfl) hz
  choose! ξ hξ eq using fun z hz => taylor_aux (near z hz) d
  have large := Metric.ball_mem_nhds (0 : ℝ × ℝ) pos
  have lim : Tendsto ξ (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun z : ℝ × ℝ => |z.1|)
    · filter_upwards [large] with z hz using hξ z hz
    simpa using! (continuous_fst.tendsto (0 : ℝ × ℝ)).abs
  have arg : Tendsto (fun z : ℝ × ℝ => (ξ z,z.2)) (𝓝 0) (𝓝 0) :=
    lim.prodMk_nhds (continuous_snd.tendsto 0)
  exact ⟨_,(((analytic_iterate_dx h d).continuousAt.tendsto.comp arg).div_const
    (d.factorial : ℝ)),Eventually.mono large eq⟩

end
end Max.Hypotheses.PolyMax.Germ
