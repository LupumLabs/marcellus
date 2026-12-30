import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A maximum principle for components of a homogeneous gradient

The derivative of the trace is the Laplacian of each component. A small
Gaussian centered just off a local maximum would give a nearby maximum
with strictly positive Laplacian, unless the component is locally constant.
-/

namespace Max.Hypotheses.PolyMax.Phase

open Filter Topology Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem second_nonpos {f d : ℝ → ℝ} {q : ℝ}
    (h : IsLocalMax f 0) (hd : ∀ t, HasDerivAt f (d t) t) (hd₂ : HasDerivAt d q 0) :
    q ≤ 0 := by
  have eq : deriv f = d := funext fun t => (hd t).deriv
  have e : deriv (deriv f) 0 = q := by rw [eq, hd₂.deriv]
  by_contra! pos
  have mn := isLocalMin_of_deriv_deriv_pos (e.symm ▸ pos : 0 < deriv (deriv f) 0)
    h.deriv_eq_zero (hd 0).continuousAt
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [h, mn] with y hy hy'
    exact le_antisymm hy hy'
  have z := he.deriv.deriv_eq
  rw [e] at z
  exact pos.ne' (by simpa using z)

private def line (x u : Space) (t : ℝ) := x + t • u

private theorem dline (x u : Space) (t : ℝ) : HasDerivAt (line x u) u t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const u).const_add x

private def bump (y : Space) (a c : ℝ) (x : Space) :=
  c * Real.exp (-a * ‖x-y‖^2)

private theorem bump_second (x y u : Space) (a c : ℝ) (hu : ‖u‖ = 1) :
    ∃ d : ℝ → ℝ, (∀ t, HasDerivAt (bump y a c ∘ line x u) (d t) t) ∧
      HasDerivAt d (bump y a c x * (4*a^2*⟪x-y,u⟫^2 - 2*a)) 0 := by
  let g := bump y a c ∘ line x u
  let m (t : ℝ) := -a * (2 * ⟪line x u t - y,u⟫)
  have dg (t : ℝ) : HasDerivAt g (g t * m t) t := by
    simpa only [g, bump, Function.comp_apply, m, mul_assoc] using!
      ((((dline x u t).sub_const y).norm_sq.const_mul (-a)).exp.const_mul c)
  have dm : HasDerivAt m (-a * (2 * 1)) 0 := by
    simpa only [m, inner_zero_right, zero_add, real_inner_self_eq_norm_sq, hu, one_pow] using
      (((((dline x u 0).sub_const y).inner ℝ (hasDerivAt_const 0 u))).const_mul 2).const_mul (-a)
  refine ⟨fun t => g t * m t, dg, ?_⟩
  convert! (dg 0).mul dm using 1
  simp only [g, Function.comp_apply, line, zero_smul, add_zero, m]
  ring

variable {H : Space → Space}

private def diag (H : Space → Space) (x w u : Space) : ℝ :=
  ⟪u,fderiv ℝ (fderiv ℝ H) x w u⟫

private theorem line_second (an : ∀ x, AnalyticAt ℝ H x)
    (symm : ∀ x u v, ⟪fderiv ℝ H x u,v⟫ = ⟪u,fderiv ℝ H x v⟫) (x w u : Space) :
    ∃ d : ℝ → ℝ, (∀ t, HasDerivAt (fun s => ⟪w,H (line x u s)⟫) (d t) t) ∧
      HasDerivAt d (diag H x w u) 0 := by
  refine ⟨fun t => ⟪u,fderiv ℝ H (line x u t) w⟫, fun t => ?_, ?_⟩
  · have h := (an _).differentiableAt.hasFDerivAt.comp_hasDerivAt t (dline x u t)
    simpa only [Function.comp_apply, inner_zero_left, add_zero, ← symm, real_inner_comm w]
      using (hasDerivAt_const t w).inner ℝ h
  · have h := (an _).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (dline x u 0)
    simpa only [diag, Function.comp_apply, line, zero_smul, add_zero, map_zero, inner_zero_left,
      (an x).contDiffAt.isSymmSndFDerivAt_of_omega.eq u w] using
        (hasDerivAt_const 0 u).inner ℝ (h.clm_apply (hasDerivAt_const 0 w))

private theorem sum_diag (an : ∀ x, AnalyticAt ℝ H x)
    (tr : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ H x).toLinearMap = 0)
    (x w : Space) : ∑ i, diag H x w (basis i) = 0 := by
  let g (i : Fin 3) (s : ℝ) := ⟪basis i, fderiv ℝ H (line x w s) (basis i)⟫
  have d (i) : HasDerivAt (g i) (diag H x w (basis i)) 0 := by
    have h := (an _).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (dline x w 0)
    simpa only [g, diag, Function.comp_apply, line, zero_smul, add_zero, map_zero, inner_zero_left]
      using (hasDerivAt_const 0 (basis i)).inner ℝ (h.clm_apply (hasDerivAt_const 0 (basis i)))
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)
  have e : (fun s => ∑ i, g i s) = fun _ => 0 := by
    funext s
    simpa only [LinearMap.trace_eq_sum_inner _ basis, ContinuousLinearMap.coe_coe]
      using tr (line x w s)
  rw [e] at h
  exact h.unique (hasDerivAt_const 0 0)

private theorem max_close (an : ∀ x, AnalyticAt ℝ H x)
    (symm : ∀ x u v, ⟪fderiv ℝ H x u,v⟫ = ⟪u,fderiv ℝ H x v⟫)
    (tr : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ H x).toLinearMap = 0)
    (x w y : Space) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hm : IsLocalMax (fun z => ⟪w,H z⟫ + bump y a c z) x) :
    2 * a * ‖x-y‖^2 ≤ 3 := by
  have test (i) : diag H x w (basis i) +
      bump y a c x * (4*a^2*⟪x-y,basis i⟫^2 - 2*a) ≤ 0 := by
    obtain ⟨d,hd,hd'⟩ := line_second an symm x w (basis i)
    obtain ⟨g,hg,hg'⟩ := bump_second x y (basis i) a c (basis.orthonormal.1 i)
    have eq : line x (basis i) 0 = x := by simp [line]
    exact second_nonpos ((eq.symm ▸ hm :
      IsLocalMax (fun z => ⟪w,H z⟫ + bump y a c z) (line x (basis i) 0)).comp_continuous
      (dline _ _ _).continuousAt) (fun t => (hd t).add (hg t)) (hd'.add hg')
  have bound := Finset.sum_nonpos (s := Finset.univ) fun i _ => test i
  rw [Finset.sum_add_distrib, sum_diag an tr, zero_add, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, basis.sum_sq_inner_left] at bound
  have pos : 0 < bump y a c x := mul_pos hc (Real.exp_pos _)
  have b := nonpos_of_mul_nonpos_right bound pos
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at b
  apply le_of_mul_le_mul_left _ ha
  linarith only [b]

/-- Each scalar component of the field satisfies the strong maximum principle. -/
theorem eq_zero_of_localMax (an : ∀ x, AnalyticAt ℝ H x)
    (symm : ∀ x u v, ⟪fderiv ℝ H x u,v⟫ = ⟪u,fderiv ℝ H x v⟫)
    (tr : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ H x).toLinearMap = 0)
    (w x : Space) (hx : ⟪w,H x⟫ = 0) (hm : ∀ᶠ z in 𝓝 x, ⟪w,H z⟫ ≤ 0) :
    ∀ z, ⟪w,H z⟫ = 0 := by
  let f (z) := ⟪w,H z⟫
  have hf (z) : AnalyticAt ℝ f z := ((innerSL ℝ w).analyticAt _).comp (an z)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  suffices f =ᶠ[𝓝 x] fun _ => 0 by
    have af : AnalyticOnNhd ℝ f Set.univ := fun z _ => hf z
    exact fun z => af.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ x) this (Set.mem_univ z)
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r/2 by positivity)] with y hy
  change dist y x < r/2 at hy
  have nonpos (z : Space) (hz : z ∈ closedBall y (r/2)) : f z ≤ 0 :=
    sub (Metric.closedBall_subset_closedBall' (by linarith : r/2 + dist y x ≤ r) hz)
  by_contra ne
  have neg := (nonpos y (Metric.mem_closedBall_self (by positivity))).lt_of_ne ne
  let c := -f y/2
  have hc : 0 < c := by unfold c; linarith
  obtain ⟨δ,hδ,hne⟩ := Metric.mem_nhds_iff.mp
    (cf.continuousAt.eventually (gt_mem_nhds (show f y < -c by unfold c; linarith)))
  let a := 2/δ^2
  have ha : 0 < a := by unfold a; positivity
  let g (z : Space) := f z + bump y a c z
  have cg : Continuous g := by unfold g bump; fun_prop
  have hxy : x ∈ closedBall y (r/2) := by rw [mem_closedBall, dist_comm]; exact hy.le
  obtain ⟨z,hz,best⟩ := (isCompact_closedBall y (r/2)).exists_isMaxOn ⟨x,hxy⟩ cg.continuousOn
  have cmp : 0 < bump y a c x ∧ bump y a c x ≤ f z + bump y a c z := by
    refine ⟨mul_pos hc (Real.exp_pos _), ?_⟩
    have h : f x = 0 := hx
    have e : g x ≤ g z := best hxy
    rw [show g x = bump y a c x by simp [g,h]] at e
    exact e
  have closer : dist z y ≤ dist x y := by
    have lt : bump y a c x ≤ bump y a c z := cmp.2.trans (add_le_of_nonpos_left (nonpos z hz))
    have le := Real.exp_le_exp.mp (le_of_mul_le_mul_left lt hc)
    rw [dist_eq_norm, dist_eq_norm]
    have h : ‖z-y‖^2 ≤ ‖x-y‖^2 := le_of_mul_le_mul_left (by linarith) ha
    have h' : ‖z-y‖ ≤ ‖x-y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    exact h'
  have loc := best.isLocalMax (Metric.closedBall_mem_nhds_of_mem (closer.trans_lt
    (by rw [dist_comm]; exact hy)))
  have bound := max_close an symm tr z w y ha hc loc
  have close : z ∈ ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    unfold a at bound
    field_simp at bound
    nlinarith [sq_nonneg ‖z-y‖]
  have hsmall : f z < -c := hne close
  have hb : bump y a c z ≤ c := mul_le_of_le_one_right hc.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
  linarith only [hsmall,hb,cmp.1,cmp.2]

end
end Max.Hypotheses.PolyMax.Phase
