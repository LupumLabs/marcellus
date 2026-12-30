import Max.Hypotheses.PolyMax.Spatial.Extension
import Max.Hypotheses.Electrostatics.SphereSampling
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Strict positivity and signed quadrature inside a sphere

At an interior minimum every sufficiently small translated grid has
the same value at all its nodes. Unisolvency extends the equality to
each small sphere, then analyticity to the whole space. Testing squares
therefore counts even the nodes of one sign alone.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Electrostatics SpherePolynomial Finset NormedSpace Filter Topology

set_option autoImplicit false

variable {d : ℕ} {f g : Space → ℝ}

private theorem transform (hf : f ∈ space Space d) (x : Space) (t : ℝ) :
    (fun y => f (t • y + x)) ∈ space Space d := by
  refine Submodule.pow_induction_on_left' (affine Space)
    (C := fun k g _ => (fun y => g (t • y + x)) ∈ space Space k) ?_ ?_ ?_ hf
  · exact fun r => const_mem r
  · exact fun _ _ _ _ _ a b => Submodule.add_mem _ a b
  · intro u hu i v _ hv
    obtain ⟨c, l, hl⟩ := mem_affine.mp hu
    have hm : (fun y => u (t • y + x)) ∈ space Space 1 := by
      rw [space_one]
      refine mem_affine.mpr ⟨c + l x, t • l, fun y => ?_⟩
      simp [hl]
      ring
    exact mono (by omega : 1 + i ≤ i.succ) (mul_mem hm hv)

private theorem analytic (hg : g ∈ space Space d) : AnalyticOnNhd ℝ g Set.univ := by
  intro x _
  refine Submodule.pow_induction_on_left' (affine Space)
    (C := fun _ h _ => AnalyticAt ℝ h x) ?_ ?_ ?_ hg
  · exact fun _ => analyticAt_const
  · exact fun _ _ _ _ _ a b => a.add b
  · intro u hu _ _ _ hv
    obtain ⟨c, l, hl⟩ := mem_affine.mp hu
    rw [show u = _ from funext hl]
    exact (analyticAt_const.add (l.toContinuousLinearMap.analyticAt x)).mul hv

private theorem minimum (hg : g ∈ extensions d) {x : Space} (h : IsLocalMin g x) :
    g = fun _ => g x := by
  obtain ⟨n, p, hp, grid, w, pos, _, rule⟩ := exists_mean_grid d
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp h
  apply (analytic hg.1).eq_of_eventuallyEq analyticOnNhd_const (z₀ := x)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  by_cases he : y = x
  · exact congrArg g he
  let t := ‖y - x‖
  let F (v : Space) := g (t • v + x) - g x
  have mem : F ∈ space Space d := (space Space d).sub_mem
    (transform hg.1 x t) (const_mem (g x))
  have mean := hg.2 n _ w _ (rule.affine t x)
  have eq : ∑ i, w i * F (p i) = 0 := by
    simp only [F, mul_sub, sum_sub_distrib, ← sum_mul, mean, smul_zero, zero_add, sub_self]
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ w i * F (p i) := by
    apply mul_nonneg (pos i).le
    apply sub_nonneg.mpr
    apply sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, hp, mul_one,
      Real.norm_of_nonneg (show 0 ≤ t from norm_nonneg _)]
    simpa only [t, ← dist_eq_norm] using Metric.mem_ball.mp hy
  have hz (i) : F (p i) = 0 :=
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nonneg).mp eq i (mem_univ _))).resolve_left
      (pos i).ne'
  have z := grid F mem hz _ (norm_normalize (sub_ne_zero.mpr he))
  simpa only [F, t, norm_smul_normalize, sub_add_cancel, sub_eq_zero] using z

theorem strict_inside (hg : g ∈ extensions d)
    (boundary : ∀ x, ‖x‖ = 1 → 0 ≤ g x) (active : ∃ x, ‖x‖ = 1 ∧ 0 < g x)
    {a : Space} (ha : ‖a‖ < 1) : 0 < g a := by
  by_contra! hn
  by_cases neg : ∃ x : Space, ‖x‖ ≤ 1 ∧ g x < 0
  · obtain ⟨x, hx, gx⟩ := neg
    have mem : x ∈ Metric.closedBall (0 : Space) 1 := by simpa using hx
    obtain ⟨y, hy, h⟩ := (isCompact_closedBall (0 : Space) 1).exists_isMinOn
      ⟨x, mem⟩ (continuous_of_mem hg.1).continuousOn
    have gy := lt_of_le_of_lt (h mem) gx
    have interior : ‖y‖ < 1 := lt_of_le_of_ne (by simpa using hy)
      (fun e => gy.not_ge (boundary y e))
    have const := minimum hg (x := y) (h.isLocalMin (Metric.closedBall_mem_nhds_of_mem
      (by simpa using interior)))
    obtain ⟨z, _, gz⟩ := active
    exact gy.not_ge (le_of_lt (gz.trans_eq (congrFun const z)))
  push Not at neg
  have h : IsLocalMin g a := by
    filter_upwards [Metric.closedBall_mem_nhds_of_mem
      (show a ∈ Metric.ball (0 : Space) 1 by simpa using ha)] with x hx
    exact hn.trans (neg x (by simpa using hx))
  obtain ⟨z, _, gz⟩ := active
  exact hn.not_gt (gz.trans_eq (congrFun (minimum hg h) z))

variable {n : ℕ} {p : Fin n → Space} {w : Fin n → ℝ} {a : Space}

/-- Nodes of the same sign as the total mass already determine all
polynomial restrictions of half the degree. -/
theorem Rule.unisolvent (rule : Rule p w a d) (unit : ∀ i, ‖p i‖ = 1)
    (inside : ‖a‖ < 1) (mass : ∑ i, w i ≠ 0) :
    Unisolvent (fun i : {j // 0 < (∑ l, w l) * w j} => p i.val) (d / 2) := by
  intro f hf hz x hx
  by_contra hn
  obtain ⟨g, hg, trace⟩ := exists_extension (mono (by omega : d / 2 * 2 ≤ d) (pow_mem hf 2))
  have pos := strict_inside hg (fun y hy => by rw [trace y hy, Pi.pow_apply]; exact sq_nonneg _)
    ⟨x, hx, by rw [trace x hx, Pi.pow_apply]; exact sq_pos_of_ne_zero hn⟩ inside
  have h : 0 < ∑ i, (∑ j, w j) * w i * g (p i) := by
    simp only [mul_assoc, ← mul_sum, hg.2 _ _ _ _ rule]
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.mpr mass) pos
  apply h.not_ge
  apply sum_nonpos
  intro i _
  rw [trace _ (unit i), Pi.pow_apply]
  by_cases hi : 0 < (∑ j, w j) * w i
  · rw [show f (p i) = 0 from hz ⟨i, hi⟩]
    simp
  exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)

theorem Rule.card_bound (rule : Rule p w a d) (unit : ∀ i, ‖p i‖ = 1)
    (inside : ‖a‖ < 1) (mass : ∑ i, w i ≠ 0) :
    (d / 2 + 1) ^ 2 ≤ Fintype.card {j // 0 < (∑ l, w l) * w j} :=
  (rule.unisolvent unit inside mass).card_bound (fun i => unit i.val) (by simp [Space])

end Max.Hypotheses.PolyMax.Spatial
