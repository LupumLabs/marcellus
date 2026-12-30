import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-! # Persistence from local convergence of derivatives

Only the values at the limiting root and the derivatives near it
must converge. No derivative in the external parameter is used.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Filter Topology Metric
open scoped NNReal

set_option autoImplicit false

theorem persists {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {l : Filter ι} {F : ι → V → V} {u : V} {A : V →L[ℝ] V}
    (reg : Function.Bijective A) (zero : Tendsto (fun s => F s u) l (𝓝 0))
    (diff : ∀ᶠ z in l ×ˢ 𝓝 u, DifferentiableAt ℝ (F z.1) z.2)
    (lim : Tendsto (fun z => fderiv ℝ (F z.1) z.2) (l ×ˢ 𝓝 u) (𝓝 A))
    {P : ι → V → Prop} (near : ∀ᶠ z in l ×ˢ 𝓝 u, P z.1 z.2) :
    ∀ᶠ s in l, ∃ v, P s v ∧ F s v = 0 := by
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr reg.1) (LinearMap.range_eq_top.mpr reg.2)
  rcases e.subsingleton_or_nnnorm_symm_pos with sub | pos
  · filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually near] with s hs
    exact ⟨u,hs,sub.elim _ _⟩
  let c : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2
  have small : 0 < (c : ℝ) := NNReal.coe_pos.mpr (half_pos (inv_pos.mpr pos))
  have h := (near.and diff).and (lim.eventually (ball_mem_nhds A small))
  obtain ⟨U,hU,S,hS,inside⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r,hr,ball⟩ := nhds_basis_closedBall.mem_iff.mp hS
  have radius : 0 < ((e.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - c) * r := by
    apply mul_pos _ hr
    change 0 < (‖e.symm.toContinuousLinearMap‖₊ : ℝ)⁻¹ - c
    simp only [c, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_ofNat] at small ⊢
    linarith
  filter_upwards [hU,zero.eventually (ball_mem_nhds 0 radius)] with s hs value
  have bounds (v) (hv : v ∈ closedBall u r) := inside (show (s,v) ∈ U ×ˢ S from ⟨hs,ball hv⟩)
  have approx : ApproximatesLinearOn (F s) A (closedBall u r) c := by
    refine fun x hx y hy => (convex_closedBall u r).norm_image_sub_le_of_norm_fderiv_le'
      (fun v hv => (bounds v hv).1.2) (fun v hv => ?_) hy hx
    rw [← dist_eq_norm]
    exact (show dist (fderiv ℝ (F s) v) A < c from (bounds v hv).2).le
  obtain ⟨v,hv,hit⟩ := approx.surjOn_closedBall_of_nonlinearRightInverse
    e.toNonlinearRightInverse hr.le Set.Subset.rfl (show (0 : V) ∈ closedBall (F s u) _ by
      rw [mem_closedBall,dist_comm]
      exact (mem_ball.mp value).le)
  exact ⟨v,(bounds v hv).1.1,hit⟩

end Max.Hypotheses.PolyMax.PlaneTarget
