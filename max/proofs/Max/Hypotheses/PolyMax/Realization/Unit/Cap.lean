import Max.Hypotheses.PolyMax.Realization.Inversion
import Max.Hypotheses.PolyMax.Realization.Weighted.Pole

/-! # Packing the physical sites into a common spherical cap

A fixed transverse coordinate keeps the virtual site away from the
inversion center. This gives uniform convergence to the pole even when
the virtual sites depend on the parameter.
-/

namespace Max.Hypotheses.PolyMax.Realization.UnitCharges

open Inversion EuclideanGeometry Filter Topology

set_option autoImplicit false
noncomputable section

theorem near_pole {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ a in 𝓝[<] (1:ℝ), ∀ (x : Space) (j : Fin 3), j ≠ 1 → c ≤ |x j| →
      dist (J a x) e < ε := by
  let bound (a : ℝ) := (radius a / a)^2 / c + dist (a⁻¹ • e) e
  have cont : ContinuousAt bound 1 := by
    unfold bound radius
    fun_prop (disch := positivity)
  have close : ∀ᶠ a in 𝓝 (1:ℝ), bound a < ε :=
    cont.eventually (gt_mem_nhds (by simpa [bound, radius] using hε))
  filter_upwards [close.filter_mono nhdsWithin_le_nhds] with a ha x j hj hx
  have lower : c ≤ dist x (a⁻¹ • e) := by
    apply hx.trans
    simpa [e, hj] using PiLp.dist_apply_le x (a⁻¹ • e) j
  apply lt_of_le_of_lt (dist_triangle (J a x) (a⁻¹ • e) e)
  rw [J, dist_inversion_center]
  exact lt_of_le_of_lt (add_le_add_left (div_le_div_of_nonneg_left
    (sq_nonneg _) hc lower) _) ha

theorem near_cap {b c : ℝ} (hb : b < 1) (hc : 0 < c) :
    ∀ᶠ a in 𝓝[<] (1:ℝ), ∀ (x : Space) (j : Fin 3), j ≠ 1 → ‖x‖ = 1 → c ≤ |x j| →
      b < J a x 1 := by
  filter_upwards [near_pole (sub_pos.mpr hb) hc] with a ha x j hj _ hx
  have bound := lt_of_le_of_lt (PiLp.dist_apply_le (J a x) e 1) (ha x j hj hx)
  rw [Real.dist_eq, show e 1 = 1 by simp [e]] at bound
  linarith [(abs_lt.mp bound).1]

end
end Max.Hypotheses.PolyMax.Realization.UnitCharges
