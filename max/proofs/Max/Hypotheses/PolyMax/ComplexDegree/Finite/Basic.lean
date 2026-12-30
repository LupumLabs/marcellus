import Max.Hypotheses.PolyMax.ComplexDegree.Escape
import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Seed

/-! # Capturing limiting roots in the scaled charts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}

theorem pack_limit {x : V} {v : Fin n → ℂ}
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 x))
    (hv : ∀ i, Tendsto (fun t => invDist (z t) i) u (𝓝 (v i))) :
    Tendsto z u (𝓝 (pack x v)) := by
  apply tendsto_pi_nhds.mpr
  rintro (k|i)
  · exact tendsto_pi_nhds.mp hx k
  · exact hv i

namespace Flow

theorem root_of_limit (h : Flow p j a u z) {c : Chart n} (weak : j ∉ c.support)
    {r : Lift.Point n} (lim : Tendsto (fun t => (c.scale p t).encode (z t)) u (𝓝 r)) :
    (c.frame p j 0 0).system r = 0 := by
  have joint := h.zero.prodMk_nhds lim
  have cont := ((c.pencil p j a).analytic (0,r)).continuousAt
  rw [← c.frame_zero p j a]
  apply tendsto_nhds_unique_of_eventuallyEq (cont.tendsto.comp joint) tendsto_const_nhds
  filter_upwards [h.root,h.nonzero] with t ht hn
  exact Chart.encoded_root weak hn ht

/-- Unscaled inverse distances have finite, nonzero limits away from the null sites. -/
theorem regular_radius (h : Flow p j a u z) {x : V}
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 x)) {i : Fin n}
    (nonzero : quad x (p i) ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ Tendsto (fun t => invDist (z t) i) u (𝓝 w) := by
  have lim : Tendsto (fun t => invDist (z t) i ^ 2) u (𝓝 (quad x (p i))⁻¹) := by
    apply ((lim_quad hx (p i)).inv₀ nonzero).congr'
    filter_upwards [h.aux i] with t ht
    exact (eq_inv_of_mul_eq_one_left ht).symm
  obtain ⟨w,hw,eq⟩ := Escape.power_limit (by decide : 0 < 2) lim
  refine ⟨w,?_,hw⟩
  intro zero
  apply inv_ne_zero nonzero
  rw [← eq,zero]
  norm_num

end Flow

end
end Max.Hypotheses.PolyMax.ComplexDegree
