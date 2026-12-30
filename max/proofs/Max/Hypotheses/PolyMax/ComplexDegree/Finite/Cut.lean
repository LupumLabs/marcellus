import Max.Hypotheses.PolyMax.ComplexDegree.Finite.Contact

/-! # The quadratic inverse-distance scale at contact -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Flow

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}
  {x : V} {f : Fin n → ℂ}

theorem cut_radius (h : Flow p j a u z) (hf : Tendsto (weights j a z) u (𝓝 f))
    {i : Fin n} (ne : i ≠ j) (nz : f i ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ Tendsto (fun t => t ^ 2 * invDist (z t) i) u (𝓝 w) := by
  have lim := (tendsto_pi_nhds.mp hf i).div (h.coeff_limit i) one_ne_zero
  rw [div_one] at lim
  have sc : Tendsto (fun t => (t ^ 2 * invDist (z t) i)^3) u (𝓝 (f i)) := by
    apply lim.congr'
    filter_upwards [(h.coeff_limit i).eventually_ne one_ne_zero] with t ht
    simp only [Pi.div_apply, weights, strengths, if_neg ne]
    apply (div_eq_iff ht).mpr
    ring
  obtain ⟨w,hw,eq⟩ := Escape.power_limit (by decide : 0 < 3) sc
  refine ⟨w,?_,hw⟩
  intro zero
  apply nz
  rw [← eq,zero]
  norm_num

theorem cut_limit (h : Flow p j a u z) (gp : General p)
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 x)) (away : ∀ i, x ≠ embed (p i)) :
    j ∉ nulls p x ∧ 2 ≤ (nulls p x).card ∧
      ∃ r : Lift.Point n, (∀ i, invDist r i ≠ 0) ∧
        Tendsto (fun t => ((Chart.cut (nulls p x)).scale p t).encode (z t)) u (𝓝 r) := by
  obtain ⟨weak,lo,f,hf,nz⟩ := h.cut_weights gp hx away
  let c := Chart.cut (nulls p x)
  have rad (i : Fin n) : ∃ b : ℂ, b ≠ 0 ∧
      Tendsto (fun t => invDist ((c.scale p t).encode (z t)) i) u (𝓝 b) := by
    change ∃ b : ℂ, b ≠ 0 ∧
      Tendsto (fun t => (if i ∈ nulls p x then t^2 else 1) * invDist (z t) i) u (𝓝 b)
    by_cases mem : i ∈ nulls p x
    · have ne : i ≠ j := by rintro rfl; contradiction
      simpa only [if_pos mem] using h.cut_radius hf ne (nz i mem)
    · simpa only [if_neg mem,one_mul] using h.regular_radius hx (mt mem_nulls.mpr mem)
  choose b nz lim using rad
  refine ⟨weak,lo,pack x b,nz,pack_limit ?_ lim⟩
  change Tendsto (fun t => (1 : ℂ)⁻¹ • (pos (z t) - 0)) u (𝓝 x)
  simpa only [inv_one,one_smul,sub_zero] using hx

end Flow

end
end Max.Hypotheses.PolyMax.ComplexDegree
