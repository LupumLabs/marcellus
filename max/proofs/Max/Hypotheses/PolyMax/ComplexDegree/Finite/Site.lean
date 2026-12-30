import Max.Hypotheses.PolyMax.ComplexDegree.Finite.Background

/-! # The cubic position scale at each weak site -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Flow

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}
  {i : Fin n} {A : V}

theorem site_radius (h : Flow p j a u z) (ne : i ≠ j)
    (hb : Tendsto (background p j a z i) u (𝓝 A)) (nz : square A ≠ 0) :
    ∃ w : ℂ, w ≠ 0 ∧ Tendsto (fun t => t ^ 3 * invDist (z t) i) u (𝓝 w) := by
  have lim := (lim_square hb).div ((h.coeff_limit i).pow 2) (by norm_num)
  rw [one_pow, div_one] at lim
  have sc : Tendsto (fun t => (t ^ 3 * invDist (z t) i)^4) u (𝓝 (square A)) := by
    apply lim.congr'
    filter_upwards [h.fourth i, (h.coeff_limit i).eventually_ne one_ne_zero] with t ht hn
    simp only [Pi.div_apply]
    rw [ht, strengths, if_neg ne]
    apply (div_eq_iff (pow_ne_zero _ hn)).mpr
    ring
  obtain ⟨w,hw,eq⟩ := Escape.power_limit (by decide : 0 < 4) sc
  refine ⟨w,?_,hw⟩
  intro zero
  apply nz
  rw [← eq,zero]
  norm_num

private theorem site_position (h : Flow p j a u z) (ne : i ≠ j)
    (hb : Tendsto (background p j a z i) u (𝓝 A)) {w : ℂ} (nw : w ≠ 0)
    (hw : Tendsto (fun t => t ^ 3 * invDist (z t) i) u (𝓝 w)) :
    ∃ v : V, Tendsto (fun t => (t ^ 3)⁻¹ • arm p (pos (z t)) i) u (𝓝 v) := by
  have lim := (h.coeff_limit i).mul (hw.pow 3)
  refine ⟨_,Escape.rescale (x := -A) ?_ lim (by simpa using pow_ne_zero 3 nw)⟩
  apply hb.neg.congr'
  filter_upwards [h.nonzero,h.isolate i] with t ht he
  rw [← he, smul_smul, weights, strengths, if_neg ne]
  congr 1
  field_simp

theorem site_limit (h : Flow p j a u z) (hp : Function.Injective p)
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 (embed (p i)))) :
    i ≠ j ∧ ∃ r : Lift.Point n,
      Tendsto (fun t => ((Chart.site i).scale p t).encode (z t)) u (𝓝 r) := by
  obtain ⟨A,hb,nz⟩ := h.background_limit hp hx
  have ne := h.weak_site hx hb
  obtain ⟨w,nw,hw⟩ := h.site_radius ne hb (nz ne)
  obtain ⟨v,hv⟩ := h.site_position ne hb nw hw
  have rad (k : Fin n) : ∃ b : ℂ, Tendsto
      (fun t => invDist (((Chart.site i).scale p t).encode (z t)) k) u (𝓝 b) := by
    change ∃ b : ℂ, Tendsto (fun t => (if k = i then t^3 else 1) * invDist (z t) k) u (𝓝 b)
    by_cases e : k = i
    · subst k
      exact ⟨w,by simpa only [if_true] using hw⟩
    obtain ⟨b,_,hk⟩ := h.regular_radius hx (site_other hp e)
    exact ⟨b,by simpa only [if_neg e, one_mul] using hk⟩
  choose b lim using rad
  exact ⟨ne,pack v b,pack_limit hv lim⟩

end Flow

end
end Max.Hypotheses.PolyMax.ComplexDegree
