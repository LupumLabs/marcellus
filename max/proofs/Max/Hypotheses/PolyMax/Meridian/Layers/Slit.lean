import Max.Hypotheses.PolyMax.Meridian.Layers.Moments

/-! # Slit-plane neighborhoods from the leading expansion -/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

open Complex Filter Topology Asymptotics
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ} {k : ℕ} {x : ℝ}

/-- Positive dilations preserve the domain of the principal logarithm. -/
theorem scale_slit {z : ℂ} (hz : z ∈ slitPlane) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * z ∈ slitPlane := by
  simp only [mem_slitPlane_iff, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_im,
    add_zero] at *
  exact hz.imp (mul_pos hr) (mul_ne_zero hr.ne')

/-- The angular error tends to zero without any restriction on direction. -/
theorem angular_limit {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (expansion : (fun z => f z - c * layer k z) =O[𝓝 0] (fun z => z^(k+1))) :
    Tendsto (fun z => f z / (conj z)^k / c - angular k (z / conj z)) (𝓝[≠] 0) (𝓝 0) := by
  have h : (fun z => z^k) =O[𝓝 (0 : ℂ)] (fun z => (conj z)^k) := by
    exact IsBigO.of_bound 1 (Eventually.of_forall fun z => by simp)
  have t := ((expansion.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self k))).trans_isBigO
    h).tendsto_div_nhds_zero.div_const c
  rw [zero_div] at t
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  have nc : conj z ≠ 0 := by simpa using hz
  rw [layer_factor k hz]
  field_simp

theorem leading_slit {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (expansion : (fun z => f z - c * layer k z) =O[𝓝 0] (fun z => z^(k+1))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z * z^k / c ∈ slitPlane := by
  obtain ⟨ε,hε,margin⟩ := angular_margin k
  filter_upwards [(angular_limit hc expansion).norm.eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε by simpa)), self_mem_nhdsWithin] with z good (hz : z ≠ 0)
  have h := margin (z / conj z) (by rw [norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr hz)])
    _ good
  have eq : f z * z^k / c = ↑(‖z‖^(2*k)) * (f z / (conj z)^k / c) := by
    have nc : conj z ≠ 0 := by simpa using hz
    rw [ofReal_pow, pow_mul, ← mul_conj', mul_pow]
    field_simp
  rw [eq]
  exact scale_slit h (pow_pos (norm_pos_iff.mpr hz) _)

theorem axial_slit (away : ∀ i, x ≠ a i) (lower : ∀ j < k, axialMoment a q x j = 0)
    (active : axialMoment a q x k ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (x : ℂ), forceC a q z * (z-x)^k / ↑(axialMoment a q x k) ∈ slitPlane := by
  have t : Tendsto (fun z : ℂ => z-x) (𝓝[≠] (x : ℂ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_sub_nhds_zero_iff.mpr nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ h => sub_ne_zero.mpr h⟩
  simpa using t.eventually (leading_slit (ofReal_ne_zero.mpr active) (axial_leading away lower))

theorem exterior_slit (lower : ∀ j < k, moment a q j = 0) (active : moment a q k ≠ 0) :
    ∀ᶠ z in cocompact ℂ, forceC a q z / z^(k+1) / ↑(moment a q k) ∈ slitPlane := by
  have nz : ∀ᶠ z in cocompact ℂ, z ≠ 0 := isCompact_singleton.compl_mem_cocompact
  have t : Tendsto Inv.inv (cocompact ℂ) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded,
      nz.mono fun _ h => inv_ne_zero h⟩
  filter_upwards [t.eventually (leading_slit (ofReal_ne_zero.mpr active) (model_leading lower)),
    nz] with z h hz
  have eq : forceC a q z / z^(k+1) / ↑(moment a q k) =
      ↑((‖z‖ ^ 3)⁻¹) * (model a q z⁻¹ * (z⁻¹)^k / ↑(moment a q k)) := by
    rw [forceC_exterior a q hz, kernel, ofReal_inv, ofReal_pow, pow_succ, inv_pow]
    field_simp
    ring
  rw [eq]
  exact scale_slit h (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hz) _))

end
end Max.Hypotheses.PolyMax.Meridian.Layers
