import Max.Hypotheses.PolyMax.Meridian.Layers.Slit
import Mathlib.Analysis.Complex.Convex

/-! # Uniform nonvanishing and the physical remainder at infinity -/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

open Complex Filter Topology Asymptotics
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- On the unit circle the two normalized leading layers deform to powers
with opposite orientations. A common positive lower bound holds throughout. -/
theorem homotopy_bound (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      c ≤ ‖(1-t) • (conj z)^k + t • layer k z‖ ∧
      c ≤ ‖(1-t) • z^(k+1) + t • (z * layer k (conj z))‖ := by
  let f := fun u : ℝ × ℂ => (1-u.1) • (conj u.2)^k + u.1 • layer k u.2
  let S := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have compact : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  have ne : S.Nonempty := ⟨(0,1), by simp [S]⟩
  have cont : Continuous f := by
    unfold f
    exact (((continuous_const.sub continuous_fst).smul (continuous_star.comp
      continuous_snd |>.pow k))).add (continuous_fst.smul ((continuous_layer k).comp continuous_snd))
  obtain ⟨⟨t,z⟩,⟨ht,hz⟩,minim⟩ := compact.exists_isMinOn ne cont.norm.continuousOn
  have unit : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have h : (1-t) • (1 : ℂ) + t • angular k (z / conj z) ∈ slitPlane :=
    starConvex_one_slitPlane
      (angular_slit k (by rw [norm_div, norm_conj, unit, div_one]))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have nzf : f (t,z) ≠ 0 := by
    have nc : conj z ≠ 0 := by simpa using nz
    convert! mul_ne_zero (pow_ne_zero k nc) (slitPlane_ne_zero h) using 1
    simp only [f, real_smul, layer_factor k nz]
    ring
  refine ⟨‖f (t,z)‖, norm_pos_iff.mpr nzf, fun s hs w hw => ?_⟩
  have lower (v : ℂ) (hv : ‖v‖ = 1) : ‖f (t,z)‖ ≤ ‖f (s,v)‖ :=
    minim (a := (s,v)) ⟨hs,mem_sphere_zero_iff_norm.mpr hv⟩
  refine ⟨lower w hw,?_⟩
  have eq : (1-s) • w^(k+1) + s • (w * layer k (conj w)) = w * f (s,conj w) := by
    simp only [f, conj_conj, real_smul]
    ring
  rw [eq, norm_mul, hw, one_mul]
  exact lower _ (by simpa using hw)

/-- In the original variable the leading exterior term decays like
the inverse radius to power k+2, with one further inverse power in the error. -/
theorem exterior_leading {n k : ℕ} {a q : Fin n → ℝ} (lower : ∀ j < k, moment a q j = 0) :
    (fun z => forceC a q z - kernel z * (↑(moment a q k) * layer k z⁻¹)) =O[cocompact ℂ]
      (fun z : ℂ => z⁻¹^(k+3)) := by
  have nz : ∀ᶠ z in cocompact ℂ, z ≠ 0 := isCompact_singleton.compl_mem_cocompact
  have h : kernel =O[cocompact ℂ] (fun z : ℂ => z⁻¹^2) := by
    apply IsBigO.of_bound 1
    filter_upwards [nz] with z hz
    have hn := norm_ne_zero_iff.mpr hz
    simp only [kernel, norm_div, norm_pow, norm_real, norm_norm, norm_inv, one_mul]
    apply le_of_eq
    field_simp
  have t : Tendsto Inv.inv (cocompact ℂ) (𝓝 (0 : ℂ)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  apply (h.mul ((model_leading lower).comp_tendsto t)).congr'
  · filter_upwards [nz] with z hz
    rw [forceC_exterior a q hz, Function.comp_apply, mul_sub]
  · exact Eventually.of_forall fun z => by
      change z⁻¹^2 * z⁻¹^(k+1) = _
      rw [← pow_add, show 2+(k+1) = k+3 by omega]

end
end Max.Hypotheses.PolyMax.Meridian.Layers
