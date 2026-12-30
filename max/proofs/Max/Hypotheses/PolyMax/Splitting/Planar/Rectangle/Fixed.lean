import Max.Hypotheses.PolyMax.Winding.Balance

/-! # A planar fixed point from winding at infinity

Subtract a bounded continuous map from the identity. The difference
has winding one at infinity and therefore has a zero.
-/

namespace Max.Hypotheses.PolyMax.Rectangle

open Filter Topology Winding Set Metric

set_option autoImplicit false
noncomputable section

private theorem fixed_complex {f : ℂ → ℂ} (hf : Continuous f)
    {C : ℝ} (bound : ∀ z, ‖f z‖ ≤ C) : ∃ z, f z = z := by
  have inv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have small : Tendsto (fun z : ℂ => f z / z) (cocompact ℂ) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun z => C * ‖z⁻¹‖)
    · intro z
      rw [div_eq_mul_inv,norm_mul]
      exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg _)
    simpa using inv.norm.const_mul C
  have away : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
    (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
  have outer : HasLog (cocompact ℂ) (fun z : ℂ => (z - f z) / z ^ (1 : ℤ)) := by
    apply HasLog.of_limit (one_ne_zero : (1:ℂ) ≠ 0)
    · filter_upwards [away] with z nz
      simp only [zpow_one]
      exact (continuousAt_id.sub hf.continuousAt).div continuousAt_id nz
    · have lim := (tendsto_const_nhds (x := (1:ℂ))).sub small
      rw [sub_zero] at lim
      refine lim.congr' ?_
      filter_upwards [away] with z nz
      rw [zpow_one,sub_div,div_self nz]
  by_contra! ne
  have eq := balance (f := fun z : ℂ => z - f z) ∅ (fun _ => 0) 1
    (fun z _ => ⟨continuousAt_id.sub hf.continuousAt,sub_ne_zero.mpr (ne z).symm⟩)
    (by simp) outer
  simp at eq

/-- A continuous self-map of the plane with image in a compact set
has a fixed point in that set. -/
theorem fixed {f : ℝ × ℝ → ℝ × ℝ} {K : Set (ℝ × ℝ)} (compact : IsCompact K)
    (hf : Continuous f) (into : ∀ z, f z ∈ K) : ∃ z ∈ K, f z = z := by
  let e := Complex.equivRealProdCLM
  obtain ⟨C,bound⟩ := (compact.image e.symm.continuous).isBounded.exists_norm_le
  obtain ⟨z,hz⟩ := fixed_complex (e.symm.continuous.comp (hf.comp e.continuous))
    (C := C) (fun z => bound _ ⟨_,into (e z),rfl⟩)
  have eq : f (e z) = e z := e.symm.injective (hz.trans (e.symm_apply_apply z).symm)
  exact ⟨e z,eq ▸ into (e z),eq⟩

end
end Max.Hypotheses.PolyMax.Rectangle
