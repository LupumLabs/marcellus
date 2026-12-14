import Max.Hypotheses.Electrostatics.KernelTwoRadius

/-! # Radial derivative at an outer zero

A nonnegative boundary polynomial has nonpositive outward radial
derivative at every boundary zero. Repeated layers are permitted.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset Real MeasureTheory SphereEnergy

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

open Filter Topology

theorem boundary_slope (dim : finrank ℝ V = 3) {D : ℕ} {n : ι → ℕ} {g : ι → V → ℝ}
    (hg : ∀ i, HarmonicLayer (n i) (g i)) (degree : ∀ i, n i ≤ D)
    (nonneg : ∀ z, ‖z‖ = 1 → 0 ≤ ∑ i, g i z)
    (a : UnitNode V) (zero : ∑ i, g i a.val = 0) :
    ∑ i, (n i : ℝ) * g i a.val ≤ 0 := by
  let F (s : ℝ) := ∑ i, s^(n i) * g i a.val
  have slope : HasDerivAt F (∑ i, (n i : ℝ) * g i a.val) 1 := by
    simpa only [F, one_pow, mul_one] using! (HasDerivAt.fun_sum (u := univ)
      (fun i _ => (hasDerivAt_pow (n i) (1:ℝ)).mul_const (g i a.val)))
  have pos {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ F s := by
    obtain ⟨T,rad,layers⟩ := exists_radial dim ⟨hs.1, hs.2.le⟩ D
    have mem : ∑ i, g i ∈ space V (2*D) :=
      Submodule.sum_mem _ fun i _ => mono ((degree i).trans (by omega)) (hg i).mem
    have h := rad.positive _ mem (fun z hz => by rw [Finset.sum_apply]; exact nonneg z hz) a
    rw [map_sum, Finset.sum_apply] at h
    exact h.trans_eq (sum_congr rfl fun i _ => layers.apply rad.one
      ((degree i).trans (by omega)) (hg i) a)
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp slope).mono_left (nhdsLT_le_nhdsNE 1))
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs
  rw [slope_def_field, show F 1 = 0 by simpa [F] using zero, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (pos hs) (sub_nonpos.mpr hs.2.le)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
