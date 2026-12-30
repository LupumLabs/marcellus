import Max.Hypotheses.PolyMax.Realization.Inversion.Sphere

/-! # Inversion charts for two clusters

Both charts are smooth and locally nonsingular at zero. They send zero
to distinct reciprocal points and share the same unit-site transform.
-/

namespace Max.Hypotheses.PolyMax.Realization.Inversion

open EuclideanGeometry Filter Topology

set_option autoImplicit false
noncomputable section

variable {a R : ℝ} {x c : Space}

private theorem smooth (hx : x ≠ c) (R : ℝ) : ContDiffAt ℝ 2 (inversion c R) x :=
  contDiffAt_const.inversion (n := 2) contDiffAt_const contDiffAt_id hx

private theorem factor (hx : x ≠ c) (R : ℝ) :
    ContDiffAt ℝ 2 (fun y => R / dist y c) x :=
  contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hx) (dist_ne_zero.mpr hx)

private theorem bijective (hx : x ≠ c) (hR : 0 < R) :
    Function.Bijective (fderiv ℝ (inversion c R) x) := by
  rw [(hasFDerivAt_inversion hx).fderiv]
  exact (MulAction.bijective₀ (pow_ne_zero 2 (div_ne_zero hR.ne' (dist_ne_zero.mpr hx)))).comp
    (ℝ ∙ (x - c))ᗮ.reflection.bijective

/-- Chart centered inside the unit sphere at `a • e`. -/
theorem chart_J (ha : 0 < a) (h1 : a < 1) : Chart a (J a) (hJ a) := by
  have h := zero_ne_axis (inv_pos.mpr ha)
  refine ⟨J_injective ha h1, smooth h _, factor h _, ?_, ?_, ?_⟩
  · rw [hJ_zero ha]
    exact radius_pos ha h1
  · exact (eventually_ne_nhds h).mono fun _ hx => bijective hx (div_pos (radius_pos ha h1) ha)
  · exact (eventually_ne_nhds h).mono fun _ hx _ hp => J_dist ha h1 hx hp

/-- Chart centered outside the unit sphere at `a⁻¹ • e`. -/
theorem chart_K (ha : 0 < a) (h1 : a < 1) : Chart a (K a) (hK a) := by
  have h := zero_ne_axis ha
  refine ⟨K_injective ha h1, ?_, factor h _, ?_, ?_, ?_⟩
  · exact (flip.contDiff.contDiffAt.comp 0
      ((smooth h (radius a)).sub contDiffAt_const)).add contDiffAt_const
  · rw [hK_zero ha]
    exact div_pos (radius_pos ha h1) ha
  · filter_upwards [eventually_ne_nhds h] with x hx
    have d := hasFDerivAt_inversion (R := radius a) hx
    have dk := (flip.hasFDerivAt.comp x (d.sub_const (a • e))).add_const (a • e)
    rw [← d.fderiv] at dk
    exact dk.fderiv.symm ▸ flip.bijective.comp (bijective hx (radius_pos ha h1))
  · exact (eventually_ne_nhds h).mono fun _ hx _ hp => K_dist ha h1 hx hp

end
end Max.Hypotheses.PolyMax.Realization.Inversion
