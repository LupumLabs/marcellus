import Navier.FreeSurfaceResponseCurl.GraphKinetic.ControlsSlip

/-! A steady flat shear has a positive linear momentum defect after accounting
for viscous graph work, with no kinetic power from surface slip. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Stretching Transport
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section

def shearVelocity (p : Parameters) : SlabVelocity := transverseVelocity p ![1, 0, 0]

private theorem first_cosine_eq (p : Parameters) (x : Horizontal) :
    cosine p 0 x = Real.cos (p.fundamental * x 0) := by
  simp [cosine, catalogue_words, angle, Pi.smul_apply, smul_eq_mul]

theorem shearVelocity_eq (p : Parameters) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    shearVelocity p z x i = if i = 1 then depthCoordinate p z * Real.cos (p.fundamental * x 0) else 0 := by
  fin_cases i <;> norm_num [shearVelocity, transverseVelocity_eq, transverseDirection, catalogue_words,
    Fin.sum_univ_three, first_cosine_eq, Matrix.cons_val_two, Matrix.tail_cons]

private theorem shearPhase_hasDerivAt (p : Parameters) (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => p.fundamental * (x + t • Pi.single j 1 : Horizontal) 0)
      (if j = 0 then p.fundamental else 0) 0 := by
  fin_cases j
  · simpa [add_comm] using! (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul p.fundamental)
  · simpa using! hasDerivAt_const (0 : ℝ) (p.fundamental * x 0)

private theorem shear_gradient (p : Parameters) (z : ℝ) (x : Horizontal) (i j : Fin 3) :
    cartesianGradient (shearVelocity p) z x i j = if i = 1 then
      Fin.lastCases (p.physical.1.depth⁻¹ * Real.cos (p.fundamental * x 0))
        (fun a : Fin 2 => if a = 0 then
          depthCoordinate p z * (-Real.sin (p.fundamental * x 0)) * p.fundamental else 0) j
      else 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [cartesianGradient, Fin.lastCases_last]
    simp_rw [shearVelocity_eq]
    by_cases hi : i = 1
    · simp only [hi, if_true]
      have d := ((((hasDerivAt_id' z).add_const p.physical.1.depth).div_const p.physical.1.depth).mul_const
        (Real.cos (p.fundamental * x 0))).deriv
      rw [one_div] at d
      exact d
    · simp [hi]
  · simp only [cartesianGradient, Fin.lastCases_castSucc, horizontalPartial]
    simp_rw [shearVelocity_eq]
    by_cases hi : i = 1
    · simp only [hi, if_true]
      have d := ((shearPhase_hasDerivAt p x j).cos.const_mul (depthCoordinate p z)).deriv
      rw [zero_smul, add_zero] at d
      by_cases hj : j = 0
      · rw [if_pos hj] at d ⊢
        simpa only [mul_assoc] using d
      · simp only [if_neg hj, mul_zero] at d ⊢
        exact d
    · simp [hi]

private theorem shear_laplacian (p : Parameters) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    laplacian (shearVelocity p) z x i = if i = 1 then
      -p.fundamental ^ 2 * depthCoordinate p z * Real.cos (p.fundamental * x 0) else 0 := by
  have smooth : SmoothVelocity (shearVelocity p) := transverseVelocity_smooth p _
  let g (j : Fin 3) : SlabScalar := fun d y => cartesianGradient (shearVelocity p) d y i j
  have cg (j : Fin 3) : Differentiable ℝ (packed (g j)) :=
    (gradient_smooth smooth i j).differentiable (by simp)
  have vertical : derivative (g 2) 2 z x = 0 := by
    have d := derivative_vertical_hasDerivAt (cg 2) z x
    have eq (r : ℝ) : g 2 r x = if i = 1 then
        p.physical.1.depth⁻¹ * Real.cos (p.fundamental * x 0) else 0 := by
      change cartesianGradient (shearVelocity p) r x i (Fin.last 2) = _
      rw [shear_gradient, Fin.lastCases_last]
    simp only [eq] at d
    exact d.unique (hasDerivAt_const z _)
  have horizontalY : derivative (g 1) 1 z x = 0 := by
    have d := derivative_horizontal_hasDerivAt (cg 1) z x 1
    have eq (y : Horizontal) : g 1 z y = 0 := by
      change cartesianGradient (shearVelocity p) z y i ((1 : Fin 2).castSucc) = _
      rw [shear_gradient, Fin.lastCases_castSucc]
      simp
    simp only [eq] at d
    exact d.unique (hasDerivAt_const (0 : ℝ) 0)
  have horizontalX : derivative (g 0) 0 z x = if i = 1 then
      -p.fundamental ^ 2 * depthCoordinate p z * Real.cos (p.fundamental * x 0) else 0 := by
    have d := derivative_horizontal_hasDerivAt (cg 0) z x 0
    have eq (y : Horizontal) : g 0 z y = if i = 1 then
        depthCoordinate p z * (-Real.sin (p.fundamental * y 0)) * p.fundamental else 0 := by
      change cartesianGradient (shearVelocity p) z y i ((0 : Fin 2).castSucc) = _
      rw [shear_gradient, Fin.lastCases_castSucc, if_pos rfl]
    simp only [eq] at d
    by_cases hi : i = 1
    · simp only [if_pos hi] at d ⊢
      have ds := (((shearPhase_hasDerivAt p x 0).sin.neg).const_mul (depthCoordinate p z)).mul_const p.fundamental
      simp only [if_true, zero_smul, add_zero] at ds
      have h := d.unique ds
      rw [Fin.castSucc_zero] at h
      rw [h]
      ring
    · simp only [if_neg hi] at d ⊢
      exact d.unique (hasDerivAt_const (0 : ℝ) 0)
  unfold laplacian
  rw [Fin.sum_univ_three]
  change derivative (g 0) 0 z x + derivative (g 1) 1 z x + derivative (g 2) 2 z x = _
  rw [horizontalX, horizontalY, vertical, add_zero, add_zero]

private theorem depth_square_integral (p : Parameters) :
    (∫ z in -p.physical.1.depth..(0 : ℝ), depthCoordinate p z ^ 2) = p.physical.1.depth / 3 := by
  have scaled := CellPolynomial.normalizedDepthIntegral_eq_physical (fun z => depthCoordinate p z ^ 2)
    p.physical.2.depth
  simp only [depthCoordinate_at] at scaled
  rw [integral_pow] at scaled
  norm_num at scaled
  calc
    (∫ z in -p.physical.1.depth..(0 : ℝ), depthCoordinate p z ^ 2) =
        p.physical.1.depth * (p.physical.1.depth⁻¹ *
          ∫ z in -p.physical.1.depth..(0 : ℝ), depthCoordinate p z ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ p.physical.2.depth.ne', one_mul]
    _ = p.physical.1.depth / 3 := by rw [← scaled]; ring

/-- A steady, clamped shear has exactly this positive volume work from its
nonzero linear momentum residual. -/
theorem shear_linear_bulk (p : Parameters) :
    linearBulk p (shearVelocity p) 0 (fun _ _ => 0) 0 =
      p.physical.1.viscosity * p.fundamental ^ 2 * p.physical.1.depth / 6 := by
  have density (z : ℝ) (x : Horizontal) : linearBulkDensity p (shearVelocity p) 0 (fun _ _ => 0) z x =
      depthCoordinate p z ^ 2 * (p.physical.1.viscosity * p.fundamental ^ 2 * cosine p 0 x ^ 2) := by
    norm_num [linearBulkDensity, shearVelocity_eq, shear_laplacian, first_cosine_eq,
      derivative_const, Fin.sum_univ_three, Pi.zero_apply]
    ring
  have col (x : Horizontal) : columnIntegral p 0 (linearBulkDensity p (shearVelocity p) 0 (fun _ _ => 0)) x =
      (p.physical.1.viscosity * p.fundamental ^ 2 * p.physical.1.depth / 3) * cosine p 0 x ^ 2 := by
    simp only [columnIntegral, Pi.zero_apply, density, intervalIntegral.integral_mul_const, depth_square_integral]
    ring
  unfold linearBulk columnMean
  rw [show columnIntegral p 0 (linearBulkDensity p (shearVelocity p) 0 (fun _ _ => 0)) = _ from funext col,
    normalizedMean_const_mul, first_cosine_mean_square]
  ring

/-- The zero kinematic defect leaves a nonzero gap between dissipation and
the total boundary work on the steady flat shear. -/
theorem shear_dissipation_beyond_top_work (p : Parameters) :
    (∀ x, GraphFlux.graphFlux (shearVelocity p) 0 x = 0) ∧
    surfaceSlip p (shearVelocity p) 0 0 = 0 ∧
    dissipation p (shearVelocity p) 0 = viscousWork p (shearVelocity p) 0 +
      p.physical.1.viscosity * p.fundamental ^ 2 * p.physical.1.depth / 6 ∧
    0 < linearBulk p (shearVelocity p) 0 (fun _ _ => 0) 0 := by
  have flux (x : Horizontal) := transverseVelocity_flat_flux p ![1, 0, 0] x
  have noFlux (x : Horizontal) : GraphFlux.graphFlux (shearVelocity p) 0 x = 0 := flux x
  have noSlip : ∀ x i, shearVelocity p (-p.physical.1.depth) x i = 0 := transverseVelocity_bed p _
  have flatPeriodic (x : Horizontal) (j : Fin 2) :
      (0 : Horizontal → ℝ) (x + p.period • Pi.single j 1) = (0 : Horizontal → ℝ) x := rfl
  have smooth : SmoothVelocity (shearVelocity p) := transverseVelocity_smooth p _
  have periodic : PeriodicVelocity p (shearVelocity p) := transverseVelocity_periodic p _
  have divergence (z : ℝ) (x : Horizontal) : (∑ j, cartesianGradient (shearVelocity p) z x j j) = 0 :=
    transverseVelocity_divergence p _ z x
  have slip : surfaceSlip p (shearVelocity p) 0 0 = 0 := by
    simp [surfaceSlip, noFlux, normalizedMean, patchMean_const]
  have adv : advectiveBulk p (shearVelocity p) 0 = 0 := by
    rw [advectiveBulk_eq_top_flux p (eta := 0) smooth contDiff_const periodic flatPeriodic
      divergence (fun x => noSlip x 2)]
    simp [noFlux, normalizedMean, patchMean_const]
  have balance := ledger_balance p (vdot := 0) (pressure := fun _ _ => 0) (eta := 0) (e := 0)
    smooth (fun _ => continuous_const) contDiff_const (contDiff_const (c := (0 : ℝ))) continuous_const
    periodic (fun _ _ _ => rfl) flatPeriodic divergence noSlip
  refine ⟨noFlux, slip, ?_, ?_⟩
  · rw [adv, slip, shear_linear_bulk] at balance
    simpa [kineticRate, kineticPowerDensity, movingBoundaryPower, pressureWork, columnMean,
      columnIntegral, normalizedMean, patchMean_const] using balance
  · rw [shear_linear_bulk]
    have mu := p.physical.2.viscosity
    have h := p.physical.2.depth
    have k := p.fundamental_pos
    positivity

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic.Controls
