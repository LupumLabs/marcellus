import Navier.Analysis.ShearAmplitudeJet

/-!
# The stationary coefficient in unnormalized variables

The second adjoint derivative drops out against the detector. The
remaining change in launch direction contributes twice the squared
adjoint trace, offset once by the curvature of the unit sphere.
-/

namespace Navier.Shear.Nonlinear

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Propagation X H) (B A : X →ₗ[ℝ] X →ₗ[ℝ] X) (ℓ : X →L[ℝ] ℝ)

private theorem curvature_reading (free : ∀ z, ℓ (P.free z) = ⟪P.trace z, P.trace P.p⟫_ℝ)
    (v a : X) (orth : ⟪P.trace P.p, P.trace v⟫_ℝ = 0) :
    ℓ (launchCurvature P P.p v a) = -‖P.trace v‖^2 / ‖P.trace P.p‖ := by
  have hn : 0 < ‖P.trace P.p‖ := by linarith [P.energy]
  simp only [launchCurvature, orth, map_add, map_sub, map_smul, smul_eq_mul, free,
    real_inner_self_eq_norm_sq, real_inner_comm (P.trace a) (P.trace P.p)]
  field_simp
  ring

/-- Separate the cubic response to a fixed launch from the optimization gain. -/
theorem amplitudeCoeff_reduction
    (free : ∀ z, ℓ (P.free z) = ⟪P.trace z, P.trace P.p⟫_ℝ)
    (dual : ∀ x z, ℓ (B x (P.free z)) + ℓ (B (P.free z) x) =
      ⟪P.trace z, P.trace (A x P.p)⟫_ℝ)
    (odd : ℓ (B (P.free P.p) (P.free P.p)) = 0) :
    let f := P.free P.p
    let g := B f f
    let v := A f P.p
    amplitudeCoeff P B A ℓ =
      (2 * (ℓ (B f g) + ℓ (B g f)) + ‖P.trace v‖^2) / ‖P.trace P.p‖^2 := by
  intro f g v
  let n := ‖P.trace P.p‖
  have hn : 0 < n := by unfold n; linarith [P.energy]
  have hg : ℓ g = 0 := odd
  have hv : ⟪P.trace P.p, P.trace v⟫_ℝ = 0 := by
    rw [← dual f P.p]
    exact (congrArg₂ (· + ·) hg hg).trans (add_zero _)
  have hv' : ℓ (P.free v) = 0 := by rw [free, real_inner_comm, hv]
  have hvv : ℓ (B (P.free v) f) + ℓ (B f (P.free v)) = ‖P.trace v‖^2 := by
    rw [add_comm, dual f v]
    exact real_inner_self_eq_norm_sq _
  have hw : ℓ (P.launch P.p) = n := by
    rw [Propagation.launch, map_smul, smul_eq_mul, free, real_inner_self_eq_norm_sq]
    change n⁻¹ * n^2 = n
    field_simp
  have h₂ : (amplitudeFirst P B A).2 = n⁻¹ • v := by
    simp only [amplitudeFirst, Propagation.launch, map_smul, LinearMap.smul_apply]
    rfl
  have h₁ : (amplitudeFirst P B A).1 = n⁻¹ • (n⁻¹ • (P.free v + g)) := by
    change launchTangent P P.p (amplitudeFirst P B A).2 + B (P.launch P.p) (P.launch P.p) = _
    rw [h₂, launchTangent, map_smul, map_smul, real_inner_smul_right, hv, mul_zero, zero_div, zero_smul,
      sub_zero, Propagation.launch, map_smul, map_smul, LinearMap.smul_apply]
    simp only [smul_add, n, v, g, f]
  have hc (a : X) : ℓ (launchCurvature P P.p (amplitudeFirst P B A).2 a) =
      -(n⁻¹ * ‖P.trace v‖)^2 / n := by
    rw [h₂, curvature_reading P ℓ free, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    rw [map_smul, real_inner_smul_right, hv, mul_zero]
  rw [amplitudeCoeff, hw, amplitudeSecond]
  dsimp only
  rw [map_add, hc, h₁]
  change _ + n * (_ + ℓ ((2 : ℝ) • (B _ (n⁻¹ • f) + B (n⁻¹ • f) _))) = _
  simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, smul_eq_mul, hv', hg]
  change _ = _ / n^2
  field_simp
  rw [← hvv]
  ring

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.amplitudeCoeff_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.amplitudeCoeff_reduction
