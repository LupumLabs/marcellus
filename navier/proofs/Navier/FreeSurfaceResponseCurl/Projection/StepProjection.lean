import Navier.FreeSurfaceResponseCurl.Projection.Source
import Navier.FreeSurfaceResponseCurl.Projection.Step

/-! The recovered projected acceleration gives the velocity update and the projected tendency. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Transport
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open Transport.Source (Endpoint endpointVelocity)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem projectedAcceleration_eq_scaled (p : Parameters) (order : Order) (g : Rate) :
    projectedAcceleration p order g = fun z x i => (Real.sqrt 2)⁻¹ * rationalVelocity p order g z x i := by
  have factor : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have root : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [← one_div]
    apply (eq_div_iff root).2
    rw [div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [projectedAcceleration, rationalVelocity, factor, activeVelocity_scale]

theorem sourceSplitVelocity_eq_projected {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (rate : Rate) :
    sourceSplitVelocity endpoint admitted rate = fun z x i => endpointVelocity admitted z x i +
      wordValue receipt.duration.bits.val *
        projectedAcceleration (originalParameters receipt admitted) (sourceOrder endpoint) rate z x i := by
  funext z x i
  rw [sourceSplitVelocity, splitVelocity, projectedAcceleration_eq_scaled]
  ring

/-- The instantaneous rate has a distinct curl pairing with the projected acceleration. -/
theorem successful_source_projected_tendency {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (rate : Rate) :
    let p := originalParameters receipt admitted
    let order := sourceOrder endpoint
    let dt := sourceDuration endpoint
    let mixed := nativeStepMixed (sourceDepth endpoint) (sourceFundamental endpoint) order dt (sourceRate endpoint) rate
    ((mixed / dt : ℚ) : ℝ) / Real.sqrt 2 =
      curlPairing p (endpointVelocity admitted) (projectedAcceleration p order rate) := by
  dsimp only
  have duration : sourceDuration endpoint ≠ 0 := by
    have positive : 0 < (sourceDuration endpoint : ℝ) :=
      sourceDuration_cast endpoint ▸ wordValue_positive _ durationPositive
    exact_mod_cast positive.ne'
  rw [sourceEndpointVelocity_eq_rational endpoint admitted durationPositive,
    nativeStepTendency_eq _ _ _ (sourceDepth_cast endpoint admitted) (sourceFundamental_cast endpoint admitted) _ _ duration,
    projectedAcceleration_eq_scaled]
  let p := originalParameters receipt admitted
  have scale := curlPairing_scaled p (rationalVelocity_smooth p (sourceOrder endpoint) (sourceRate endpoint))
    (rationalVelocity_smooth p (sourceOrder endpoint) rate) 1 (Real.sqrt 2)⁻¹
  simp only [one_mul] at scale
  rw [scale]
  ring

/-- With exact active residuals, the finite update uses the kinetic projection
and its rational output gives the enstrophy change of that updated field. -/
theorem successful_source_finite_projected_step {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (rate : Rate) (fit : sourceFits endpoint rate) :
    let p := originalParameters receipt admitted
    let order := sourceOrder endpoint
    let a := projectedAcceleration p order rate
    let u := endpointVelocity admitted
    let split := fun z x i => u z x i + wordValue receipt.duration.bits.val * a z x i
    let h := sourceDepth endpoint
    let k₀ := sourceFundamental endpoint
    let dt := sourceDuration endpoint
    (∀ test : RealRate, kineticPair p (activeVelocity p order test) a =
        kineticPair p (activeVelocity p order test) (convectiveAcceleration u)) ∧
    meanEnstrophy p split - meanEnstrophy p u =
      (nativeStepQuadratic h k₀ order dt rate : ℝ) +
        (nativeStepMixed h k₀ order dt (sourceRate endpoint) rate : ℝ) / Real.sqrt 2 := by
  dsimp only
  rw [← sourceSplitVelocity_eq_projected endpoint admitted rate]
  exact ⟨successful_source_projection endpoint admitted durationPositive rate fit,
    (successful_source_split_phase_change endpoint admitted durationPositive rate).2⟩

end
end Navier.FreeSurfaceResponseCurl.Projection
