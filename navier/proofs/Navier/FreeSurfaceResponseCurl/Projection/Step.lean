import Navier.FreeSurfaceResponseCurl.Projection.SourceOperands
import Navier.FreeSurfaceResponseCurl.Projection.StepArithmetic

/-! The coefficient update at the original wind receipt's endpoint. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Transport
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open Transport.Source (Endpoint endpointVelocity)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem sourceEndpointVelocity_eq_rational {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) :
    endpointVelocity admitted = rationalVelocity (originalParameters receipt admitted)
      (sourceOrder endpoint) (sourceRate endpoint) := by
  rw [sourceEndpointVelocity_eq endpoint admitted durationPositive, rationalVelocity, activeVelocity_rational,
    sourceProfile_eq_activeProfile, sourceProfile_eq_activeProfile]

/-- The velocity component of the split endpoint at the same original time
`cellSeconds receipt 1` as the wind endpoint. The duration is decoded from the
original word and the projected rate is frozen at the endpoint. -/
def sourceSplitVelocity {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (rate : Rate) : SlabVelocity :=
  splitVelocity (wordValue receipt.duration.bits.val) (endpointVelocity admitted)
    (rationalVelocity (originalParameters receipt admitted) (sourceOrder endpoint) rate)

/-- The affine update is itself realized by the original order and basis. -/
theorem sourceSplitVelocity_eq_active {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (rate : Rate) :
    sourceSplitVelocity endpoint admitted rate = activeVelocity (originalParameters receipt admitted)
      (sourceOrder endpoint) (fun s m ph i => (sourceRate endpoint s m ph i : ℝ) +
        (wordValue receipt.duration.bits.val / Real.sqrt 2) * (rate s m ph i : ℝ)) := by
  rw [sourceSplitVelocity, sourceEndpointVelocity_eq_rational endpoint admitted durationPositive,
    activeVelocity_add_scaled]
  rfl

theorem successful_source_split_physical_change {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (rate : Rate) :
    let p := originalParameters receipt admitted
    let dt := wordValue receipt.duration.bits.val
    let u := endpointVelocity admitted
    let g := rationalVelocity p (sourceOrder endpoint) rate
    meanEnstrophy p (sourceSplitVelocity endpoint admitted rate) - meanEnstrophy p u =
      (dt / Real.sqrt 2) * curlPairing p u g + dt ^ 2 / 4 * curlPairing p g g := by
  dsimp only
  rw [sourceSplitVelocity, sourceEndpointVelocity_eq_rational endpoint admitted durationPositive]
  exact enstrophyChange_eq _ _ (rationalVelocity_smooth _ _ _) (rationalVelocity_smooth _ _ _)

/-- The reported rational operands give the physical before value and the
finite change, with phase normalization `A + B/√2`. -/
theorem successful_source_split_phase_change {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (rate : Rate) :
    let p := originalParameters receipt admitted
    let h := sourceDepth endpoint
    let k₀ := sourceFundamental endpoint
    let order := sourceOrder endpoint
    let dt := sourceDuration endpoint
    let u := sourceRate endpoint
    (nativeStepBefore h k₀ order u : ℝ) = meanEnstrophy p (endpointVelocity admitted) ∧
    meanEnstrophy p (sourceSplitVelocity endpoint admitted rate) - meanEnstrophy p (endpointVelocity admitted) =
      (nativeStepQuadratic h k₀ order dt rate : ℝ) + (nativeStepMixed h k₀ order dt u rate : ℝ) / Real.sqrt 2 := by
  dsimp only
  rw [sourceSplitVelocity, ← sourceDuration_cast endpoint,
    sourceEndpointVelocity_eq_rational endpoint admitted durationPositive]
  exact ⟨nativeStepBefore_eq _ _ _ (sourceDepth_cast endpoint admitted) (sourceFundamental_cast endpoint admitted) _ _,
    enstrophyChange_eq_native _ _ _ (sourceDepth_cast endpoint admitted) (sourceFundamental_cast endpoint admitted) _ _ _ _⟩

/-- The native exact rational comparison gives the sign of the physical finite change. -/
theorem successful_source_split_sign {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val) (rate : Rate) :
    let p := originalParameters receipt admitted
    let h := sourceDepth endpoint
    let k₀ := sourceFundamental endpoint
    let order := sourceOrder endpoint
    let dt := sourceDuration endpoint
    enstrophySign (nativeStepQuadratic h k₀ order dt rate)
      (nativeStepMixed h k₀ order dt (sourceRate endpoint) rate) =
      compare (meanEnstrophy p (sourceSplitVelocity endpoint admitted rate) -
        meanEnstrophy p (endpointVelocity admitted)) 0 := by
  dsimp only
  rw [sourceSplitVelocity, ← sourceDuration_cast endpoint,
    sourceEndpointVelocity_eq_rational endpoint admitted durationPositive]
  exact enstrophySign_eq_native_compare _ _ _ (sourceDepth_cast endpoint admitted)
    (sourceFundamental_cast endpoint admitted) _ _ _ _

end
end Navier.FreeSurfaceResponseCurl.Projection
