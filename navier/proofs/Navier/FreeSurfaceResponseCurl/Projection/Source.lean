import Navier.FreeSurfaceResponseCurl.Projection.SourceOperands
import Navier.FreeSurfaceResponseCurl.Projection.WeakUniqueness

/-! A successful original receipt capture and exact matrix residuals identify
the physical kinetic projection at the committed endpoint. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open Transport
open Transport.Source (Endpoint endpointVelocity)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def sourceFits {receipt : Receipt} (endpoint : Endpoint receipt) (rate : Rate) : Prop :=
  Fits (sourceDepth endpoint) (sourceFundamental endpoint) (sourceOrder endpoint)
    (sourceProfile endpoint .poloidal) (sourceProfile endpoint .transverse) rate

theorem successful_source_projection {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (rate : Rate) (fit : sourceFits endpoint rate) (test : RealRate) :
    let p := originalParameters receipt admitted
    let order := sourceOrder endpoint
    kineticPair p (activeVelocity p order test) (projectedAcceleration p order rate) =
      kineticPair p (activeVelocity p order test) (convectiveAcceleration (endpointVelocity admitted)) := by
  dsimp only
  rw [sourceEndpointVelocity_eq endpoint admitted durationPositive]
  exact kineticProjection _ _ _ (sourceDepth_cast endpoint admitted) (sourceFundamental_cast endpoint admitted)
    _ _ _ rate fit test

theorem successful_source_projection_unique {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (rate other : Rate) (fit : sourceFits endpoint rate) (otherFit : sourceFits endpoint other)
    (z : ℝ) (x : FreeSurfaceHorizontalRealization.Horizontal) :
    let p := originalParameters receipt admitted
    let order := sourceOrder endpoint
    z ∈ Set.Icc (-p.physical.1.depth) 0 →
      projectedAcceleration p order rate z x = projectedAcceleration p order other z x := by
  dsimp only
  intro hz
  exact kineticProjection_unique_on_slab _ _ (convectiveAcceleration (endpointVelocity admitted)) _ _
    (successful_source_projection endpoint admitted durationPositive rate fit)
    (successful_source_projection endpoint admitted durationPositive other otherFit) hz x

end
end Navier.FreeSurfaceResponseCurl.Projection
