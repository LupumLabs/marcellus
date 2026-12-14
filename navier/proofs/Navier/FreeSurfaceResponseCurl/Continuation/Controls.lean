import Navier.FreeSurfaceResponseCurl.Continuation.ControlsProfiles

/-! A nonzero finite enstrophy change from interaction of two separate shears. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation.Controls

open Navier.FreeSurfaceResponse Projection Transport

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def omitMixedLoad (g : KickRates) : KickRates :=
  { g with atSum := g.atRational + g.atRadical }

private theorem omittedShears_eq (p : Parameters) :
    secondKickVelocity p controlOrder 1 (shearPair 1 0) (shearPair 0 1) (omitMixedLoad mixedShearRates) =
      phaseVelocity p controlOrder (shearPair 1 0) (shearPair 0 1) := by
  unfold secondKickVelocity
  congr 1 <;> funext s m ph i <;>
    norm_num [omitMixedLoad, mixedShearRates, KickRates.rational, KickRates.radical, durationRate]

/-- The separate shears have zero self solves. Removing the mixed load would
give a zero update, while the actual projected kick changes mean enstrophy
by `172989/50540` on the unit slab. -/
theorem mixedKick_enstrophy (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    meanEnstrophy p (secondKickVelocity p controlOrder 1 (shearPair 1 0) (shearPair 0 1) mixedShearRates) -
      meanEnstrophy p
        (secondKickVelocity p controlOrder 1 (shearPair 1 0) (shearPair 0 1) (omitMixedLoad mixedShearRates)) =
      172989 / 50540 := by
  have hh : ((1 : ℚ) : ℝ) = p.physical.1.depth := by simpa using depth.symm
  have hk : ((1 : ℚ) : ℝ) = p.fundamental := by simpa using fundamental.symm
  rw [omittedShears_eq, ← carriedEnstrophy_eq p 1 1 hh hk, ← nativeEnstrophy_eq p 1 1 hh hk,
    mixedShear_enstrophies.1, mixedShear_enstrophies.2]
  norm_num [Quadratic.denote]

theorem unitSlab_mixedKick_counterexample :
    ∃ p : Parameters, p.physical.1.depth = 1 ∧ p.fundamental = 1 ∧
      (∀ test : RealRate,
        kineticPair p (activeVelocity p controlOrder test) (mixedShearRates.acceleration p controlOrder) =
          kineticPair p (activeVelocity p controlOrder test)
            (convectiveAcceleration (phaseVelocity p controlOrder (shearPair 1 0) (shearPair 0 1)))) ∧
      meanEnstrophy p (secondKickVelocity p controlOrder 1 (shearPair 1 0) (shearPair 0 1) mixedShearRates) -
        meanEnstrophy p
          (secondKickVelocity p controlOrder 1 (shearPair 1 0) (shearPair 0 1) (omitMixedLoad mixedShearRates)) =
        172989 / 50540 := by
  let p : Parameters := {
    physical := ⟨⟨1, 1, 1, 1, 1⟩, by constructor <;> norm_num⟩
    fundamental := 1
    fundamental_pos := by norm_num }
  exact ⟨p, rfl, rfl,
    secondKick_kineticProjection p 1 1 (by norm_num [p]) (by norm_num [p]) _ _ _ mixedShearRates mixedShearRates_fits,
    mixedKick_enstrophy p rfl rfl⟩

end
end Navier.FreeSurfaceResponseCurl.Continuation.Controls
