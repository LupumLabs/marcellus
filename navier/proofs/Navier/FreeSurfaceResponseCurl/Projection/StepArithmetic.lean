import Navier.FreeSurfaceResponseCurl.Projection.EnergyMoments
import Navier.FreeSurfaceResponseCurl.Projection.Signs
import Navier.FreeSurfaceResponseCurl.Projection.StepBasis

/-! Exact arithmetic on the unmodified linear coefficients and the duration-scaled increment. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Transport

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def rationalVelocity (p : Parameters) (order : Order) (rate : Rate) : SlabVelocity :=
  activeVelocity p order (fun s m ph i => (rate s m ph i : ℝ))

theorem rationalVelocity_smooth (p : Parameters) (order : Order) (rate : Rate) :
    SmoothVelocity (rationalVelocity p order rate) := by
  rw [rationalVelocity, activeVelocity_rational]
  exact physicalVelocity_smooth p _ _

/-- The native increment is scaled in the coefficient space before taking its curl. -/
def durationRate (dt : ℚ) (g : Rate) : Rate := fun s m ph i => dt * g s m ph i

theorem rationalVelocity_durationRate (p : Parameters) (order : Order) (dt : ℚ) (g : Rate) :
    rationalVelocity p order (durationRate dt g) = fun z x i => (dt : ℝ) * rationalVelocity p order g z x i := by
  simp only [rationalVelocity, durationRate, Rat.cast_mul, activeVelocity_scale]

def activeCurlMoment (h k₀ : ℚ) (order : Order) (u v : Rate) : ℚ :=
  curlMoment h k₀ (activeProfile order u .poloidal) (activeProfile order u .transverse)
    (activeProfile order v .poloidal) (activeProfile order v .transverse)

theorem activeCurlMoment_eq_pairing (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (u v : Rate) :
    (activeCurlMoment h k₀ order u v : ℝ) =
      curlPairing p (rationalVelocity p order u) (rationalVelocity p order v) := by
  simp only [activeCurlMoment, rationalVelocity, activeVelocity_rational, curlMoment_eq_pairing p h k₀ hh hk]

def nativeStepBefore (h k₀ : ℚ) (order : Order) (u : Rate) : ℚ := activeCurlMoment h k₀ order u u / 2

def nativeStepMixed (h k₀ : ℚ) (order : Order) (dt : ℚ) (u g : Rate) : ℚ :=
  activeCurlMoment h k₀ order u (durationRate dt g)

def nativeStepQuadratic (h k₀ : ℚ) (order : Order) (dt : ℚ) (g : Rate) : ℚ :=
  activeCurlMoment h k₀ order (durationRate dt g) (durationRate dt g) / 4

theorem nativeStepBefore_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (u : Rate) :
    (nativeStepBefore h k₀ order u : ℝ) = meanEnstrophy p (rationalVelocity p order u) := by
  rw [nativeStepBefore, Rat.cast_div, Rat.cast_ofNat, activeCurlMoment_eq_pairing p h k₀ hh hk,
    meanEnstrophy_eq_half_curlPairing]

theorem nativeStepMixed_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (u g : Rate) :
    (nativeStepMixed h k₀ order dt u g : ℝ) =
      (dt : ℝ) * curlPairing p (rationalVelocity p order u) (rationalVelocity p order g) := by
  rw [nativeStepMixed, activeCurlMoment_eq_pairing p h k₀ hh hk, rationalVelocity_durationRate]
  simpa only [one_mul] using
    curlPairing_scaled p (rationalVelocity_smooth p order u) (rationalVelocity_smooth p order g) 1 (dt : ℝ)

theorem nativeStepQuadratic_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (g : Rate) :
    (nativeStepQuadratic h k₀ order dt g : ℝ) =
      (dt : ℝ) ^ 2 / 4 * curlPairing p (rationalVelocity p order g) (rationalVelocity p order g) := by
  rw [nativeStepQuadratic, Rat.cast_div, Rat.cast_ofNat, activeCurlMoment_eq_pairing p h k₀ hh hk,
    rationalVelocity_durationRate, curlPairing_scaled p (rationalVelocity_smooth p order g)
      (rationalVelocity_smooth p order g)]
  ring

theorem nativeStepQuadratic_nonnegative (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (g : Rate) : 0 ≤ nativeStepQuadratic h k₀ order dt g := by
  have nonnegative := curlPairing_self_nonnegative p (rationalVelocity p order g)
  have h : 0 ≤ (nativeStepQuadratic h k₀ order dt g : ℝ) := by
    rw [nativeStepQuadratic_eq p h k₀ hh hk]
    positivity
  exact_mod_cast h

/-- The duration quotient of the native mixed coefficient represents the instantaneous projected rate. -/
theorem nativeStepTendency_eq (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (durationNonzero : dt ≠ 0) (u g : Rate) :
    ((nativeStepMixed h k₀ order dt u g / dt : ℚ) : ℝ) / Real.sqrt 2 =
      curlPairing p (rationalVelocity p order u) (rationalVelocity p order g) / Real.sqrt 2 := by
  have duration : (dt : ℝ) ≠ 0 := by exact_mod_cast durationNonzero
  rw [Rat.cast_div, nativeStepMixed_eq p h k₀ hh hk, mul_div_cancel_left₀ _ duration]

/-- The two native rational output operands give the actual finite enstrophy change. -/
theorem enstrophyChange_eq_native (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (u g : Rate) :
    enstrophyChange p (dt : ℝ) (rationalVelocity p order u) (rationalVelocity p order g) =
      (nativeStepQuadratic h k₀ order dt g : ℝ) + (nativeStepMixed h k₀ order dt u g : ℝ) / Real.sqrt 2 := by
  rw [enstrophyChange_eq p _ (rationalVelocity_smooth p order u) (rationalVelocity_smooth p order g),
    nativeStepQuadratic_eq p h k₀ hh hk, nativeStepMixed_eq p h k₀ hh hk]
  ring

theorem enstrophySign_eq_native_compare (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (dt : ℚ) (u g : Rate) :
    enstrophySign (nativeStepQuadratic h k₀ order dt g) (nativeStepMixed h k₀ order dt u g) =
      compare (enstrophyChange p (dt : ℝ) (rationalVelocity p order u) (rationalVelocity p order g)) 0 := by
  rw [enstrophyChange_eq_native p h k₀ hh hk]
  exact enstrophySign_eq_compare _ _ (nativeStepQuadratic_nonnegative p h k₀ hh hk order dt g)

end
end Navier.FreeSurfaceResponseCurl.Projection
