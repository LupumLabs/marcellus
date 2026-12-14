import Navier.FreeSurfaceResponseCurl.Projection.Energy
import Navier.FreeSurfaceResponseCurl.Projection.Gram

/-! Curl pairings of the finite fields are exact rational phase and depth moments. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Navier.Semantics Transport Stretching
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem evaluate_curlPolynomials (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b : RatModes) (r : ℝ) (m i : Fin 3) :
    evaluateModal (curlPolynomials h k₀ w b) r m i =
      depthCoefficient p (realProfiles w) (realProfiles b) r m i := by
  apply PiLp.ext
  intro ph
  change evalQ r (curlEntry (fun a j => gradientPolynomials h k₀ w b m a j ph) i) = _
  rw [curlEntry_map, depthCoefficient, ← modalGradient_curl_entry]
  apply congrArg (fun g : Fin 3 → Fin 3 → ℝ => curlEntry g i)
  funext a j
  exact congrArg (fun x : PhaseVector => x ph) (evaluate_gradientPolynomials p h k₀ hh hk w b r m a j)

theorem physicalCurl_polynomials (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b : RatModes) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    cartesianCurl (physicalVelocity p (realProfiles w) (realProfiles b)) z x i =
      physicalHeight p (fun m => evaluateModal (curlPolynomials h k₀ w b)
        (depthCoordinate p z) m i) x := by
  simp only [cartesianCurl_eq, evaluate_curlPolynomials p h k₀ hh hk]

/-- Same-mode, same-phase curl products integrated against the exact depth moments. -/
def curlMoment (h k₀ : ℚ) (w b v c : RatModes) : ℚ :=
  modalPairMoment (curlPolynomials h k₀ w b) (curlPolynomials h k₀ v c)

theorem curlMoment_eq_pairing (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b v c : RatModes) :
    (curlMoment h k₀ w b v c : ℝ) = curlPairing p
      (physicalVelocity p (realProfiles w) (realProfiles b))
      (physicalVelocity p (realProfiles v) (realProfiles c)) := by
  simp only [curlPairing, physicalCurl_polynomials p h k₀ hh hk, curlMoment]
  exact (physical_modal_pair_moment p _ _).symm

theorem curlPairing_self_nonnegative (p : Parameters) (u : SlabVelocity) : 0 ≤ curlPairing p u u := by
  rw [curlPairing, columnMean_unitDepth]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r _
  unfold normalizedMean patchMean
  refine mul_nonneg (inv_nonneg.mpr period_pos.le) (intervalIntegral.integral_nonneg period_pos.le ?_)
  intro x _
  refine mul_nonneg (inv_nonneg.mpr period_pos.le) (intervalIntegral.integral_nonneg period_pos.le ?_)
  intro y _
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem curlMoment_self_nonnegative (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental) (w b : RatModes) :
    0 ≤ curlMoment h k₀ w b w b := by
  have h := curlPairing_self_nonnegative p (physicalVelocity p (realProfiles w) (realProfiles b))
  rw [← curlMoment_eq_pairing p _ _ hh hk] at h
  exact_mod_cast h

/-- The physical change on the original slab equals the two exact phase moments. -/
theorem enstrophyChange_eq_curlMoment (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b v c : RatModes) (dt : ℝ) :
    enstrophyChange p dt (physicalVelocity p (realProfiles w) (realProfiles b))
        (physicalVelocity p (realProfiles v) (realProfiles c)) =
      (dt / Real.sqrt 2) * (curlMoment h k₀ w b v c : ℝ) +
        (dt ^ 2 / 4) * (curlMoment h k₀ v c v c : ℝ) := by
  rw [enstrophyChange_eq p dt (physicalVelocity_smooth p _ _) (physicalVelocity_smooth p _ _),
    ← curlMoment_eq_pairing p h k₀ hh hk, ← curlMoment_eq_pairing p h k₀ hh hk]

end
end Navier.FreeSurfaceResponseCurl.Projection
