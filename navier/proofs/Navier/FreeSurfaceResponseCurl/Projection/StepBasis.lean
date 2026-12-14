import Navier.FreeSurfaceResponseCurl.Projection.Basis

/-! Coefficient updates commute with the physical velocity reconstruction. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics Transport
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open Navier.FreeSurfaceResponseDetail (Sector)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem physicalVelocity_zero (p : Parameters) : physicalVelocity p 0 0 = 0 := by
  funext z x i
  rw [physicalVelocity_eq_height]
  have modal (m : Fin 3) : Stretching.modalVelocity p (responseBand.frequency m)
      (evaluateDepth 0 m (depthCoordinate p z)) (evaluateDepth (differentiateDepth 0) m (depthCoordinate p z))
      (evaluateDepth 0 m (depthCoordinate p z)) i = 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · apply PiLp.ext
      intro ph
      simp only [Stretching.modalVelocity, Fin.lastCases_last, evaluateDepth, PiLp.toLp_apply,
        Pi.zero_apply, PiLp.zero_apply, Polynomial.eval_zero]
    · apply PiLp.ext
      intro ph
      fin_cases ph <;>
        simp [Stretching.modalVelocity, horizontalCoefficient, phaseTurn_apply, evaluateDepth, differentiateDepth]
  simp [modal, physicalHeight, bandHeight, height_apply]

theorem physicalVelocity_add_scaled (p : Parameters) (w b v c : DepthPolynomials) (t : ℝ) :
    physicalVelocity p (fun m ph => w m ph + Polynomial.C t * v m ph)
        (fun m ph => b m ph + Polynomial.C t * c m ph) =
      fun z x i => physicalVelocity p w b z x i + t * physicalVelocity p v c z x i := by
  funext z x i
  let r := depthCoordinate p z
  let modal (w b : DepthPolynomials) (m : Fin 3) (i : Fin 3) :=
    Stretching.modalVelocity p (responseBand.frequency m) (evaluateDepth w m r)
      (evaluateDepth (differentiateDepth w) m r) (evaluateDepth b m r) i
  simp only [physicalVelocity_eq_height]
  change physicalHeight p (fun m => modal (fun m ph => w m ph + C t * v m ph)
      (fun m ph => b m ph + C t * c m ph) m i) x =
    physicalHeight p (fun m => modal w b m i) x + t * physicalHeight p (fun m => modal v c m i) x
  have linear (m : Fin 3) (i : Fin 3) (ph : Fin 2) :
      modal (fun m ph => w m ph + C t * v m ph) (fun m ph => b m ph + C t * c m ph) m i ph =
      modal w b m i ph + t * modal v c m i ph := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [modal, Stretching.modalVelocity, Fin.lastCases_last, evaluateDepth, PiLp.toLp_apply,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    · fin_cases ph <;> simp [modal, Stretching.modalVelocity, horizontalCoefficient, phaseTurn_apply,
        evaluateDepth, differentiateDepth, derivative_add] <;> ring
  simp only [physicalHeight, bandHeight, height_apply, linear, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem realActiveProfile_zero (order : Order) (s : Sector) : realActiveProfile order 0 s = 0 := by
  funext m ph
  simp [realActiveProfile]

theorem realActiveProfile_add_scaled (order : Order) (u g : RealRate) (t : ℝ) (s : Sector) :
    realActiveProfile order (fun s m ph i => u s m ph i + t * g s m ph i) s =
      fun m ph => realActiveProfile order u s m ph + C t * realActiveProfile order g s m ph := by
  funext m ph
  unfold realActiveProfile
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [map_add, map_mul, map_zero] <;> ring

theorem activeVelocity_add_scaled (p : Parameters) (order : Order) (u g : RealRate) (t : ℝ) :
    activeVelocity p order (fun s m ph i => u s m ph i + t * g s m ph i) =
      fun z x i => activeVelocity p order u z x i + t * activeVelocity p order g z x i := by
  unfold activeVelocity
  simp only [realActiveProfile_add_scaled, physicalVelocity_add_scaled]

theorem activeVelocity_scale (p : Parameters) (order : Order) (g : RealRate) (t : ℝ) :
    activeVelocity p order (fun s m ph i => t * g s m ph i) =
      fun z x i => t * activeVelocity p order g z x i := by
  have h := activeVelocity_add_scaled p order 0 g t
  have zeroVelocity : activeVelocity p order 0 = 0 := by
    simp only [activeVelocity, realActiveProfile_zero, physicalVelocity_zero]
  simpa only [zeroVelocity, Pi.zero_apply, zero_add] using h

theorem activeVelocity_rational (p : Parameters) (order : Order) (rate : Rate) :
    activeVelocity p order (fun s m ph i => (rate s m ph i : ℝ)) =
      physicalVelocity p (realProfiles (activeProfile order rate .poloidal))
        (realProfiles (activeProfile order rate .transverse)) := by
  simp only [activeVelocity, realProfiles_activeProfile]

end
end Navier.FreeSurfaceResponseCurl.Projection
