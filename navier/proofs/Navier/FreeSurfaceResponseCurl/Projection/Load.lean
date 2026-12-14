import Navier.FreeSurfaceResponseCurl.Projection.Gram
import Navier.FreeSurfaceResponseCurl.Transport.BalanceMomentum

/-! Exact convective load in each active divergence-free test direction. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Stretching Transport
open FreeSurfaceResponseDetail (Sector)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem normalizedMean_const_mul (p : Parameters) (c : ℝ) (f : Horizontal → ℝ) :
    normalizedMean p (fun x => c * f x) = c * normalizedMean p f :=
  patchMean_smul c (fun x => f (p.fundamental⁻¹ • x))

/-- The factor of `1/√2` in the signed kinetic load. The advective
derivative is in metres, and the depth moment is a volume mean. -/
def loadMoment (velocity : Modal) (gradient : ModalGradient) (test : Modal) : ℚ :=
  moment (-∑ i, ∑ j, triadFold (fun m ph => velocity m j ph)
    (fun m ph => gradient m i j ph) (fun m ph => test m i ph))

theorem kineticPair_convective_moment (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b testW testB : RatModes) :
    kineticPair p (physicalVelocity p (realProfiles testW) (realProfiles testB))
      (convectiveAcceleration (physicalVelocity p (realProfiles w) (realProfiles b))) =
    (Real.sqrt 2 / 2) * (loadMoment (velocityPolynomials h k₀ w b)
      (gradientPolynomials h k₀ w b) (velocityPolynomials h k₀ testW testB) : ℝ) := by
  let U := velocityPolynomials h k₀ w b
  let G := gradientPolynomials h k₀ w b
  let V := velocityPolynomials h k₀ testW testB
  let integrand : Polynomial ℚ := -∑ i, ∑ j, triadFold (fun m ph => U m j ph)
    (fun m ph => G m i j ph) (fun m ph => V m i ph)
  change columnMean p (fun z x => ∑ i, physicalVelocity p (realProfiles testW) (realProfiles testB) z x i *
    convectiveAcceleration (physicalVelocity p (realProfiles w) (realProfiles b)) z x i) =
    (Real.sqrt 2 / 2) * (moment integrand : ℝ)
  rw [columnMean_unitDepth, ← FreeSurfacePolynomial.integral_eval, ← intervalIntegral.integral_const_mul]
  congr 1
  funext r
  simp only [convectiveAcceleration, physicalVelocity_polynomials p h k₀ hh hk,
    physicalGradient_polynomials p h k₀ hh hk, depthCoordinate_at]
  let f (i j : Fin 3) (x : Horizontal) :=
    physicalHeight p (fun m => evaluateModal U r m j) x *
      physicalHeight p (fun m => evaluateModalGradient G r m i j) x *
        physicalHeight p (fun m => evaluateModal V r m i) x
  have expand : (fun x => ∑ i, physicalHeight p (fun m => evaluateModal V r m i) x *
      -∑ j, (physicalHeight p (fun m => evaluateModal U r m j) x *
        physicalHeight p (fun m => evaluateModalGradient G r m i j) x)) =
      (fun x => (-1 : ℝ) * ∑ i, ∑ j, f i j x) := by
    funext x
    simp only [neg_one_mul, mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [expand, normalizedMean_const_mul]
  have continuous (i j : Fin 3) : Continuous (f i j) :=
    ((physicalHeight_continuous _ _).mul (physicalHeight_continuous _ _)).mul
      (physicalHeight_continuous _ _)
  rw [normalizedMean_sum p _ (fun i => continuous_finsetSum _ fun j _ => continuous i j)]
  simp_rw [normalizedMean_sum p (f _) (continuous _)]
  have horizontal (i j : Fin 3) := physicalHeight_product_three_mean p
    (fun m => evaluateModal U r m j) (fun m => evaluateModalGradient G r m i j)
    (fun m => evaluateModal V r m i)
  simp_rw [f, horizontal]
  rw [Polynomial.eval_map]
  change _ = (Real.sqrt 2 / 2) * evalQ r integrand
  simp only [integrand, map_neg, map_sum, triadFold_map, evaluateModal, evaluateModalGradient,
    PiLp.toLp_apply, ← Finset.mul_sum, neg_one_mul, mul_neg]

def basisLoad (h k₀ : ℚ) (w b : RatModes) (s : Sector) (m : Fin 3) (ph : Fin 2)
    (i : Fin 8) : ℚ :=
  loadMoment (velocityPolynomials h k₀ w b) (gradientPolynomials h k₀ w b)
    (velocityPolynomials h k₀ (basisProfile s .poloidal m ph i) (basisProfile s .transverse m ph i))

theorem kineticPair_basis_convective (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b : RatModes) (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) :
    kineticPair p (basisVelocity p s m ph i)
      (convectiveAcceleration (physicalVelocity p (realProfiles w) (realProfiles b))) =
    (Real.sqrt 2 / 2) * (basisLoad h k₀ w b s m ph i : ℝ) :=
  kineticPair_convective_moment p h k₀ hh hk w b _ _

end
end Navier.FreeSurfaceResponseCurl.Projection
