import Navier.FreeSurfaceResponseCurl.Continuation.KickField

/-! Three rational Galerkin solves recover the full convection of a carried field. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Projection Stretching Transport
open Navier.Semantics.FreeSurfaceHorizontalRealization (Horizontal)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The same kinetic mass solve at the rational, radical, and sum inputs.
Each output omits the common inverse-square-root-of-two triad factor. -/
structure KickRates where
  atRational : Rate
  atRadical : Rate
  atSum : Rate

def FitsRate (h k₀ : ℚ) (order : Order) (input rate : Rate) : Prop :=
  Fits h k₀ order (activeProfile order input .poloidal) (activeProfile order input .transverse) rate

structure KickRates.Fits (h k₀ : ℚ) (order : Order) (a b : Rate) (g : KickRates) : Prop where
  rational : FitsRate h k₀ order a g.atRational
  radical : FitsRate h k₀ order b g.atRadical
  sum : FitsRate h k₀ order (a + b) g.atSum

/-- Divide the mixed triad by two, one factor from the input and one
from the orthonormal phase product. -/
def KickRates.rational (g : KickRates) : Rate :=
  durationRate (1 / 2) (g.atSum + durationRate (-1) (g.atRational + g.atRadical))

def KickRates.radical (g : KickRates) : Rate :=
  g.atRational + durationRate (1 / 2) g.atRadical

def KickRates.acceleration (p : Parameters) (order : Order) (g : KickRates) : SlabVelocity :=
  phaseVelocity p order g.rational g.radical

def secondKickVelocity (p : Parameters) (order : Order) (dt : ℚ) (a b : Rate) (g : KickRates) :
    SlabVelocity :=
  phaseVelocity p order (a + durationRate dt g.rational) (b + durationRate dt g.radical)

def resetKickVelocity (p : Parameters) (order : Order) (dt : ℚ) (a rate : Rate) : SlabVelocity :=
  phaseVelocity p order a (durationRate dt rate)

theorem secondKickVelocity_eq (p : Parameters) (order : Order) (dt : ℚ) (a b : Rate) (g : KickRates) :
    secondKickVelocity p order dt a b g = fun z x i =>
      phaseVelocity p order a b z x i + (dt : ℝ) * g.acceleration p order z x i :=
  phaseVelocity_add_scaled p order a b g.rational g.radical dt

theorem resetKickVelocity_eq (p : Parameters) (order : Order) (dt : ℚ) (a rate : Rate) :
    resetKickVelocity p order dt a rate = fun z x i =>
      rationalVelocity p order a z x i + (dt : ℝ) * projectedAcceleration p order rate z x i := by
  rw [resetKickVelocity, phaseVelocity_eq, rationalVelocity_durationRate, projectedAcceleration_eq_scaled]
  funext z x i
  unfold inverseRootTwo
  ring

private def polarizationWeights : Fin 3 → ℝ :=
  ![1 - inverseRootTwo, 1 / 2 - inverseRootTwo, inverseRootTwo]

private def polarized (a b sum : SlabVelocity) : SlabVelocity :=
  fun z x i => ∑ k, polarizationWeights k * (![a, b, sum] : Fin 3 → SlabVelocity) k z x i

private theorem polarized_eq (a b sum : SlabVelocity) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    polarized a b sum z x i = (1 - inverseRootTwo) * a z x i +
      (1 / 2 - inverseRootTwo) * b z x i + inverseRootTwo * sum z x i := by
  simp [polarized, polarizationWeights, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, add_assoc]

private theorem gradient_add_scaled {u v : SlabVelocity} (hu : SmoothVelocity u) (hv : SmoothVelocity v)
    (t z : ℝ) (x : Horizontal) (i j : Fin 3) :
    cartesianGradient (fun z x i => u z x i + t * v z x i) z x i j =
      cartesianGradient u z x i j + t * cartesianGradient v z x i j := by
  let step : SlabVelocity := fun z x i => u z x i + t * v z x i
  have du := (hu i).differentiable (by simp)
  have dv := (hv i).differentiable (by simp)
  have ds := (add_scaled_smooth hu hv t i).differentiable (by simp)
  change cartesianGradient step z x i j = _
  rw [gradient_eq_derivative step i j z x ds, gradient_eq_derivative u i j z x du,
    gradient_eq_derivative v i j z x dv]
  let q := position z x
  exact (coordinateDerivative_hasDerivAt ds j q).unique
    ((coordinateDerivative_hasDerivAt du j q).add ((coordinateDerivative_hasDerivAt dv j q).const_mul t))

private theorem convection_polarized {a b : SlabVelocity} (sa : SmoothVelocity a) (sb : SmoothVelocity b) :
    convectiveAcceleration (fun z x i => a z x i + inverseRootTwo * b z x i) =
      polarized (convectiveAcceleration a) (convectiveAcceleration b)
        (convectiveAcceleration (fun z x i => a z x i + b z x i)) := by
  have gradientSum (z : ℝ) (x : Horizontal) (i j : Fin 3) :
      cartesianGradient (fun z x i => a z x i + b z x i) z x i j =
        cartesianGradient a z x i j + cartesianGradient b z x i j := by
    simpa only [one_mul] using gradient_add_scaled sa sb 1 z x i j
  funext z x i
  simp only [polarized_eq, convectiveAcceleration, gradient_add_scaled sa sb, gradientSum,
    ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination -b z x j * cartesianGradient b z x i j * inverseRootTwo_sq

private theorem projected_polarized (p : Parameters) (order : Order) (g : KickRates) :
    g.acceleration p order =
      polarized (projectedAcceleration p order g.atRational) (projectedAcceleration p order g.atRadical)
        (projectedAcceleration p order g.atSum) := by
  simp only [KickRates.acceleration, phaseVelocity_eq, KickRates.rational, KickRates.radical,
    rationalVelocity_durationRate, rationalVelocity_add, projectedAcceleration_eq_scaled,
    show (Real.sqrt 2)⁻¹ = inverseRootTwo from rfl]
  funext z x i
  simp only [polarized_eq, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg]
  linear_combination (rationalVelocity p order g.atRational z x i +
    rationalVelocity p order g.atRadical z x i -
    rationalVelocity p order g.atSum z x i) * inverseRootTwo_sq

private theorem kineticPair_polarized (p : Parameters) {test a b sum : SlabVelocity}
    (st : SmoothVelocity test) (sa : SmoothVelocity a) (sb : SmoothVelocity b) (ss : SmoothVelocity sum) :
    kineticPair p test (polarized a b sum) =
      (1 - inverseRootTwo) * kineticPair p test a +
        (1 / 2 - inverseRootTwo) * kineticPair p test b + inverseRootTwo * kineticPair p test sum := by
  have smooth (k : Fin 3) : SmoothVelocity ((![a, b, sum] : Fin 3 → SlabVelocity) k) := by
    fin_cases k
    · exact sa
    · exact sb
    · exact ss
  unfold polarized
  rw [kineticPair_sum_right p polarizationWeights _ test smooth st]
  simp [polarizationWeights, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, add_assoc]

/-- An exact solve on one rational input gives its physical kinetic weak projection. -/
theorem kineticProjection_of_fitsRate (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (a rate : Rate) (fit : FitsRate h k₀ order a rate) (test : RealRate) :
    kineticPair p (activeVelocity p order test) (projectedAcceleration p order rate) =
      kineticPair p (activeVelocity p order test) (convectiveAcceleration (rationalVelocity p order a)) := by
  rw [rationalVelocity, activeVelocity_rational]
  exact kineticProjection p h k₀ hh hk order _ _ rate fit test

/-- The full second convection rate is the kinetic weak projection of the
carried velocity, with every active real velocity admitted as a test field. -/
theorem secondKick_kineticProjection (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (a b : Rate) (g : KickRates) (fit : g.Fits h k₀ order a b) (test : RealRate) :
    kineticPair p (activeVelocity p order test) (g.acceleration p order) =
      kineticPair p (activeVelocity p order test) (convectiveAcceleration (phaseVelocity p order a b)) := by
  have st := activeVelocity_smooth p order test
  have sa := rationalVelocity_smooth p order a
  have sb := rationalVelocity_smooth p order b
  have projectedSmooth (rate : Rate) : SmoothVelocity (projectedAcceleration p order rate) :=
    activeVelocity_smooth p order _
  rw [projected_polarized, kineticPair_polarized p st (projectedSmooth g.atRational)
    (projectedSmooth g.atRadical) (projectedSmooth g.atSum)]
  rw [kineticProjection_of_fitsRate p h k₀ hh hk order a _ fit.rational,
    kineticProjection_of_fitsRate p h k₀ hh hk order b _ fit.radical,
    kineticProjection_of_fitsRate p h k₀ hh hk order (a + b) _ fit.sum,
    rationalVelocity_add, phaseVelocity_eq, convection_polarized sa sb]
  have ss := add_scaled_smooth sa sb 1
  simp only [one_mul] at ss
  exact (kineticPair_polarized p st (acceleration_smooth sa) (acceleration_smooth sb) (acceleration_smooth ss)).symm

end
end Navier.FreeSurfaceResponseCurl.Continuation
