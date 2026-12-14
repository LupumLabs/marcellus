import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Load

/-! The native split endpoint uses inverse-root-two velocity coefficients.
Its energy calculation traverses the Cartesian profiles independently of
the two exact mass solves. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponse
open Projection Transport
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical realRadical_apply)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def FitsNativeSolve (ρ h k₀ : ℚ) (order : Order) (load : BasisIndex → Radical)
    (a b : Rate) : Prop :=
  ∀ k, activeIndex order k →
    let (s, m, ph, i) := k
    matrixApply h k₀ order a (basisSector s) m ph i = (load k).re / (ρ * h) ∧
    matrixApply h k₀ order b (basisSector s) m ph i = (2 * (load k).im) / (ρ * h)

theorem FitsNativeSolve.fitsMassRows {ρ h k₀ : ℚ} {order : Order} {load : BasisIndex → Radical}
    {a b : Rate} (fits : FitsNativeSolve ρ h k₀ order load a b) (scale : ρ * h ≠ 0) :
    FitsMassRows ρ h k₀ order (toRadicalRate a b) load := by
  rw [fitsMassRows_inverseRootTwo_iff]
  rintro ⟨s, m, ph, i⟩ active
  have row := fits (s, m, ph, i) active
  simp only [massLimb]
  obtain ⟨ra, rb⟩ := row
  rw [ra, rb]
  constructor <;> rw [← mul_div_assoc, mul_comm (ρ * h), mul_div_cancel_right₀ _ scale]

@[simp] theorem toRadicalRate_zero (a : Rate) : toRadicalRate a 0 = rationalRate a := by
  funext s m ph i
  apply QuadraticAlgebra.ext <;> simp [toRadicalRate, rationalRate]

theorem toRadicalRate_add_rational (u a b : Rate) :
    rationalRate u + toRadicalRate a b = toRadicalRate (u + a) b := by
  funext s m ph i
  apply QuadraticAlgebra.ext <;> simp [toRadicalRate, rationalRate]

theorem impulseWork_limbs (order : Order) (load : BasisIndex → Radical) (a b : Rate) :
    radicalAction order load (toRadicalRate a b) =
      ∑ k : BasisIndex,
        let (s, m, ph, i) := k
        let u := a (basisSector s) m ph i
        let v := b (basisSector s) m ph i
        if i.val < order (basisSector s) then
          (⟨(load k).re * u + (load k).im * v, (load k).im * u + (load k).re * v / 2⟩ : Radical)
        else 0 := by
  unfold radicalAction
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨s, m, ph, i⟩
  dsimp only
  split_ifs
  · apply QuadraticAlgebra.ext <;>
      simp only [toRadicalRate, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  · rfl

/-- Normalized horizontal and depth mean of the Cartesian dot product,
as computed from the original rational profile polynomials. -/
def cartesianInnerQ (h k₀ : ℚ) (order : Order) (u v : Rate) : ℚ :=
  modalPairMoment
    (velocityPolynomials h k₀ (activeProfile order u .poloidal) (activeProfile order u .transverse))
    (velocityPolynomials h k₀ (activeProfile order v .poloidal) (activeProfile order v .transverse))

theorem cartesianInnerQ_denotes (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (u v : Rate) :
    kineticPair p (activeVelocity p order (fun s m ph i => (u s m ph i : ℝ)))
        (activeVelocity p order (fun s m ph i => (v s m ph i : ℝ))) =
      (cartesianInnerQ h k₀ order u v : ℝ) := by
  have velocity (rate : Rate) :
      activeVelocity p order (fun s m ph i => (rate s m ph i : ℝ)) =
        fun z x i => physicalHeight p (fun m => evaluateModal
          (velocityPolynomials h k₀ (activeProfile order rate .poloidal)
            (activeProfile order rate .transverse)) (depthCoordinate p z) m i) x := by
    rw [activeVelocity_rational]
    funext z x i
    exact physicalVelocity_polynomials p h k₀ hh hk _ _ z x i
  rw [velocity u, velocity v, physical_modal_pair_moment]
  rfl

def nativeReferenceKinetic (ρ h k₀ : ℚ) (order : Order) (a b : Rate) : Radical :=
  let aa := cartesianInnerQ h k₀ order a a
  let bb := cartesianInnerQ h k₀ order b b
  let ab := cartesianInnerQ h k₀ order a b
  algebraMap ℚ Radical (ρ * h / 2) * ⟨aa + bb / 2, ab⟩

theorem nativeReferenceKinetic_denotes (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order) (a b : Rate) :
    realRadical (nativeReferenceKinetic ρ h k₀ order a b) =
      slabKineticEnergy p (activeVelocity p order (realRate (toRadicalRate a b))) := by
  let A : RealRate := fun s m ph i => (a s m ph i : ℝ)
  let B : RealRate := fun s m ph i => (b s m ph i : ℝ)
  let r := Continuation.inverseRootTwo
  let R : RealRate := fun s m ph i => A s m ph i + r * B s m ph i
  have velocity : realRate (toRadicalRate a b) = R := by
    funext s m ph i
    rw [realRate_toRadicalRate]
    rfl
  have pair (u v : Rate) :
      massPair p (activeVelocity p order (fun s m ph i => (u s m ph i : ℝ)))
          (activeVelocity p order (fun s m ph i => (v s m ph i : ℝ))) =
        (ρ : ℝ) * h * (cartesianInnerQ h k₀ order u v : ℝ) := by
    rw [massPair, cartesianInnerQ_denotes p h k₀ hh hk, hρ, hh]
  have factor : r * 2 = Real.sqrt 2 := by
    dsimp [r, Continuation.inverseRootTwo]
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
    exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [velocity, slabKineticEnergy]
  change _ = massPair p (activeVelocity p order R)
    (activeVelocity p order (fun s m ph i => A s m ph i + r * B s m ph i)) / 2
  rw [massPair_add_scaled_right p order R A B r,
    massPair_comm p (activeVelocity p order R) (activeVelocity p order A),
    massPair_comm p (activeVelocity p order R) (activeVelocity p order B)]
  change _ =
    (massPair p (activeVelocity p order A) (activeVelocity p order (fun s m ph i => A s m ph i + r * B s m ph i)) +
      r * massPair p (activeVelocity p order B) (activeVelocity p order (fun s m ph i => A s m ph i + r * B s m ph i))) / 2
  rw [massPair_add_scaled_right p order A A B r, massPair_add_scaled_right p order B A B r,
    massPair_comm p (activeVelocity p order B) (activeVelocity p order A)]
  simp only [nativeReferenceKinetic, map_mul, AlgHom.commutes, realRadical_apply,
    Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, A, B, pair]
  change (↑(ρ * h / 2 : ℚ) : ℝ) * _ = _
  push_cast
  rw [← factor]
  ring_nf
  rw [show r ^ 2 = (1 / 2 : ℝ) from Continuation.inverseRootTwo_sq]
  ring

theorem nativeReferenceKinetic_eq_gram (p : Parameters) (ρ h k₀ : ℚ)
    (hρ : (ρ : ℝ) = p.physical.1.density) (hh : (h : ℝ) = p.physical.1.depth)
    (hk : (k₀ : ℝ) = p.fundamental) (order : Order) (a b : Rate) :
    nativeReferenceKinetic ρ h k₀ order a b =
      nativeKineticEnergy ρ h k₀ order (toRadicalRate a b) := by
  apply GraphFlux.ExactSpectrum.realRadical_injective
  rw [nativeReferenceKinetic_denotes p ρ h k₀ hρ hh hk, realRadical_kineticEnergy p ρ h k₀ hρ hh hk]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
