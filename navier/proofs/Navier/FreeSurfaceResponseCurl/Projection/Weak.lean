import Navier.FreeSurfaceResponseCurl.Projection.GramMatrix
import Navier.FreeSurfaceResponseCurl.Projection.WeakBasis

/-! Exact rational matrix residuals identify the kinetic Galerkin projection. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Sector)
open Stretching Transport
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- An exact residual check for every native active row. -/
def Fits (h k₀ : ℚ) (order : Order) (w b : RatModes) (rate : Rate) : Prop :=
  ∀ s m ph i, i.val < order s → matrixApply h k₀ order rate s m ph i = basisLoad h k₀ w b s m ph i

/-- The rational rate omits the common real triad factor `1/√2`. -/
def projectedAcceleration (p : Parameters) (order : Order) (rate : Rate) : SlabVelocity :=
  activeVelocity p order (fun s m ph i => (Real.sqrt 2 / 2) * (rate s m ph i : ℝ))

theorem kineticPair_basis_active (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (rate : RealRate) (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) :
    kineticPair p (basisVelocity p s m ph i) (activeVelocity p order rate) =
      ∑ j, (if j.val < order s then rate s m ph j else 0) * (gramEntry h k₀ s m i j : ℝ) := by
  rw [activeVelocity_eq_sum, kineticPair_sum_right p _ _ _ (indexedBasis_smooth p) (basisVelocity_smooth p s m ph i)]
  simp only [Fintype.sum_prod_type, indexedBasis, kineticPair_basis p h k₀ hh hk]
  rw [Finset.sum_eq_single s.index]
  · rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single ph]
      · simp [basisWeight]
      · intro ps _ diff
        simp [Ne.symm diff]
      · simp
    · intro n _ diff
      simp [Ne.symm diff]
    · simp
  · intro t _ diff
    have sectorNe : s ≠ basisSector t := by
      intro equal
      exact diff (by rw [equal, sectorIndex_basisSector])
    simp [sectorNe]
  · simp

theorem kineticPair_basis_projection (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (w b : RatModes) (rate : Rate) (fit : Fits h k₀ order w b rate)
    (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) (active : i.val < order s) :
    kineticPair p (basisVelocity p s m ph i) (projectedAcceleration p order rate) =
      kineticPair p (basisVelocity p s m ph i)
        (convectiveAcceleration (physicalVelocity p (realProfiles w) (realProfiles b))) := by
  rw [projectedAcceleration, kineticPair_basis_active p h k₀ hh hk,
    kineticPair_basis_convective p h k₀ hh hk, ← fit s m ph i active]
  simp only [matrixApply, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> push_cast <;> ring

/-- Every real test velocity of the active order satisfies the kinetic weak
equation. This tests the entire retained span and includes the open surface. -/
theorem kineticProjection (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (w b : RatModes) (rate : Rate) (fit : Fits h k₀ order w b rate)
    (test : RealRate) :
    kineticPair p (activeVelocity p order test) (projectedAcceleration p order rate) =
      kineticPair p (activeVelocity p order test)
        (convectiveAcceleration (physicalVelocity p (realProfiles w) (realProfiles b))) := by
  have projectedSmooth : SmoothVelocity (projectedAcceleration p order rate) :=
    activeVelocity_smooth p order _
  rw [activeVelocity_eq_sum p order test,
    kineticPair_sum_left p _ _ _ (indexedBasis_smooth p) projectedSmooth,
    kineticPair_sum_left p _ _ _ (indexedBasis_smooth p)
      (acceleration_smooth (physicalVelocity_smooth p _ _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨s, m, ph, i⟩
  by_cases active : i.val < order (basisSector s)
  · rw [indexedBasis, kineticPair_basis_projection p h k₀ hh hk order w b rate fit _ m ph i active]
  · simp [basisWeight, active]

/-- Each projected mode is incompressible for every depth and horizontal point. -/
theorem projectedAcceleration_divergence_zero (p : Parameters) (order : Order) (rate : Rate)
    (z : ℝ) (x : Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal) :
    (∑ i, cartesianGradient (projectedAcceleration p order rate) z x i i) = 0 :=
  physicalVelocity_divergence_zero p _ _ z x

end
end Navier.FreeSurfaceResponseCurl.Projection
