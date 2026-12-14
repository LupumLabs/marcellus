import Navier.FreeSurfaceResponseCurl.Projection.WeakPair
import Navier.FreeSurfaceResponseCurl.Projection.StepBasis

/-! A finite linear combination represents every test in the active basis. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse
open FreeSurfaceResponseDetail (Sector)
open Transport
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev BasisIndex := Fin 2 × Fin 3 × Fin 2 × Fin 8

def basisSector (s : Fin 2) : Sector := if s = 0 then .poloidal else .transverse

@[simp] theorem basisSector_index (s : Sector) : basisSector s.index = s := by cases s <;> decide

@[simp] theorem sectorIndex_basisSector (s : Fin 2) : (basisSector s).index = s := by
  fin_cases s <;> decide

def basisWeight (order : Order) (rate : RealRate) (k : BasisIndex) : ℝ :=
  let (s, m, ph, i) := k
  if i.val < order (basisSector s) then rate (basisSector s) m ph i else 0

def indexedBasis (p : Parameters) (k : BasisIndex) : SlabVelocity :=
  let (s, m, ph, i) := k
  basisVelocity p (basisSector s) m ph i

private def profileOfIndex (s : Sector) (k : BasisIndex) : DepthPolynomials :=
  let (t, m, ph, i) := k
  realProfiles (basisProfile (basisSector t) s m ph i)

private theorem realActiveProfile_sum (order : Order) (rate : RealRate) (s : Sector) :
    realActiveProfile order rate s = fun m ph => ∑ k : BasisIndex,
      C (basisWeight order rate k) * profileOfIndex s k m ph := by
  funext m ph
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s.index]
  · rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single ph]
      · unfold realActiveProfile
        apply Finset.sum_congr rfl
        intro i _
        have shape : (Stretching.shapeQ s i).map (algebraMap ℚ ℝ) = FreeSurfaceResponseDetail.shape s i :=
          Stretching.shapeQ_map s i
        simp [basisWeight, profileOfIndex, realProfiles, basisProfile, shape]
      · intro ps _ diff
        simp [profileOfIndex, realProfiles, basisProfile, Ne.symm diff]
      · simp
    · intro n _ diff
      simp [profileOfIndex, realProfiles, basisProfile, Ne.symm diff]
    · simp
  · intro t _ diff
    have sectorNe : s ≠ basisSector t := by
      intro equal
      exact diff (by rw [equal, sectorIndex_basisSector])
    simp [profileOfIndex, realProfiles, basisProfile, sectorNe]
  · simp

private theorem physicalVelocity_weightedSum {ι : Type} [DecidableEq ι] (p : Parameters)
    (weight : ι → ℝ) (w b : ι → DepthPolynomials) (s : Finset ι) :
    physicalVelocity p (fun m ph => ∑ k ∈ s, C (weight k) * w k m ph)
      (fun m ph => ∑ k ∈ s, C (weight k) * b k m ph) =
    fun z x i => ∑ k ∈ s, weight k * physicalVelocity p (w k) (b k) z x i := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change physicalVelocity p 0 0 = (0 : SlabVelocity)
      exact physicalVelocity_zero p
  | insert k s fresh ih =>
      simp only [Finset.sum_insert fresh]
      have hW : (fun m ph => C (weight k) * w k m ph + ∑ l ∈ s, C (weight l) * w l m ph) =
          (fun m ph => (∑ l ∈ s, C (weight l) * w l m ph) + C (weight k) * w k m ph) := by
        funext m ph
        exact add_comm _ _
      have hB : (fun m ph => C (weight k) * b k m ph + ∑ l ∈ s, C (weight l) * b l m ph) =
          (fun m ph => (∑ l ∈ s, C (weight l) * b l m ph) + C (weight k) * b k m ph) := by
        funext m ph
        exact add_comm _ _
      rw [hW, hB, physicalVelocity_add_scaled, ih]
      funext z x i
      exact add_comm _ _

theorem activeVelocity_eq_sum (p : Parameters) (order : Order) (rate : RealRate) :
    activeVelocity p order rate = fun z x i => ∑ k, basisWeight order rate k * indexedBasis p k z x i := by
  simp only [activeVelocity, realActiveProfile_sum]
  exact physicalVelocity_weightedSum p (basisWeight order rate) (profileOfIndex .poloidal)
    (profileOfIndex .transverse) Finset.univ

theorem indexedBasis_smooth (p : Parameters) (k : BasisIndex) : SmoothVelocity (indexedBasis p k) :=
  basisVelocity_smooth p _ _ _ _

end
end Navier.FreeSurfaceResponseCurl.Projection
