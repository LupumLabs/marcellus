import Navier.FreeSurfaceResponseDetailBoundSource.WordMeaning
import Navier.FreeSurfaceResponseDetailBoundSource.ScaledShape
import Navier.FreeSurfaceResponseDetail.ExactComponents

/-! The five exact finite sums accumulated by the emitted reconstruction.
Discarded coefficients remain actual captured words; their partition contact is
a separate theorem for Capture.packet. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.ReconstructionTerms

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.observation_bound
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩

def slopeTerm (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (i : Fin 8) : ℝ :=
  ScaledShape.scaledJet i 1 Z S *
    (WordMeaning.scale bits * wordValue (entry words.transfer.discarded_poloidal i).val)

def thirdTerm (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (i : Fin 8) : ℝ :=
  ScaledShape.scaledJet i 3 Z S *
    (WordMeaning.scale bits * wordValue (entry words.transfer.discarded_poloidal i).val)

def oldRateTerm (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (i : Fin 8) : ℝ :=
  ScaledShape.scaledJet i 1 Z S *
    (WordMeaning.scale bits * ExactComponents.rateNumerator words.transfer.previous .poloidal i true)

def lostRateTerm (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (i : Fin 8) : ℝ :=
  if i.val < (entry words.transfer.source_surviving 0).val then
    if i.val < (entry words.transfer.target_surviving 0).val then 0 else oldRateTerm words bits Z S i
  else 0

def keptRateTerm (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (i : Fin 8) : ℝ :=
  if i.val < (entry words.transfer.source_surviving 0).val then
    if i.val < (entry words.transfer.target_surviving 0).val then oldRateTerm words bits Z S i else 0
  else 0

def newRateTerm (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (i : Fin 8) : ℝ :=
  if i.val < (entry words.successor.order 0).val then
    ScaledShape.scaledJet i 1 Z S *
      (WordMeaning.scale bits * ExactComponents.rateNumerator words.successor .poloidal i false)
  else 0

def partialSum (count : ℕ) (term : Fin 8 → ℝ) : ℝ :=
  ∑ i, if i.val < count then term i else 0

theorem partialSum_zero (term : Fin 8 → ℝ) : partialSum 0 term = 0 := by simp [partialSum]

theorem partialSum_next (term : Fin 8 → ℝ) (i : Fin 8) :
    partialSum (i.val + 1) term = partialSum i.val term + term i := by
  calc
    partialSum (i.val + 1) term = ∑ j : Fin 8,
        ((if j.val < i.val then term j else 0) + (if j = i then term i else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases same : j = i
      · subst j; simp
      · have different : j.val ≠ i.val := fun equality => same (Fin.ext equality)
        by_cases before : j.val < i.val
        · have beforeNext : j.val < i.val + 1 := by omega
          simp [same,before,beforeNext]
        · have afterNext : ¬j.val < i.val + 1 := by omega
          simp [same,before,afterNext]
    _ = partialSum i.val term + term i := by rw [Finset.sum_add_distrib]; simp [partialSum]

theorem partialSum_eight (term : Fin 8 → ℝ) : partialSum 8 term = ∑ i, term i := by
  apply Finset.sum_congr rfl
  intro i _
  exact if_pos i.isLt

structure JetsMeaning (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (output : kernel.Jets) : Prop where
  discarded_slope : (SharedArithmetic.intDenote output.discarded_slope : ℝ) = ∑ i, slopeTerm words bits Z S i
  discarded_third : (SharedArithmetic.intDenote output.discarded_third : ℝ) = ∑ i, thirdTerm words bits Z S i
  discarded_rate : (SharedArithmetic.intDenote output.discarded_rate : ℝ) = ∑ i, lostRateTerm words bits Z S i
  retained_rate : (SharedArithmetic.intDenote output.retained_rate : ℝ) = ∑ i, keptRateTerm words bits Z S i
  successor_rate : (SharedArithmetic.intDenote output.successor_rate : ℝ) = ∑ i, newRateTerm words bits Z S i

end
end Navier.FreeSurfaceResponseDetailBoundSource.ReconstructionTerms
