import Navier.FreeSurfaceResponseDetailBoundSource.ReconstructionTerms
import Navier.FreeSurfaceResponseDetailBoundSource.Context

/-! Interpretation of the five produced sums in the existing finite physical
observation. Actual capture ancestry supplies discarded-word authenticity. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.JetPhysical

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open ReconstructionTerms
open free_surface.response.observation_bound
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩
private theorem zeroIndex : (0 : Fin (2#usize).val).val = 0 := by decide

theorem scaled_slope (i : Fin 8) (Z S : ℝ) (nonzero : S ≠ 0) :
    ScaledShape.scaledJet i 1 Z S = 5040 * S^8 * FiniteObservation.slope 8 (Z/S) i := by
  have equation := ScaledShape.scaledJet_eq i 1 (Or.inl rfl) Z S nonzero
  simpa only [FiniteObservation.slope,IntegratedLegendre.poloidal_first_eight,
    Function.iterate_one,Function.comp_apply] using equation

theorem scaled_third (i : Fin 8) (Z S : ℝ) (nonzero : S ≠ 0) :
    ScaledShape.scaledJet i 3 Z S = 5040 * S^8 * FiniteObservation.third 8 (Z/S) i := by
  have equation := ScaledShape.scaledJet_eq i 3 (Or.inr rfl) Z S nonzero
  simpa only [FiniteObservation.third,IntegratedLegendre.poloidal_first_eight,
    Function.iterate_succ_apply,Function.iterate_zero,Function.id_def] using equation

theorem sum_slope (values : Fin 8 → ℝ) (bits : U32) (Z S : ℝ)
    (scale : WordMeaning.scale bits = S) (nonzero : S ≠ 0) :
    (∑ i, ScaledShape.scaledJet i 1 Z S * (WordMeaning.scale bits * values i)) =
      5040 * S^9 * ExactComponents.slopeJet (Z/S) values := by
  simp_rw [scaled_slope _ Z S nonzero,scale]
  unfold ExactComponents.slopeJet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_third (values : Fin 8 → ℝ) (bits : U32) (Z S : ℝ)
    (scale : WordMeaning.scale bits = S) (nonzero : S ≠ 0) :
    (∑ i, ScaledShape.scaledJet i 3 Z S * (WordMeaning.scale bits * values i)) =
      5040 * S^9 * ExactComponents.thirdJet (Z/S) values := by
  simp_rw [scaled_third _ Z S nonzero,scale]
  unfold ExactComponents.thirdJet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem current_iff (words : DetailPressureWords) (context : Context.ContextMeaning words) (i : Fin 8) :
    current words.transfer .poloidal i ↔ i.val < (entry words.transfer.source_surviving 0).val := by
  have bounds := context.survivors 0
  simp only [Context.SurvivorAt,entry,Fin.val_zero] at bounds
  simp only [current,Sector.index,entry,zeroIndex,Fin.val_zero]
  omega

theorem kept_iff (words : DetailPressureWords) (context : Context.ContextMeaning words) (i : Fin 8) :
    kept words.transfer .poloidal i ↔
      i.val < (entry words.transfer.source_surviving 0).val ∧ i.val < (entry words.transfer.target_surviving 0).val := by
  have bounds := context.survivors 0
  simp only [Context.SurvivorAt,entry,Fin.val_zero] at bounds
  rw [kept,current_iff words context i]
  simp only [Sector.index,entry,zeroIndex,Fin.val_zero]
  omega

theorem lost_iff (words : DetailPressureWords) (context : Context.ContextMeaning words) (i : Fin 8) :
    lost words.transfer .poloidal i ↔
      i.val < (entry words.transfer.source_surviving 0).val ∧ ¬i.val < (entry words.transfer.target_surviving 0).val := by
  have bounds := context.survivors 0
  simp only [Context.SurvivorAt,entry,Fin.val_zero] at bounds
  rw [lost,current_iff words context i]
  simp only [Sector.index,entry,zeroIndex,Fin.val_zero]
  omega

structure Meaning (words : DetailPressureWords) (S r : ℝ) (output : kernel.Jets) : Prop where
  discarded_slope : (SharedArithmetic.intDenote output.discarded_slope : ℝ) =
    5040*S^9 * ExactComponents.discardedSlope words.transfer r
  discarded_third : (SharedArithmetic.intDenote output.discarded_third : ℝ) =
    5040*S^9 * ExactComponents.discardedThird words.transfer r
  discarded_rate : (SharedArithmetic.intDenote output.discarded_rate : ℝ) =
    5040*S^9 * ExactComponents.discardedRateJet words.transfer r
  retained_rate : (SharedArithmetic.intDenote output.retained_rate : ℝ) =
    5040*S^9 * ExactComponents.keptRateJet words.transfer r
  successor_rate : (SharedArithmetic.intDenote output.successor_rate : ℝ) =
    5040*S^9 * ExactComponents.successorRateJet words.successor r

theorem captured (words : DetailPressureWords) (context : Context.ContextMeaning words)
    (transfer : Transfer) (mode : Fin 3) (phase : Fin 2)
    (capture : words.transfer = Navier.FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase)
    (bits : U32) (Z S : ℝ) (scale : WordMeaning.scale bits = S) (output : kernel.Jets)
    (produced : ReconstructionTerms.JetsMeaning words bits Z S output) : Meaning words S (Z/S) output := by
  have nonzero : S ≠ 0 := by rw [←scale]; exact (WordMeaning.scale_positive bits).ne'
  have discarded : ∀ i : Fin 8, wordValue (entry words.transfer.discarded_poloidal i).val =
      mask (lost words.transfer .poloidal) (decoded (endpointWords words.transfer.previous .poloidal)) i := by
    intro i
    rw [capture]
    have contact := captured_discarded transfer mode phase .poloidal i
    simp only [sectorDiscarded,cell_endpoint,mask,decoded] at contact ⊢
    exact contact
  constructor
  · rw [produced.discarded_slope]
    simp_rw [slopeTerm,discarded]
    exact sum_slope _ bits Z S scale nonzero
  · rw [produced.discarded_third]
    simp_rw [thirdTerm,discarded]
    exact sum_third _ bits Z S scale nonzero
  · rw [produced.discarded_rate]
    unfold ExactComponents.discardedRateJet
    rw [←sum_slope (mask (lost words.transfer .poloidal)
      (fun i => ExactComponents.rateNumerator words.transfer.previous .poloidal i true)) bits Z S scale nonzero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases source : i.val < (entry words.transfer.source_surviving 0).val
    all_goals by_cases target : i.val < (entry words.transfer.target_surviving 0).val
    all_goals simp [lostRateTerm,oldRateTerm,mask,lost_iff words context i,source,target]
  · rw [produced.retained_rate]
    unfold ExactComponents.keptRateJet
    rw [←sum_slope (mask (kept words.transfer .poloidal)
      (fun i => ExactComponents.rateNumerator words.transfer.previous .poloidal i true)) bits Z S scale nonzero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases source : i.val < (entry words.transfer.source_surviving 0).val
    all_goals by_cases target : i.val < (entry words.transfer.target_surviving 0).val
    all_goals simp [keptRateTerm,oldRateTerm,mask,kept_iff words context i,source,target]
  · rw [produced.successor_rate]
    unfold ExactComponents.successorRateJet
    rw [←sum_slope (fun i => if i.val < (entry words.successor.order 0).val then
      ExactComponents.rateNumerator words.successor .poloidal i false else 0) bits Z S scale nonzero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases active : i.val < (entry words.successor.order 0).val
    all_goals simp [newRateTerm,active]

end
end Navier.FreeSurfaceResponseDetailBoundSource.JetPhysical
