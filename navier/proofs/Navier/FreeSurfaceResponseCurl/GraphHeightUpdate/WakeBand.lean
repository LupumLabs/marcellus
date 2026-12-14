import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Wake

/-! Orthogonality on the union of the source catalogue and generated support. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open GraphWindImpulse (Trajectory)
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def generatedBand (c : Trajectory) : Band (GeneratedWave c) where
  frequency := generatedFrequency
  distinct := fun _ _ same => Subtype.ext same
  noOpposite := fun k l => FreeSurfaceModeIndex.positive_neg_exclusive
    (generatedWave_positive k.2) (generatedWave_positive l.2)

private def heightFrequency (c : Trajectory) : Fin 3 ⊕ GeneratedWave c → Frequency :=
  Sum.elim responseBand.frequency generatedFrequency

private theorem heightFrequency_positive (c : Trajectory) (i : Fin 3 ⊕ GeneratedWave c) :
    FreeSurfaceModeIndex.Positive (heightFrequency c i).wavevector := by
  cases i with
  | inl m => exact (catalogue m).2
  | inr k => exact generatedWave_positive k.2

def heightBand (c : Trajectory) : Band (Fin 3 ⊕ GeneratedWave c) where
  frequency := heightFrequency c
  distinct := by
    intro i j same
    cases i with
    | inl m =>
      cases j with
      | inl n => exact congrArg Sum.inl (responseBand.distinct same)
      | inr k => exact (generatedWave_outsideCatalogue k.2 ⟨m, Or.inl same.symm⟩).elim
    | inr k =>
      cases j with
      | inl m => exact (generatedWave_outsideCatalogue k.2 ⟨m, Or.inl same⟩).elim
      | inr l => exact congrArg Sum.inr (Subtype.ext same)
  noOpposite := fun i j => FreeSurfaceModeIndex.positive_neg_exclusive
    (heightFrequency_positive c i) (heightFrequency_positive c j)

theorem impulse_eq_band (c : Trajectory) (x : Horizontal) :
    impulse c x = bandHeight (heightBand c)
      (Sum.elim (retainedInitialHeightPhases c) generatedInitialHeightPhases) (c.parameters.fundamental • x) := by
  rw [← retainedField_add_generatedField, retainedField_eq_phase, generatedInitial_height,
    bandHeight, Fintype.sum_sum_type, physicalHeight, bandHeight]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  change height (responseBand.frequency m).wavevector
    (phaseVector (spectrum c) (responseBand.frequency m).wavevector) (c.parameters.fundamental • x) =
      height (responseBand.frequency m).wavevector
        (retainedInitialHeightPhases c m) (c.parameters.fundamental • x)
  rw [retainedInitialHeightPhases_eq]

theorem JoinedStep.retainedGenerated_eq_band {first next : Trajectory} (wake : JoinedStep first next)
    (x : Horizontal) :
    wake.retainedSurface x + wake.generatedSurface x = bandHeight (heightBand first)
      (Sum.elim wake.retainedHeightPhases wake.generatedHeightPhases) (next.parameters.fundamental • x) := by
  rw [wake.retainedSurface_eq_phase, bandHeight, Fintype.sum_sum_type]
  rfl

private theorem band_mean_square {ι : Type*} [Fintype ι] (p : Parameters) (band : Band ι) (a : ι → PhaseVector) :
    normalizedMean p (fun x => bandHeight band a (p.fundamental • x) ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  simp only [normalizedMean, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]
  exact bandHeight_mean_square band a

theorem impulse_mean_square (c : Trajectory) :
    normalizedMean c.parameters (fun x => impulse c x ^ 2) =
      (∑ m, ‖retainedInitialHeightPhases c m‖ ^ 2) + ∑ k : GeneratedWave c, ‖generatedInitialHeightPhases k‖ ^ 2 := by
  simp_rw [impulse_eq_band]
  rw [band_mean_square, Fintype.sum_sum_type]
  rfl

theorem JoinedStep.following_mean_square {first next : Trajectory} (wake : JoinedStep first next) :
    normalizedMean next.parameters (fun x => (wake.retainedSurface x + wake.generatedSurface x) ^ 2) =
      (∑ m, ‖wake.retainedHeightPhases m‖ ^ 2) + ∑ k, ‖wake.generatedHeightPhases k‖ ^ 2 := by
  simp_rw [wake.retainedGenerated_eq_band]
  rw [band_mean_square, Fintype.sum_sum_type]
  rfl

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
