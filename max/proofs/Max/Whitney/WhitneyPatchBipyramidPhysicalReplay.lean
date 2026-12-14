import Max.Whitney.WhitneyPatchBipyramidMesh
import Max.Whitney.WhitneyPatchPhysicalSoundness

/-! The attained squared-curl minimum for the bipyramid's signed physical work. -/

namespace Max.WhitneyPatchBipyramidPhysicalReplay

open AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalSoundness
open WhitneyPatchMeshAssembly WorkCurlBudget
open WhitneyPatchBipyramid (target child certificate attained_calibration)
open WhitneyPatchBipyramidData (adjoint covector probe tick sourceCoefficients targetEnergy row col)
open WhitneyPatchBipyramidMesh (sourceFrame targetFrame targetMesh)

set_option autoImplicit false
set_option maxRecDepth 8192

noncomputable section

/-- The one original signed work test in the registered target edge order. -/
def physicalTests (_ : Unit) (e : Fin 5) : ℝ := (probe e : ℝ)

/-- Physical source work on the certified common refinement. -/
def originalSignedWork : Unit → ℝ :=
  sourceIntegral sourceFrame targetFrame physicalTests (fun e => (sourceCoefficients e : ℝ)) tick

private theorem tick_pos : 0 < (tick : ℝ) := by norm_num [WhitneyPatchBipyramidData.tick]

private def targetAction : (Fin 5 → ℝ) →ₗ[ℝ] (Unit → ℝ) :=
  targetWork targetFrame physicalTests Finset.univ tick

private def tableAction : (Fin 5 → ℝ) →ₗ[ℝ] (Unit → ℝ) :=
  LinearMap.pi fun _ => ∑ e,
    (WhitneyPatchBipyramidData.targetWork e : ℝ) • LinearMap.proj e

private def curlGram : LinearMap.BilinForm ℝ (Fin 5 → ℝ) :=
  patchCurlForm target targetFrame.incident Finset.univ tick

private def optimum (e : Fin 5) : ℝ := (adjoint e : ℝ)

private def multiplier : (Unit → ℝ) →ₗ[ℝ] ℝ := (covector : ℝ) • LinearMap.proj ()

/-- The physically integrated source moment is the original signed datum. -/
theorem original_signed_work_eq : originalSignedWork = fun _ => (25 / 32 : ℝ) := by
  rw [originalSignedWork, ← certified_source_work targetFrame physicalTests tick certificate
    sourceFrame (fun e => (sourceCoefficients e : ℝ)) tick_pos]
  funext r
  rw [originalWork_apply]
  have checked : tick * ∑ i : Fin 6, ∑ j : Fin 6, ∑ e : Fin 5, ∑ f : Fin 5,
      probe f * crossWorkQ sourceFrame targetFrame child row col i j e f * sourceCoefficients e =
        25 / 32 := by decide +kernel
  simpa only [physicalTests, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) checked

private theorem work_entry (e : Fin 5) (r : Unit) :
    targetAction (Pi.single e 1) r = (WhitneyPatchBipyramidData.targetWork e : ℝ) := by
  have checked : ∀ e, tick * (∑ c : Fin 6, ∑ f : Fin 5, probe f * cellWorkQ targetFrame c f e) =
      WhitneyPatchBipyramidData.targetWork e := by decide +kernel
  simpa [targetAction, targetWork_apply, physicalTests, Pi.single_apply, mul_ite,
    Rat.cast_mul, Rat.cast_sum] using congrArg (fun q : ℚ => (q : ℝ)) (checked e)

private theorem target_action_eq : targetAction = tableAction := by
  apply (Pi.basisFun ℝ (Fin 5)).ext
  intro e
  funext r
  simp [Pi.basisFun_apply, work_entry, tableAction, LinearMap.sum_apply, LinearMap.smul_apply,
    Pi.single_apply, mul_ite]

private theorem curl_gram_eq :
    curlGram = Matrix.toBilin' (fun i j => (targetEnergy i j : ℝ)) := by
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Fin 5))
  intro e f
  have checked : ∀ e f, (∑ c : Fin 6, volumeQ (target c) / tick *
      (curlColumnQ (target c) (targetFrame.incident c e) ⬝ᵥ
        curlColumnQ (target c) (targetFrame.incident c f))) = targetEnergy e f := by decide +kernel
  simp only [Pi.basisFun_apply, Matrix.toBilin'_single, curlGram, patchCurlForm_entry]
  simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_div] using
    congrArg (fun q : ℚ => (q : ℝ)) (checked e f)

private theorem equilibrium : Equilibrated curlGram LinearMap.id targetAction optimum multiplier := by
  apply (equilibrated_iff_on_basis (Pi.basisFun ℝ (Fin 5))).mpr
  intro e
  simp only [LinearMap.id_apply, Pi.basisFun_apply]
  change curlGram optimum (Pi.single e 1) =
    (covector : ℝ) * targetAction (Pi.single e 1) ()
  rw [work_entry, curl_gram_eq, Matrix.toBilin'_apply]
  have checked : ∀ e, (∑ f, adjoint f * targetEnergy f e) =
      covector * WhitneyPatchBipyramidData.targetWork e := by decide +kernel
  simpa [optimum, Pi.single_apply, mul_ite, Rat.cast_sum, Rat.cast_mul] using
    congrArg (fun q : ℚ => (q : ℝ)) (checked e)

private theorem work_attained : targetAction optimum = originalSignedWork := by
  rw [target_action_eq, original_signed_work_eq]
  funext r
  have checked := attained_calibration.2.1.trans (by decide +kernel :
    WhitneyPatchBipyramidData.originalWork = 25 / 32)
  simpa [tableAction, optimum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using congrArg (fun q : ℚ => (q : ℝ)) checked

private theorem energy_attained : curlGram optimum optimum = (140625 / 11858 : ℝ) := by
  rw [curl_gram_eq, Matrix.toBilin'_apply]
  have checked := attained_calibration.2.2.1.trans attained_calibration.2.2.2.2
  simpa only [optimum, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) checked

private theorem pairing_attained : multiplier originalSignedWork = (140625 / 11858 : ℝ) := by
  rw [original_signed_work_eq]
  change (covector : ℝ) * (25 / 32 : ℝ) = (140625 / 11858 : ℝ)
  norm_num [WhitneyPatchBipyramidData.covector]

/-- The registered five-edge span attains the original work exactly at or above this weak-curl budget. -/
theorem physical_minimum (β : ℝ) :
    Feasible targetFrame physicalTests tick originalSignedWork β ↔ (140625 / 11858 : ℝ) ≤ β := by
  rw [feasible_iff_assembled targetFrame physicalTests tick targetMesh]
  change (∃ x, targetAction x = originalSignedWork ∧ curlGram x x ≤ β) ↔ _
  constructor
  · rintro ⟨x, work, bound⟩
    have psd : curlGram.IsPosSemidef :=
      patchCurlForm_isPosSemidef target targetFrame.incident Finset.univ tick tick_pos
    have positive : 0 < energy curlGram optimum := by
      rw [energy, energy_attained]
      norm_num
    have lower := lower_bound psd equilibrium work positive
    change (multiplier originalSignedWork)^2 / curlGram optimum optimum ≤ curlGram x x at lower
    rw [pairing_attained, energy_attained,
      show ((140625 / 11858 : ℝ)^2) / (140625 / 11858) = 140625 / 11858 by norm_num] at lower
    exact lower.trans bound
  · intro bound
    exact ⟨optimum, work_attained, energy_attained.symm ▸ bound⟩

end

end Max.WhitneyPatchBipyramidPhysicalReplay
