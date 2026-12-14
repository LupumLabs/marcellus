import Max.Remeshing.RemeshingSignedReturn
import Max.Whitney.WhitneyCycleRectangle

/-! # Sharp loss-normalized signed return on the mean-zero rectangle -/

namespace Max.WhitneyCycleSignedCertificate

open Matrix
open RemeshingWhitneyControls (Mat squaredEnergy)
open RemeshingSignedReturn (defect lossForm)
open WhitneyCycleRectangle (G_A M_A N_A R_A T_AB T_BA)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def returnMap : Mat 5 5 := T_AB * T_BA

private def read : (Fin 5 → ℚ) →ₗ[ℚ] ℚ := dotProductBilin ℚ ℚ R_A

private theorem read_apply (x : Fin 5 → ℚ) : read x = R_A ⬝ᵥ x := rfl

def twiceLoss : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  lossForm M_A.toBilin' N_A.toLin' (returnMap * N_A).toLin'

def signedDefect : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
  defect N_A.toLin' (returnMap * N_A).toLin' read

private def factor : Mat 2 3 := !![1, 1, 0; 1, 0, 1]
private def weights : Mat 2 2 := diagonal ![159919 / 512000, 46835 / 85184]

private theorem loss_factor : twiceLoss = weights.toBilin'.comp factor.toLin' factor.toLin' := by
  unfold twiceLoss lossForm
  simp only [Matrix.toBilin'_comp, ← map_sub]
  congr 1
  simp only [returnMap, WhitneyCycleRectangle.mass_A_entries, ← Matrix.mulᵣ_eq]
  decide +kernel

theorem twiceLoss_psd : twiceLoss.IsPosSemidef := by
  have hp : weights.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  have hw : weights.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (by decide +kernel)
  rw [loss_factor]
  refine ⟨⟨fun x y => hw.eq (factor.toLin' x) (factor.toLin' y)⟩, ⟨fun x => ?_⟩⟩
  change 0 ≤ weights.toBilin' (factor.toLin' x) (factor.toLin' x)
  rw [Matrix.toBilin'_apply']
  simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg (factor.toLin' x)

private def witness : Fin 3 → ℚ := ![-440 / 1479, 440 / 1479, 0]

private theorem witness_solved : twiceLoss witness = signedDefect := by
  apply (Pi.basisFun ℚ (Fin 3)).ext
  simp only [Pi.basisFun_apply, twiceLoss, RemeshingSignedReturn.lossForm_apply,
    signedDefect, RemeshingSignedReturn.defect_apply, Matrix.toLin'_apply, Matrix.toBilin'_apply',
    read_apply, WhitneyCycleRectangle.mass_A_entries, WhitneyCycleRectangle.readout_entries.1,
    returnMap, ← Matrix.mulᵣ_eq, ← Matrix.mulVecᵣ_eq, ← Matrix.dotProductᵣ_eq]
  decide +kernel

private theorem witness_value : signedDefect witness = 2375 / 48807 := by
  simp only [signedDefect, RemeshingSignedReturn.defect_apply, Matrix.toLin'_apply,
    read_apply, WhitneyCycleRectangle.readout_entries.1, returnMap,
    ← Matrix.mulᵣ_eq, ← Matrix.mulVecᵣ_eq, ← Matrix.dotProductᵣ_eq]
  decide +kernel

theorem least_coefficient :
    IsLeast {c : ℚ | 0 ≤ c ∧ ∀ z, (signedDefect z) ^ 2 ≤ c * twiceLoss z z} (2375 / 48807) := by
  rw [← witness_value]
  exact RemeshingSignedReturn.witness_isLeast twiceLoss_psd witness_solved

private theorem signedDefect_apply (z : Fin 3 → ℚ) :
    signedDefect z = R_A ⬝ᵥ (returnMap *ᵥ (N_A *ᵥ z)) - R_A ⬝ᵥ (N_A *ᵥ z) := by
  simp only [signedDefect, RemeshingSignedReturn.defect_apply, Matrix.toLin'_apply,
    read_apply, Matrix.mulVec_mulVec]

private theorem twiceLoss_apply (z : Fin 3 → ℚ) :
    twiceLoss z z = squaredEnergy M_A (N_A *ᵥ z) -
      squaredEnergy M_A (returnMap *ᵥ (N_A *ᵥ z)) := by
  simp only [twiceLoss, RemeshingSignedReturn.lossForm_apply, Matrix.toLin'_apply,
    Matrix.toBilin'_apply', squaredEnergy, ← Matrix.mulVec_mulVec]

/-- This is the complete admitted fiber, so a smaller bound fails on an admitted input. -/
theorem sharp_signed_return :
    IsLeast {c : ℚ | 0 ≤ c ∧ ∀ x, G_A *ᵥ x = 0 →
      (R_A ⬝ᵥ (returnMap *ᵥ x) - R_A ⬝ᵥ x) ^ 2 ≤
        c * (squaredEnergy M_A x - squaredEnergy M_A (returnMap *ᵥ x))} (2375 / 48807) := by
  refine ⟨⟨least_coefficient.1.1, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := (WhitneyCycleRectangle.mean_fibers.1 x).mp hx
    simpa only [signedDefect_apply, twiceLoss_apply] using least_coefficient.1.2 z
  · intro c hc
    apply least_coefficient.2
    refine ⟨hc.1, fun z => ?_⟩
    rw [signedDefect_apply, twiceLoss_apply]
    exact hc.2 _ ((WhitneyCycleRectangle.mean_fibers.1 _).mpr ⟨z, rfl⟩)

end Max.WhitneyCycleSignedCertificate

/-- info: 'Max.WhitneyCycleSignedCertificate.sharp_signed_return' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyCycleSignedCertificate.sharp_signed_return
