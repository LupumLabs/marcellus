import Max.Remeshing.RemeshingQuadraticEnvelopeGuardFaceControls
import Mathlib.Analysis.Matrix.Spectrum

/-! # Spectral and coordinate data for the guard-face generator fixture -/

namespace Max.GuardFaceEuler

set_option autoImplicit false

open Matrix
open RemeshingQuadraticEnvelope
open RemeshingQuadraticEnvelope.GuardFaceControls
open scoped Matrix

/-- The real loss matrix used by each mode of the guard-face model. -/
noncomputable def lossMatrix (m : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  (model.generator m).map (Rat.castHom ℝ)

theorem lossMatrix_psd (m : Fin 2) : (lossMatrix m).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · have hs : (generator m)ᵀ = generator m := by
      fin_cases m <;> decide +kernel
    change ((generator m).map (Rat.castHom ℝ)).IsHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hs]
  · intro x
    rw [star_trivial]
    exact eval_nonneg_of_checkPsd (generators_psd_checked m) x

private theorem realGram_eq_one : model.gram.map (Rat.castHom ℝ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem energy_eq_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    eval model.gram (WithLp.ofLp x) = ‖x‖ ^ 2 := by
  change WithLp.ofLp x ⬝ᵥ (model.gram.map (Rat.castHom ℝ) *ᵥ WithLp.ofLp x) = ‖x‖ ^ 2
  rw [realGram_eq_one, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The factor rows certify the difference between twice the Gram matrix and the generator. -/
private def upperBoundFactor : Fin 2 → PsdFactor (Fin 3) :=
  ![⟨![2, 1, 1], 1⟩, ⟨![1, 1, 1], !![1, 0, 0; 0, 1, 0; 3/5, 4/5, 0]⟩]

private theorem upperBound_checked (m : Fin 2) :
    checkPsd (model.gram + model.gram - model.generator m) (upperBoundFactor m) = true := by
  fin_cases m <;> decide +kernel

/-- Each eigenvalue of the real loss matrix is at most two. -/
theorem eigenvalues_le_two (m : Fin 2) (i : Fin 3) :
    (lossMatrix_psd m).isHermitian.eigenvalues i ≤ 2 := by
  let h := (lossMatrix_psd m).isHermitian
  let e := h.eigenvectorBasis i
  calc
    h.eigenvalues i = eval (model.generator m) (WithLp.ofLp e) := by
      rw [h.eigenvalues_eq]
      change RCLike.re (star (WithLp.ofLp e) ⬝ᵥ (lossMatrix m *ᵥ WithLp.ofLp e)) = _
      simp only [RCLike.re_to_real, star_trivial, eval, lossMatrix]
    _ ≤ eval (model.gram + model.gram) (WithLp.ofLp e) :=
      eval_le_of_checkPsd (upperBound_checked m) _
    _ = eval model.gram (WithLp.ofLp e) + eval model.gram (WithLp.ofLp e) := by
      simp only [eval, Matrix.map_add _ (map_add (Rat.castHom ℝ)), add_mulVec, dotProduct_add]
    _ = 2 := by
      have he : ‖e‖ = 1 := h.eigenvectorBasis.orthonormal.1 i
      rw [energy_eq_norm_sq, he]
      norm_num

/-- The unit vector representing the read of the third state coordinate. -/
noncomputable def observable : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ 2

theorem norm_observable : ‖observable‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2

theorem read_eq_inner (x : EuclideanSpace ℝ (Fin 3)) :
    model.read (WithLp.ofLp x) = inner ℝ observable x := by
  rw [observable, EuclideanSpace.basisFun_inner]
  norm_num [GeneratorModel.read, model, load, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

theorem lossMatrix_mulVec_fixedDirection (m : Fin 2) :
    lossMatrix m *ᵥ (fun j => (fixedDirection m j : ℝ)) = 0 :=
  (kernel_eq_line m _).2 ⟨1, (one_smul ℝ _).symm⟩

end Max.GuardFaceEuler
