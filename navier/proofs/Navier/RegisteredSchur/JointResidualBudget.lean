import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! One retained Gram check controls all combinations of the fifteen named loads. -/

namespace Navier.RegisteredSchur.JointResidualBudget

open Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Retained := EuclideanSpace ℝ (Fin 15)

variable {b e k : Type*} [Fintype b] [Fintype e] [Fintype k]

/-- The registered edge floor pays the signed residual directly. The bubble
term uses a checked solve for the complete bubble load block. -/
def energyGram (bubbleResidual bubbleSolve : Matrix b k ℝ) (signedEdge : Matrix e k ℝ) :
    Matrix k k ℝ := bubbleResidualᵀ * bubbleSolve + (50688 : ℝ) • (signedEdgeᵀ * signedEdge)

theorem energyGram_apply (bubbleResidual bubbleSolve : Matrix b k ℝ) (signedEdge : Matrix e k ℝ)
    (x : k → ℝ) :
    x ⬝ᵥ (energyGram bubbleResidual bubbleSolve signedEdge *ᵥ x) =
      (bubbleResidual *ᵥ x) ⬝ᵥ (bubbleSolve *ᵥ x) +
        50688 * ((signedEdge *ᵥ x) ⬝ᵥ (signedEdge *ᵥ x)) := by
  simp only [energyGram, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose, smul_eq_mul]

theorem energy_le_of_psd [DecidableEq k]
    (bubbleResidual bubbleSolve : Matrix b k ℝ) (signedEdge : Matrix e k ℝ) {radius : ℝ}
    (budget : (radius ^ 2 • (1 : Matrix k k ℝ) -
      energyGram bubbleResidual bubbleSolve signedEdge).PosSemidef)
    (v : EuclideanSpace ℝ k) :
    (bubbleResidual *ᵥ WithLp.ofLp v) ⬝ᵥ (bubbleSolve *ᵥ WithLp.ofLp v) +
      50688 * ((signedEdge *ᵥ WithLp.ofLp v) ⬝ᵥ (signedEdge *ᵥ WithLp.ofLp v)) ≤
        radius ^ 2 * ‖v‖ ^ 2 := by
  have mass : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  have h := budget.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, energyGram_apply, smul_eq_mul, mass] at h
  exact sub_nonneg.mp h

/-- The columns are the actual maps evaluated on the retained coordinate basis. -/
def columns {r : Type*} [Fintype r] [DecidableEq r]
    (f : Retained →ₗ[ℝ] (r → ℝ)) : Matrix r (Fin 15) ℝ :=
  LinearMap.toMatrix' (f.comp (WithLp.linearEquiv 2 ℝ (Fin 15 → ℝ)).symm.toLinearMap)

@[simp]
theorem columns_mulVec {r : Type*} [Fintype r] [DecidableEq r]
    (f : Retained →ₗ[ℝ] (r → ℝ)) (v : Retained) : columns f *ᵥ WithLp.ofLp v = f v := by
  rw [columns, LinearMap.toMatrix'_mulVec]
  rfl

theorem checked_bubble_solve [DecidableEq b] (gram : Matrix b b ℝ)
    (residual solve : Retained →ₗ[ℝ] (b → ℝ))
    (check : gram * columns solve = columns residual) (v : Retained) :
    gram *ᵥ solve v = residual v := by
  rw [← columns_mulVec solve v, Matrix.mulVec_mulVec, check, columns_mulVec]

theorem checked_energy [DecidableEq b] [DecidableEq e]
    (bubbleResidual bubbleSolve : Retained →ₗ[ℝ] (b → ℝ))
    (signedEdge : Retained →ₗ[ℝ] (e → ℝ)) {radius : ℝ}
    (budget : (radius ^ 2 • (1 : Matrix (Fin 15) (Fin 15) ℝ) -
      energyGram (columns bubbleResidual) (columns bubbleSolve) (columns signedEdge)).PosSemidef)
    (v : Retained) : bubbleResidual v ⬝ᵥ bubbleSolve v +
      50688 * (signedEdge v ⬝ᵥ signedEdge v) ≤ radius ^ 2 * ‖v‖ ^ 2 := by
  simpa only [columns_mulVec] using energy_le_of_psd
    (columns bubbleResidual) (columns bubbleSolve) (columns signedEdge) budget v

/-- Two individually small signed residuals can reinforce in a joint direction. -/
theorem column_checks_insufficient :
    ∃ T : Matrix Unit Bool ℝ,
      (∀ i, energyGram (0 : Matrix Unit Bool ℝ) 0 T i i ≤ 1) ∧
      ¬ ((1 : Matrix Bool Bool ℝ) - energyGram (0 : Matrix Unit Bool ℝ) 0 T).PosSemidef := by
  let T : Matrix Unit Bool ℝ := Matrix.of fun _ _ => 1 / 256
  refine ⟨T, ?_, ?_⟩
  · intro i
    norm_num [energyGram, T, Matrix.mul_apply]
  · intro check
    let v : Bool → ℝ := fun _ => 1
    have h := check.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, energyGram_apply] at h
    norm_num [v, T, dotProduct, Matrix.mulVec, Fintype.sum_bool] at h

end

end Navier.RegisteredSchur.JointResidualBudget

/-- info: 'Navier.RegisteredSchur.JointResidualBudget.checked_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.JointResidualBudget.checked_energy
