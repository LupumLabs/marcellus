import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Residual certificate for a coupled pressure inverse application

The represented pressure operator is `K⁻¹ + Y * Yᵀ`, where `K` is the fixed
positive definite pressure-local inverse. A returned pressure vector and coarse
coefficient can be checked against their two coupled equations. The joint residual
energy bounds the squared application error in the represented operator's energy
norm with constant one. -/

namespace Mhd.PressureApplication

open Matrix

variable {pressure coarse : Type*} [Fintype pressure] [Fintype coarse]

/-- Defect in the pressure-local application. -/
def localResidual (K : Matrix pressure pressure ℝ) (Y : Matrix pressure coarse ℝ)
    (g x : pressure → ℝ) (t : coarse → ℝ) : pressure → ℝ :=
  x - K *ᵥ (g - Y *ᵥ t)

/-- Defect in the coarse coefficient equation. -/
def coarseResidual (Y : Matrix pressure coarse ℝ) (x : pressure → ℝ) (t : coarse → ℝ) :
    coarse → ℝ :=
  t - Yᵀ *ᵥ x

variable [DecidableEq pressure]

/-- Pressure operator after adding the coarse image Gram. -/
noncomputable def operator (K : Matrix pressure pressure ℝ) (Y : Matrix pressure coarse ℝ) :
    Matrix pressure pressure ℝ :=
  K⁻¹ + Y * Yᵀ

/-- Error of the returned pressure vector relative to the represented inverse action. -/
noncomputable def applicationError (K : Matrix pressure pressure ℝ) (Y : Matrix pressure coarse ℝ)
    (g x : pressure → ℝ) : pressure → ℝ :=
  x - (operator K Y)⁻¹ *ᵥ g

variable {K : Matrix pressure pressure ℝ}

theorem operator_posDef (hK : K.PosDef) (Y : Matrix pressure coarse ℝ) : (operator K Y).PosDef := by
  refine hK.inv.add_posSemidef ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y

/-- The two checked defects recover the residual of the represented pressure operator. -/
theorem residual_identity (hK : K.PosDef) (Y : Matrix pressure coarse ℝ) (g x : pressure → ℝ)
    (t : coarse → ℝ) :
    operator K Y *ᵥ applicationError K Y g x =
      K⁻¹ *ᵥ localResidual K Y g x t - Y *ᵥ coarseResidual Y x t := by
  have hH := operator_posDef hK Y
  have solve : operator K Y *ᵥ ((operator K Y)⁻¹ *ᵥ g) = g := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((operator K Y).isUnit_iff_isUnit_det.mp hH.isUnit),
      one_mulVec]
  have localSolve : K⁻¹ *ᵥ (K *ᵥ (g - Y *ᵥ t)) = g - Y *ᵥ t := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (K.isUnit_iff_isUnit_det.mp hK.isUnit), one_mulVec]
  rw [applicationError, mulVec_sub, solve, localResidual, mulVec_sub, localSolve]
  simp only [operator, add_mulVec, ← mulVec_mulVec, coarseResidual, mulVec_sub]
  abel

/-- The gap between joint residual energy and squared application error in the
represented energy norm is a sum of two squared norms. -/
theorem residual_energy_gap (hK : K.PosDef) (Y : Matrix pressure coarse ℝ) (g x : pressure → ℝ)
    (t : coarse → ℝ) :
    let d := localResidual K Y g x t
    let e := coarseResidual Y x t
    let z := applicationError K Y g x
    d ⬝ᵥ (K⁻¹ *ᵥ d) + e ⬝ᵥ e - z ⬝ᵥ (operator K Y *ᵥ z) =
      (d - z) ⬝ᵥ (K⁻¹ *ᵥ (d - z)) + (e + Yᵀ *ᵥ z) ⬝ᵥ (e + Yᵀ *ᵥ z) := by
  intro d e z
  let w := Yᵀ *ᵥ z
  change _ = (d - z) ⬝ᵥ (K⁻¹ *ᵥ (d - z)) + (e + w) ⬝ᵥ (e + w)
  have symmetric : K⁻¹ᵀ = K⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hK.inv.isHermitian.eq
  have cross : d ⬝ᵥ (K⁻¹ *ᵥ z) = z ⬝ᵥ (K⁻¹ *ᵥ d) := by
    simpa only [symmetric] using dotProduct_transpose_mulVec K⁻¹ d z
  have adjoint (v : coarse → ℝ) : z ⬝ᵥ (Y *ᵥ v) = w ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have energy : z ⬝ᵥ (operator K Y *ᵥ z) = z ⬝ᵥ (K⁻¹ *ᵥ z) + w ⬝ᵥ w := by
    simp only [operator, add_mulVec, ← mulVec_mulVec, dotProduct_add, adjoint, w]
  have residual : z ⬝ᵥ (operator K Y *ᵥ z) = z ⬝ᵥ (K⁻¹ *ᵥ d) - w ⬝ᵥ e := by
    have action : operator K Y *ᵥ z = K⁻¹ *ᵥ d - Y *ᵥ e := residual_identity hK Y g x t
    rw [action, dotProduct_sub, adjoint]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    cross, dotProduct_comm e w]
  linarith

/-- Both residuals together bound the squared application error in the represented metric. -/
theorem residual_energy_bound (hK : K.PosDef) (Y : Matrix pressure coarse ℝ) (g x : pressure → ℝ)
    (t : coarse → ℝ) :
    let d := localResidual K Y g x t
    let e := coarseResidual Y x t
    let z := applicationError K Y g x
    z ⬝ᵥ (operator K Y *ᵥ z) ≤ d ⬝ᵥ (K⁻¹ *ᵥ d) + e ⬝ᵥ e := by
  intro d e z
  rw [← sub_nonneg, residual_energy_gap hK Y g x t]
  apply add_nonneg
  · simpa only [star_trivial] using hK.inv.posSemidef.dotProduct_mulVec_nonneg (d - z)
  · simpa only [star_trivial] using dotProduct_self_star_nonneg (e + Yᵀ *ᵥ z)

namespace OneDimensional

private abbrev unit : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- For `K = Y = 1` and a zero load, the represented pressure energy is `2x²`. -/
private theorem error_energy (x : ℝ) :
    let z := applicationError unit unit 0 ![x]
    z ⬝ᵥ (operator unit unit *ᵥ z) = 2 * x ^ 2 := by
  simp [applicationError, operator, add_mulVec, dotProduct]
  ring

/-- With `(x,t) = (-1,1)`, the local defect vanishes and the squared error is two. -/
theorem local_residual_alone :
    localResidual unit unit 0 ![-1] ![1] = 0 ∧ coarseResidual unit ![-1] ![1] 0 = 2 ∧
    let z := applicationError unit unit 0 ![-1]
    z ⬝ᵥ (operator unit unit *ᵥ z) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i
    norm_num [localResidual]
  · norm_num [coarseResidual]
  · simpa using error_energy (-1)

/-- With `(x,t) = (1,1)`, the coarse defect vanishes and the squared error is two. -/
theorem coarse_residual_alone :
    coarseResidual unit ![1] ![1] = 0 ∧ localResidual unit unit 0 ![1] ![1] 0 = 2 ∧
    let z := applicationError unit unit 0 ![1]
    z ⬝ᵥ (operator unit unit *ᵥ z) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [coarseResidual]
  · norm_num [localResidual]
  · simpa using error_energy 1

/-- With `(x,t) = (1,0)`, both defects contribute and their squared sum is sharp. -/
theorem joint_bound_sharp :
    let d := localResidual unit unit 0 ![1] 0
    let e := coarseResidual unit ![1] 0
    let z := applicationError unit unit 0 ![1]
    d 0 = 1 ∧ e 0 = -1 ∧
    z ⬝ᵥ (operator unit unit *ᵥ z) = d ⬝ᵥ (unit⁻¹ *ᵥ d) + e ⬝ᵥ e := by
  have hz : let z := applicationError unit unit 0 ![1]
      z ⬝ᵥ (operator unit unit *ᵥ z) = 2 := by simpa using error_energy 1
  dsimp only
  rw [hz]
  norm_num [localResidual, coarseResidual, dotProduct]

end OneDimensional

/-- info: 'Mhd.PressureApplication.operator_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms operator_posDef

/-- info: 'Mhd.PressureApplication.residual_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_identity

/-- info: 'Mhd.PressureApplication.residual_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_energy_gap

/-- info: 'Mhd.PressureApplication.residual_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_energy_bound

/-- info: 'Mhd.PressureApplication.OneDimensional.local_residual_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OneDimensional.local_residual_alone

/-- info: 'Mhd.PressureApplication.OneDimensional.coarse_residual_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OneDimensional.coarse_residual_alone

/-- info: 'Mhd.PressureApplication.OneDimensional.joint_bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OneDimensional.joint_bound_sharp

end Mhd.PressureApplication
