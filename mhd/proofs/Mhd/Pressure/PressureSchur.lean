import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pressure augmentation and compatible divergence lifts

The primal coordinates contain velocity and gauged electric potential. Pressure has its
own quotient coordinates, so a prescribed divergence is given in that pressure space.
The exact identities use the sign convention `F w - Γᵀ p = f`, `Γ w = g`. -/

namespace Mhd.PressureSchur

open Matrix

section Algebra

variable {primal pressure 𝕜 : Type*} [Field 𝕜]
variable [Fintype primal] [Fintype pressure]

/-- `W_inv` is the inverse of the pressure metric, in the chosen quotient coordinates. -/
def augment (F : Matrix primal primal 𝕜) (Γ : Matrix pressure primal 𝕜)
    (W_inv : Matrix pressure pressure 𝕜) (γ : 𝕜) : Matrix primal primal 𝕜 :=
  F + γ • (Γᵀ * W_inv * Γ)

structure Solves (F : Matrix primal primal 𝕜) (Γ : Matrix pressure primal 𝕜)
    (f : primal → 𝕜) (g : pressure → 𝕜) (w : primal → 𝕜) (p : pressure → 𝕜) : Prop where
  momentum : F *ᵥ w - Γᵀ *ᵥ p = f
  feasible : Γ *ᵥ w = g

/-- Augmentation preserves both solution coordinates when the primal load receives the
divergence penalty evaluated at the prescribed divergence. The shift vanishes at `g = 0`. -/
theorem solves_augmented_iff (F : Matrix primal primal 𝕜) (Γ : Matrix pressure primal 𝕜)
    (W_inv : Matrix pressure pressure 𝕜) (γ : 𝕜)
    (f : primal → 𝕜) (g : pressure → 𝕜) (w : primal → 𝕜) (p : pressure → 𝕜) :
    Solves (augment F Γ W_inv γ) Γ (f + γ • (Γᵀ *ᵥ (W_inv *ᵥ g))) g w p ↔
      Solves F Γ f g w p := by
  have shifted (feasible : Γ *ᵥ w = g) :
      augment F Γ W_inv γ *ᵥ w - Γᵀ *ᵥ p =
        (F *ᵥ w - Γᵀ *ᵥ p) + γ • (Γᵀ *ᵥ (W_inv *ᵥ g)) := by
    simp only [augment, add_mulVec, smul_mulVec, ← mulVec_mulVec, feasible]
    abel
  constructor
  · intro h
    have momentum := h.momentum
    rw [shifted h.feasible] at momentum
    exact ⟨add_right_cancel momentum, h.feasible⟩
  · intro h
    exact ⟨by rw [shifted h.feasible, h.momentum], h.feasible⟩

variable [DecidableEq primal]

noncomputable def schur (F : Matrix primal primal 𝕜) (Γ : Matrix pressure primal 𝕜) :
    Matrix pressure pressure 𝕜 :=
  Γ * F⁻¹ * Γᵀ

variable [DecidableEq pressure]

/-- Energy-minimizing right inverse of the constraint when `F` is positive definite. -/
noncomputable def divergenceLift (F : Matrix primal primal 𝕜) (Γ : Matrix pressure primal 𝕜) :
    Matrix primal pressure 𝕜 :=
  F⁻¹ * Γᵀ * (schur F Γ)⁻¹

theorem divergenceLift_compatible {F : Matrix primal primal 𝕜} {Γ : Matrix pressure primal 𝕜}
    (regularPressure : IsUnit (schur F Γ)) : Γ * divergenceLift F Γ = 1 := by
  rw [divergenceLift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← schur]
  exact mul_nonsing_inv _ ((schur F Γ).isUnit_iff_isUnit_det.mp regularPressure)

theorem divergenceLift_force {F : Matrix primal primal 𝕜} (Γ : Matrix pressure primal 𝕜)
    (regularPrimal : IsUnit F) : F * divergenceLift F Γ = Γᵀ * (schur F Γ)⁻¹ := by
  rw [divergenceLift, ← Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (F.isUnit_iff_isUnit_det.mp regularPrimal)]

/-- The augmented inverse pressure action adds the pressure penalty. Invertibility of the
augmented pressure Schur matrix follows from the exhibited right inverse. -/
theorem augmentation_inverse {F : Matrix primal primal 𝕜} (Γ : Matrix pressure primal 𝕜)
    (W_inv : Matrix pressure pressure 𝕜) (γ : 𝕜)
    (regularPrimal : IsUnit F) (regularPressure : IsUnit (schur F Γ))
    (regularAugmented : IsUnit (augment F Γ W_inv γ)) :
    (schur (augment F Γ W_inv γ) Γ)⁻¹ = (schur F Γ)⁻¹ + γ • W_inv := by
  have compatible := divergenceLift_compatible regularPressure
  have penalty : (Γᵀ * W_inv * Γ) * divergenceLift F Γ = Γᵀ * W_inv := by
    rw [Matrix.mul_assoc, compatible, Matrix.mul_one]
  have force : augment F Γ W_inv γ * divergenceLift F Γ =
      Γᵀ * ((schur F Γ)⁻¹ + γ • W_inv) := by
    rw [augment, Matrix.add_mul, Matrix.smul_mul, divergenceLift_force Γ regularPrimal, penalty,
      Matrix.mul_add, Matrix.mul_smul]
  apply inv_eq_right_inv
  calc
    _ = Γ * ((augment F Γ W_inv γ)⁻¹ * (Γᵀ * ((schur F Γ)⁻¹ + γ • W_inv))) := by
      simp only [schur, Matrix.mul_assoc]
    _ = Γ * divergenceLift F Γ := by
      rw [← force, nonsing_inv_mul_cancel_left _ _
        ((augment F Γ W_inv γ).isUnit_iff_isUnit_det.mp regularAugmented)]
    _ = 1 := compatible

/-- A feasible lift differs from the Schur lift by a divergence-free correction. Its energy
excess is exactly the primal energy of that correction. -/
theorem divergenceLift_energy {F : Matrix primal primal 𝕜} {Γ : Matrix pressure primal 𝕜}
    (symmetric : F.IsSymm) (regularPrimal : IsUnit F) (regularPressure : IsUnit (schur F Γ))
    {w : primal → 𝕜} {g : pressure → 𝕜} (feasible : Γ *ᵥ w = g) :
    let d := w - divergenceLift F Γ *ᵥ g
    w ⬝ᵥ (F *ᵥ w) = g ⬝ᵥ ((schur F Γ)⁻¹ *ᵥ g) + d ⬝ᵥ (F *ᵥ d) := by
  let x := divergenceLift F Γ *ᵥ g
  let d := w - x
  change _ = _ + d ⬝ᵥ (F *ᵥ d)
  have liftFeasible : Γ *ᵥ x = g := by
    dsimp only [x]
    rw [mulVec_mulVec, divergenceLift_compatible regularPressure, one_mulVec]
  have liftForce : F *ᵥ x = Γᵀ *ᵥ ((schur F Γ)⁻¹ *ᵥ g) := by
    dsimp only [x]
    rw [mulVec_mulVec, divergenceLift_force Γ regularPrimal, ← mulVec_mulVec]
  have correctionFeasible : Γ *ᵥ d = 0 := by
    dsimp only [d]
    rw [mulVec_sub, feasible, liftFeasible, sub_self]
  have liftEnergy : x ⬝ᵥ (F *ᵥ x) = g ⬝ᵥ ((schur F Γ)⁻¹ *ᵥ g) := by
    rw [liftForce, dotProduct_mulVec, vecMul_transpose, liftFeasible]
  have cross : d ⬝ᵥ (F *ᵥ x) = 0 := by
    rw [liftForce, dotProduct_mulVec, vecMul_transpose, correctionFeasible, zero_dotProduct]
  have cross' : x ⬝ᵥ (F *ᵥ d) = 0 := by
    simpa only [symmetric.eq, cross] using dotProduct_transpose_mulVec F x d
  have assembled : x + d = w := by dsimp [d]; abel
  calc
    _ = (x + d) ⬝ᵥ (F *ᵥ (x + d)) := by rw [assembled]
    _ = _ := by
      simp only [mulVec_add, add_dotProduct, dotProduct_add, liftEnergy, cross, cross',
        add_zero, zero_add]

end Algebra

section Positivity

variable {primal pressure : Type*} [Fintype primal] [Fintype pressure]
variable [DecidableEq primal]

theorem schur_posDef {F : Matrix primal primal ℝ} {Γ : Matrix pressure primal ℝ}
    (positive : F.PosDef) (gradient : Function.Injective Γᵀ.mulVec) : (schur F Γ).PosDef := by
  simpa only [schur, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    positive.inv.conjTranspose_mul_mul_same (B := Γᵀ) gradient

variable [DecidableEq pressure]

/-- Positive primal energy and an injective pressure gradient give the required inverses.
The pressure penalty may be positive semidefinite. -/
theorem augmentation_inverse_of_posDef {F : Matrix primal primal ℝ}
    {Γ : Matrix pressure primal ℝ} {W_inv : Matrix pressure pressure ℝ} {γ : ℝ}
    (positive : F.PosDef) (gradient : Function.Injective Γᵀ.mulVec)
    (metric : W_inv.PosSemidef) (nonneg : 0 ≤ γ) :
    (schur (augment F Γ W_inv γ) Γ)⁻¹ = (schur F Γ)⁻¹ + γ • W_inv := by
  have penalty : (Γᵀ * W_inv * Γ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      metric.conjTranspose_mul_mul_same Γ
  have augmented : (augment F Γ W_inv γ).PosDef := positive.add_posSemidef (penalty.smul nonneg)
  exact augmentation_inverse Γ W_inv γ positive.isUnit (schur_posDef positive gradient).isUnit
    augmented.isUnit

/-- Every feasible lift bounds the inverse pressure energy from above. -/
theorem pressure_energy_le {F : Matrix primal primal ℝ} {Γ : Matrix pressure primal ℝ}
    (positive : F.PosDef) (gradient : Function.Injective Γᵀ.mulVec)
    {w : primal → ℝ} {g : pressure → ℝ} (feasible : Γ *ᵥ w = g) :
    g ⬝ᵥ ((schur F Γ)⁻¹ *ᵥ g) ≤ w ⬝ᵥ (F *ᵥ w) := by
  have symmetric : F.IsSymm := by
    simpa only [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using positive.isHermitian.eq
  rw [divergenceLift_energy symmetric positive.isUnit (schur_posDef positive gradient).isUnit
    feasible]
  apply le_add_of_nonneg_right
  simpa only [star_trivial] using
    positive.posSemidef.dotProduct_mulVec_nonneg (w - divergenceLift F Γ *ᵥ g)

end Positivity

namespace ThreeCell

open scoped BigOperators

abbrev Cells := Fin 3 → ℚ
abbrev Faces := Cells × Cells × Cells

/-- Outward incidence in the long direction. All six transverse faces are self-loops. -/
def incidence : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, -1; -1, 1, 0; 0, -1, 1]

/-- Averaging the four transverse gather slots, including repeats from a short direction. -/
def backwardAverage : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 / 2, 0, 1 / 2; 1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2]

def fluidDivergence (u : Faces) : Cells := incidence *ᵥ u.1

/-- Combined voltages for a `3 × 1 × 1` grid with unit spacings and `B = s (1, 0, 1)`.
The two self-loop blocks carry motional voltage but have no potential drop. -/
def combinedVoltage (s : ℚ) (u : Faces) (φ : Cells) : Faces :=
  (s • (backwardAverageᵀ *ᵥ u.2.1) + incidenceᵀ *ᵥ φ,
    s • (u.2.2 - backwardAverage *ᵥ u.1), -(s • u.2.1))

/-- One Stokes component at unit mass and viscosity `1/20`. -/
def stokesEnergy (v : Cells) : ℚ :=
  v ⬝ᵥ v + (1 / 20) * ((incidence *ᵥ v) ⬝ᵥ (incidence *ᵥ v))

def energy (s : ℚ) (u : Faces) (φ : Cells) : ℚ :=
  let e := combinedVoltage s u φ
  stokesEnergy u.1 + stokesEnergy u.2.1 + stokesEnergy u.2.2 +
    e.1 ⬝ᵥ e.1 + e.2.1 ⬝ᵥ e.2.1 + e.2.2 ⬝ᵥ e.2.2

def longitudinal : Cells := ![1, -1, 0]

def load : Cells := ![1, -2, 1]

def gradientLift : Faces := (longitudinal, 0, 0)

def cancellingLift : Faces := (longitudinal, 0, backwardAverage *ᵥ longitudinal)

private theorem incidence_longitudinal : incidence *ᵥ longitudinal = load := by
  ext i
  fin_cases i <;>
    norm_num [incidence, longitudinal, load, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]

private theorem average_longitudinal : backwardAverage *ᵥ longitudinal = ![1 / 2, 0, -1 / 2] := by
  ext i
  fin_cases i <;>
    norm_num [backwardAverage, longitudinal, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]

/-- This feasible lift is a pure divergence adjoint, as in the ordinary gradient shortcut. -/
theorem gradientLift_is_gradient :
    gradientLift = ((1 / 3 : ℚ) • (incidenceᵀ *ᵥ load), 0, 0) := by
  suffices h : (1 / 3 : ℚ) • (incidenceᵀ *ᵥ load) = longitudinal by rw [h, gradientLift]
  rw [mulVec_transpose]
  ext i
  fin_cases i <;>
    norm_num [incidence, longitudinal, load, vecMul, dotProduct,
      Fin.sum_univ_three, cons_val_two, smul_eq_mul]

theorem lifts_feasible : load ≠ 0 ∧ (∑ i, load i) = 0 ∧
    fluidDivergence gradientLift = load ∧ fluidDivergence cancellingLift = load := by
  refine ⟨?_, ?_, incidence_longitudinal, incidence_longitudinal⟩
  · intro h
    have := congrFun h 0
    norm_num [load] at this
  · norm_num [load, Fin.sum_univ_three, cons_val_two]

theorem cancellingLift_voltage (s : ℚ) : combinedVoltage s cancellingLift 0 = 0 := by
  simp [combinedVoltage, cancellingLift]

theorem gradientLift_energy (s : ℚ) (φ : Cells) :
    energy s gradientLift φ = 23 / 10 + s ^ 2 / 2 +
      (incidenceᵀ *ᵥ φ) ⬝ᵥ (incidenceᵀ *ᵥ φ) := by
  have kinetic : stokesEnergy longitudinal = 23 / 10 := by
    rw [stokesEnergy, incidence_longitudinal]
    norm_num [longitudinal, load, dotProduct, Fin.sum_univ_three, cons_val_two]
  have loopVoltage : (s • (-(backwardAverage *ᵥ longitudinal))) ⬝ᵥ
      (s • (-(backwardAverage *ᵥ longitudinal))) = s ^ 2 / 2 := by
    rw [smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg, neg_neg,
      average_longitudinal]
    norm_num [dotProduct, Fin.sum_univ_three, cons_val_two]
    ring
  simp only [energy, combinedVoltage, gradientLift, mulVec_zero, smul_zero, neg_zero, zero_add,
    zero_sub, zero_dotProduct, kinetic, loopVoltage]
  simp [stokesEnergy]
  ring

theorem cancellingLift_energy (s : ℚ) : energy s cancellingLift 0 = 23 / 8 := by
  have derivative : incidence *ᵥ (backwardAverage *ᵥ longitudinal) = ![1, -1 / 2, -1 / 2] := by
    rw [average_longitudinal]
    ext i
    fin_cases i <;> norm_num [incidence, mulVec, dotProduct, Fin.sum_univ_three, cons_val_two]
  simp only [energy, cancellingLift_voltage]
  simp only [cancellingLift, stokesEnergy, incidence_longitudinal, derivative]
  rw [average_longitudinal]
  norm_num [longitudinal, load, dotProduct, Fin.sum_univ_three, cons_val_two]

/-- Even after optimizing its potential, the ordinary gradient lift has unbounded energy
relative to a feasible coupled lift at the same nonzero compatible divergence. -/
theorem no_uniform_gradient_lift (bound : ℚ) :
    ∃ s : ℚ, 0 < s ∧ ∀ φ, bound * energy s cancellingLift 0 < energy s gradientLift φ := by
  let r := max bound 0
  have nonneg : 0 ≤ r := le_max_right _ _
  have lower : bound ≤ r := le_max_left _ _
  refine ⟨4 * (r + 1), by linarith, fun φ => ?_⟩
  rw [cancellingLift_energy, gradientLift_energy]
  have potential : 0 ≤ (incidenceᵀ *ᵥ φ) ⬝ᵥ (incidenceᵀ *ᵥ φ) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  nlinarith [sq_nonneg r]

end ThreeCell

/-- info: 'Mhd.PressureSchur.solves_augmented_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solves_augmented_iff

/-- info: 'Mhd.PressureSchur.augmentation_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms augmentation_inverse

/-- info: 'Mhd.PressureSchur.augmentation_inverse_of_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms augmentation_inverse_of_posDef

/-- info: 'Mhd.PressureSchur.pressure_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressure_energy_le

/-- info: 'Mhd.PressureSchur.ThreeCell.gradientLift_is_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThreeCell.gradientLift_is_gradient

/-- info: 'Mhd.PressureSchur.ThreeCell.lifts_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThreeCell.lifts_feasible

/-- info: 'Mhd.PressureSchur.ThreeCell.no_uniform_gradient_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ThreeCell.no_uniform_gradient_lift

end Mhd.PressureSchur
