import Max.Whitney.ProjectedCoarseCondensation
import Max.Whitney.ProjectedCoarseCorrection
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact rational controls for pressure rank, coarse energy, and tail budgets. -/

namespace Max.ProjectedCoarseCorrection.Controls

open Matrix Max.MixedPairing

set_option autoImplicit false

private theorem energy_one_coordinate (A : Matrix (Fin 1) (Fin 1) ℚ) (q : Fin 1 → ℚ) :
    energy A q = A 0 0 * (q 0) ^ 2 := by
  simp only [mixed, mulVec, dotProduct, Fin.sum_univ_one]
  ring

private theorem energyLe_one_coordinate {A B : Matrix (Fin 1) (Fin 1) ℚ} :
    EnergyLe A B ↔ A 0 0 ≤ B 0 0 := by
  constructor
  · intro bound
    simpa only [energy_one_coordinate, cons_val_zero, one_pow, mul_one] using bound ![1]
  · intro entry q
    rw [energy_one_coordinate, energy_one_coordinate]
    exact mul_le_mul_of_nonneg_right entry (sq_nonneg _)

private theorem energy_negative_one_coordinate {A : Matrix (Fin 1) (Fin 1) ℚ}
    (entry : A 0 0 < 0) (q : Fin 1 → ℚ) (nonzero : q ≠ 0) : energy A q < 0 := by
  have coordinate : q 0 ≠ 0 := by
    intro zero
    apply nonzero
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact zero
  rw [energy_one_coordinate]
  exact mul_neg_of_neg_of_pos entry (by positivity)

private def observation : Matrix (Fin 1) (Fin 2) ℚ := !![1, 0]

private def weakLift : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]

private def weakInverse : Matrix (Fin 1) (Fin 1) ℚ := !![1/2]

/-- The exact Galerkin correction of the column `(1,1)` in the identity primal
metric has full pressure image. Its corrected energy is `5/8` in the unit
pressure direction, below the `3/4` target. -/
theorem full_pressure_image_can_miss_target :
    let P := observation * (1 : Matrix (Fin 2) (Fin 2) ℚ) * observationᵀ
    let U := observation * weakLift
    weakLiftᵀ * weakLift * weakInverse = 1 ∧
      U.rank = Fintype.card (Fin 1) ∧
      ¬ EnergyLe ((3/4 : ℚ) • P) (!![1/8] + U * weakInverse * Uᵀ) := by
  dsimp only
  have image : observation * weakLift = 1 := by decide +kernel
  refine ⟨by decide +kernel, by rw [image, rank_one], ?_⟩
  rw [energyLe_one_coordinate]
  decide +kernel

private def invisibleObservation : Matrix (Fin 1) (Fin 3) ℚ := !![1, 0, 0]

private def invisibleLift : Matrix (Fin 3) (Fin 2) ℚ := !![0, 0; 1, 0; 0, 1]

/-- Two independent primal columns have zero pressure image. No coarse
weights on those columns can repair the strictly deficient pressure channel. -/
theorem independent_primal_columns_can_be_pressure_invisible (W : Matrix (Fin 2) (Fin 2) ℚ) :
    let U := invisibleObservation * invisibleLift
    invisibleLift.rank = Fintype.card (Fin 2) ∧ U = 0 ∧
      ¬ EnergyLe (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 + U * W * Uᵀ) := by
  dsimp only
  have gram : invisibleLiftᵀ * invisibleLift = 1 := by decide +kernel
  have image : invisibleObservation * invisibleLift = 0 := by decide +kernel
  refine ⟨by rw [← rank_transpose_mul_self invisibleLift, gram, rank_one], image, ?_⟩
  obtain ⟨q, -, -, gap⟩ := projected_rank_obstruction invisibleObservation invisibleLift W
    (1 : Matrix (Fin 1) (Fin 1) ℚ) (P := 1) (S₁ := 0) (η := 1)
    (energy_negative_one_coordinate (by decide +kernel)) (by simp [image])
  intro lower
  exact (not_le_of_gt (by simpa only [one_mul] using gap)) (lower q)

private def coupledGram : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 1]

private def coupledInverse : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1; -1, 2]

private def visibleColumn : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]

private def deletedInverse : Matrix (Fin 1) (Fin 1) ℚ := !![1/2]

/-- Deleting the zero pressure-image column from the Galerkin basis and
inverting the remaining Gram gives `1/2` on the sole pressure channel. The
full coupled inverse gives `1` on that channel. -/
theorem zero_image_column_can_change_correction :
    let U := observation * (1 : Matrix (Fin 2) (Fin 2) ℚ)
    let u := observation * visibleColumn
    U 0 1 = 0 ∧ coupledGram * coupledInverse = 1 ∧
      (visibleColumnᵀ * coupledGram * visibleColumn) * deletedInverse = 1 ∧
      U * coupledInverse * Uᵀ = 1 ∧ u * deletedInverse * uᵀ = !![1/2] ∧
      EnergyLe ((3/4 : ℚ) • 1) (U * coupledInverse * Uᵀ) ∧
      ¬ EnergyLe ((3/4 : ℚ) • 1) (u * deletedInverse * uᵀ) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_⟩ <;> rw [energyLe_one_coordinate] <;> decide +kernel

private def singularPivot : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

private def crossBlock : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]

private def visibleBlock : Matrix (Fin 1) (Fin 1) ℚ := !![2]

/-- The pivot has a free hidden mode and couples to the visible coordinate.
Every solution for unit visible load has visible coordinate one. -/
theorem singular_hidden_block_preserves_visible_solution :
    (![0, 1] : Fin 2 → ℚ) ≠ 0 ∧ singularPivot *ᵥ ![0, 1] = 0 ∧ crossBlock ≠ 0 ∧
    ∀ y : Fin 1 → ℚ,
      (∃ x : Fin 2 → ℚ, singularPivot *ᵥ x + crossBlock *ᵥ y = 0 ∧
        crossBlockᵀ *ᵥ x + visibleBlock *ᵥ y = ![1]) ↔ y = ![1] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro y
  have symmetric : singularPivot.IsSymm := by
    unfold Matrix.IsSymm
    decide +kernel
  have cross : singularPivot * crossBlock = crossBlock := by decide +kernel
  have schur : visibleBlock - crossBlockᵀ * crossBlock = 1 := by decide +kernel
  rw [Max.ProjectedCoarseCondensation.exists_hidden_iff symmetric cross, schur, one_mulVec]

private def smallMetric : Matrix (Fin 1) (Fin 1) ℚ := !![1/4]

private def referenceTail : Matrix (Fin 1) (Fin 1) ℚ := !![3/16]

/-- The omitted tail fits the half-unit reference budget. In the physical
metric `1/4` it exceeds the half-unit budget and its removal loses the target. -/
theorem reference_tail_needs_conversion :
    QuadraticNonnegative referenceTail ∧
      EnergyLe (((1/2 : ℚ) + 1/2) • smallMetric) smallMetric ∧
      EnergyLe referenceTail ((1/2 : ℚ) • 1) ∧
      ¬ EnergyLe referenceTail ((1/2 : ℚ) • smallMetric) ∧
      ¬ EnergyLe ((1/2 : ℚ) • smallMetric) (smallMetric - referenceTail) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [energy_one_coordinate]
    exact mul_nonneg (by decide +kernel) (sq_nonneg _)
  all_goals (rw [energyLe_one_coordinate]; decide +kernel)

end Max.ProjectedCoarseCorrection.Controls

/-- info: 'Max.ProjectedCoarseCorrection.Controls.full_pressure_image_can_miss_target' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.Controls.full_pressure_image_can_miss_target

/-- info: 'Max.ProjectedCoarseCorrection.Controls.independent_primal_columns_can_be_pressure_invisible'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.Controls.independent_primal_columns_can_be_pressure_invisible

/-- info: 'Max.ProjectedCoarseCorrection.Controls.zero_image_column_can_change_correction' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.Controls.zero_image_column_can_change_correction

/-- info: 'Max.ProjectedCoarseCorrection.Controls.reference_tail_needs_conversion' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.Controls.reference_tail_needs_conversion

/-- info: 'Max.ProjectedCoarseCorrection.Controls.singular_hidden_block_preserves_visible_solution'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ProjectedCoarseCorrection.Controls.singular_hidden_block_preserves_visible_solution
