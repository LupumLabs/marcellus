import Max.Whitney.WhitneyDiamondLedgerData

/-!
# Diamond ledger step checks

Kernel checks of the rational identities of the three nontrivial steps among
the literal tables of `WhitneyDiamondLedgerData`.
`proofs/whitney-diamond-ledger-tables.py` rebuilds those tables from the
diamond geometry. Lean checks the identities, not the geometry.
-/

namespace Max.WhitneyDiamondLedgerData

open Matrix

set_option autoImplicit false

/-- The data of one nontrivial step: an active basis, a splitting of the source coordinates,
the target solve of the active basis, the active Gram, the residual Gram, the read increments, a
weight, a coefficient, and a unit lower factor with pivots. -/
structure StepData where
  active : Matrix (Fin 8) (Fin 3) ℚ
  coordinates : Matrix (Fin 3) (Fin 8) ℚ
  complement : Matrix (Fin 8) (Fin 5) ℚ
  solve : Matrix (Fin 8) (Fin 3) ℚ
  gram : Matrix (Fin 3) (Fin 3) ℚ
  residual : Matrix (Fin 3) (Fin 3) ℚ
  increments : Matrix (Fin 1) (Fin 3) ℚ
  weight : ℚ
  coefficient : ℚ
  lower : Matrix (Fin 3) (Fin 3) ℚ
  pivots : Fin 3 → ℚ

/-- The rational identities of one step with source Gram `Ms`, target Gram `Mt`, target-source
cross Gram `Bts`, start-source and start-target cross Grams `B0s` and `B0t`, source coarse basis
`Xs`, and start read coefficients `e`. -/
structure StepData.Checks (s : StepData) (Ms Mt Bts B0s B0t : Matrix (Fin 8) (Fin 8) ℚ)
    (Xs : Matrix (Fin 8) (Fin 5) ℚ) (e : Matrix (Fin 8) (Fin 1) ℚ) : Prop where
  split : s.active * s.coordinates + s.complement * (Xsᵀ * Ms) = 1
  orthogonal : s.activeᵀ * Btsᵀ = s.solveᵀ * Mt
  gram : s.activeᵀ * Ms * s.active = s.gram
  residual : s.activeᵀ * Ms * s.active - s.activeᵀ * Btsᵀ * s.solve -
    s.solveᵀ * Bts * s.active + s.solveᵀ * Mt * s.solve = s.residual
  increments : eᵀ * B0s * s.active - eᵀ * B0t * s.solve = s.increments
  factor : (2 * s.coefficient) • s.residual - s.weight • (s.incrementsᵀ * s.increments) -
    s.weight⁻¹ • s.gram = s.lower * diagonal s.pivots * s.lowerᵀ
  weight_pos : 0 < s.weight
  pivots_nonneg : ∀ i, 0 ≤ s.pivots i

/-- Step 0, mesh 0 to mesh 1. -/
def first : StepData :=
  ⟨active0, coordinates0, complement0, solve0, gram0, residual0, increments0, weight0,
    coefficient0, lower0, pivots0⟩

/-- Step 1, mesh 1 to mesh 2. -/
def second : StepData :=
  ⟨active1, coordinates1, complement1, solve1, gram1, residual1, increments1, weight1,
    coefficient1, lower1, pivots1⟩

/-- Step 2, mesh 2 to mesh 3. -/
def third : StepData :=
  ⟨active2, coordinates2, complement2, solve2, gram2, residual2, increments2, weight2,
    coefficient2, lower2, pivots2⟩

theorem first_checks : first.Checks mass0 mass1 step0 mass0 step0ᵀ coarse0 representative := by
  constructor <;> decide +kernel

theorem second_checks :
    second.Checks mass1 mass2 step1 step0ᵀ startSecond coarse1 representative := by
  constructor <;> decide +kernel

theorem third_checks :
    third.Checks mass2 mass3 step2 startSecond step3 coarse2 representative := by
  constructor <;> decide +kernel

end Max.WhitneyDiamondLedgerData
