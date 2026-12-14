import Navier.FreeSurface.TailInverse.Blocks
import Mathlib.Tactic.NormNum

/-! Exact examples and controls for the three-block column checker. -/

open scoped BigOperators

set_option autoImplicit false

namespace Navier.FreeSurface.TailInverse.BlocksRegressions

/-- A synthetic three-block ledger using the pilot's two-block arithmetic example and zero depth entries. -/
def pilotLedger : BlockLedger where
  weight
    | .tail => 5 / 3
    | _ => 1
  entry
    | .retained, .retained => 1 / 8
    | .retained, .tail => 1 / 2
    | .tail, .retained => 1 / 4
    | .tail, .tail => 1 / 4
    | _, _ => 0
  z := 11 / 20

theorem pilotLedger_accepted : pilotLedger.check = true := by decide +kernel

theorem pilotLedger_column_sums :
    pilotLedger.columnSum .retained = 13 / 24 ∧
    pilotLedger.columnSum .depth = 0 ∧
    pilotLedger.columnSum .tail = 11 / 12 ∧
    pilotLedger.columnSum .tail / pilotLedger.weight .tail = pilotLedger.z := by decide +kernel

theorem transposed_pilot_rejected :
    ({ pilotLedger with entry := fun row column => pilotLedger.entry column row }).check = false := by
  decide +kernel

def directionalLedger : BlockLedger where
  weight
    | .tail => 2
    | _ => 1
  entry
    | .retained, .tail | .depth, .tail => 3 / 4
    | _, _ => 0
  z := 3 / 4

def directionalUnweighted : BlockLedger := { directionalLedger with weight := fun _ => 1 }

theorem directional_weighting_necessary :
    directionalLedger.check = true ∧ directionalUnweighted.check = false ∧
    directionalUnweighted.columnSum .tail = 3 / 2 := by decide +kernel

def matrixDefect {K : Type*} [DivisionRing K] (ledger : BlockLedger) (x : Block → K)
    (row : Block) : K :=
  ∑ column, (ledger.entry row column : K) * x column

def matrixPreconditioned (ledger : BlockLedger) (x : Block → ℚ) (row : Block) : ℚ :=
  x row - matrixDefect ledger x row

private def unitBlock {K : Type*} [Zero K] [One K] (selected row : Block) : K :=
  if row = selected then 1 else 0

private theorem sum_blocks {K : Type*} [AddCommMonoid K] (f : Block → K) :
    (∑ block, f block) = f .retained + f .depth + f .tail := by
  change (∑ block ∈ ({.retained, .depth, .tail} : Finset Block), f block) = _
  simp [Finset.sum_insert, add_assoc]

/-- Each unweighted row passes at `3/4`, while the unit tail source has output sum `3/2`. -/
theorem directional_row_bound_fails_in_sum_norm :
    (∀ row, (∑ column, directionalUnweighted.entry row column) ≤ directionalUnweighted.z) ∧
    directionalUnweighted.weightedNorm
      (matrixDefect directionalUnweighted (unitBlock .tail : Block → ℝ)) = 3 / 2 ∧
    directionalUnweighted.weightedNorm (unitBlock .tail : Block → ℝ) = 1 := by
  refine ⟨by decide +kernel, ?_⟩
  norm_num [-Rat.norm_cast_real, BlockLedger.weightedNorm, BlockLedger.weightedSum, sum_blocks,
    matrixDefect, directionalUnweighted, directionalLedger, unitBlock, Real.norm_eq_abs,
    show Block.retained ≠ Block.tail by decide,
    show Block.depth ≠ Block.tail by decide]

private theorem not_injective_of_kernel (ledger : BlockLedger) (x : Block → ℚ) (block : Block)
    (nonzero : x block ≠ 0) (kernel : ∀ row, matrixPreconditioned ledger x row = 0) :
    ¬ Function.Injective (matrixPreconditioned ledger) := by
  intro hinjective
  have heq : matrixPreconditioned ledger x = matrixPreconditioned ledger 0 := by
    funext row
    rw [kernel row]
    simp [matrixPreconditioned, matrixDefect]
  exact nonzero (congrFun (hinjective heq) block)

def depthLedger : BlockLedger :=
  { pilotLedger with entry := fun
      | .depth, .depth => 1
      | row, column => pilotLedger.entry row column }

/-- Dropping the unresolved-depth defect preserves the pilot check and hides a kernel. -/
theorem unresolvedDepth_can_hide_singularity :
    pilotLedger.check = true ∧ depthLedger.check = false ∧
    ¬ Function.Injective (matrixPreconditioned depthLedger) := by
  refine ⟨pilotLedger_accepted, by decide +kernel, ?_⟩
  apply not_injective_of_kernel depthLedger (unitBlock .depth) .depth
  · decide +kernel
  · decide +kernel

def coupledLedger : BlockLedger where
  weight
    | .tail => 4
    | _ => 1
  entry
    | .retained, .tail => 2
    | .tail, .retained => 1 / 2
    | _, _ => 0
  z := 1 / 2

def omittedReverseLedger : BlockLedger :=
  { coupledLedger with entry := fun
      | .tail, .retained => 0
      | row, column => coupledLedger.entry row column }

private def coupledKernel : Block → ℚ
  | .retained => 2
  | .tail => 1
  | .depth => 0

/-- The retained and tail diagonal identities still leave a kernel when the couplings have product one. -/
theorem omitted_reverse_coupling_can_hide_singularity :
    omittedReverseLedger.check = true ∧ coupledLedger.check = false ∧
    ¬ Function.Injective (matrixPreconditioned coupledLedger) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  apply not_injective_of_kernel coupledLedger coupledKernel .tail
  · decide +kernel
  · decide +kernel

theorem threshold_one_rejected :
    ({ depthLedger with z := 1 }).check = false ∧
    (∀ column, depthLedger.columnSum column ≤ depthLedger.weight column) := by decide +kernel

theorem rejects_invalid_rational_data :
    ({ pilotLedger with weight := fun block =>
        if block = Block.depth then 0 else pilotLedger.weight block }).check = false ∧
    ({ pilotLedger with entry := fun row column =>
        if row = Block.depth ∧ column = Block.depth then -1 else pilotLedger.entry row column }).check = false ∧
    ({ pilotLedger with z := -1 }).check = false := by decide +kernel

theorem zero_defect_accepted :
    ({ weight := fun _ => 1, entry := fun _ _ => 0, z := 0 } : BlockLedger).check = true := by decide +kernel

end Navier.FreeSurface.TailInverse.BlocksRegressions
