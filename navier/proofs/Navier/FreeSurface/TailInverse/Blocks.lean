import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Rat.BigOperators

/-! Exact weighted column checks for the retained, unresolved-depth and horizontal-tail blocks.

The entries majorize the full assembled left defect `1 - B ∘ L`. To apply the bound,
provide the constrained state space with its weighted sum norm and bound the actual defect
on that space, including each directed coupling. A strict bound permits a Neumann inverse
of `B ∘ L` on the complete state space. Recovering both sides of the inverse of `L` by
cancelling `B` requires injectivity of the whole preconditioner on the residual space. -/

open scoped BigOperators

set_option autoImplicit false

namespace Navier.FreeSurface.TailInverse

/-- `F`, `D` and `Q`, respectively. -/
inductive Block where
  | retained
  | depth
  | tail
  deriving DecidableEq

instance : Fintype Block where
  elems := {.retained, .depth, .tail}
  complete := by intro block; cases block <;> simp

structure BlockLedger where
  weight : Block → ℚ
  /-- `entry row column` bounds the action from the input column to the output row. -/
  entry : Block → Block → ℚ
  z : ℚ

namespace BlockLedger

def columnSum (ledger : BlockLedger) (column : Block) : ℚ :=
  ∑ row, ledger.weight row * ledger.entry row column

def Valid (ledger : BlockLedger) : Prop :=
  (∀ block, 0 < ledger.weight block) ∧
  (∀ row column, 0 ≤ ledger.entry row column) ∧
  0 ≤ ledger.z ∧ ledger.z < 1 ∧
  ∀ column, ledger.columnSum column ≤ ledger.z * ledger.weight column

instance (ledger : BlockLedger) : Decidable ledger.Valid := by
  unfold Valid
  infer_instance

/-- Recompute all signs and all three weighted column sums over the rationals. -/
def check (ledger : BlockLedger) : Bool := decide ledger.Valid

theorem check_eq_true (ledger : BlockLedger) : ledger.check = true ↔ ledger.Valid :=
  decide_eq_true_iff

noncomputable def weightedSum (ledger : BlockLedger) (x : Block → ℝ) : ℝ :=
  ∑ block, (ledger.weight block : ℝ) * x block

/-- Transfer componentwise upper bounds through the checked weighted column sums. -/
theorem weightedSum_le (ledger : BlockLedger) (accepted : ledger.check = true)
    {x y : Block → ℝ} (hx : ∀ column, 0 ≤ x column)
    (rows : ∀ row, y row ≤ ∑ column, (ledger.entry row column : ℝ) * x column) :
    ledger.weightedSum y ≤ (ledger.z : ℝ) * ledger.weightedSum x := by
  obtain ⟨weights, _, _, _, columns⟩ := ledger.check_eq_true.mp accepted
  have hweight (row : Block) : 0 ≤ (ledger.weight row : ℝ) :=
    (Rat.cast_pos.mpr (weights row)).le
  have hcolumn (column : Block) :
      (∑ row, (ledger.weight row : ℝ) * (ledger.entry row column : ℝ)) ≤
        (ledger.z : ℝ) * (ledger.weight column : ℝ) := by
    have hcast : (ledger.columnSum column : ℝ) ≤ ((ledger.z * ledger.weight column : ℚ) : ℝ) :=
      Rat.cast_le.mpr (columns column)
    simpa only [columnSum, Rat.cast_sum, Rat.cast_mul] using hcast
  calc
    ledger.weightedSum y ≤
        ∑ row, (ledger.weight row : ℝ) * (∑ column, (ledger.entry row column : ℝ) * x column) :=
      Finset.sum_le_sum fun row _ => mul_le_mul_of_nonneg_left (rows row) (hweight row)
    _ = ∑ column, (∑ row, (ledger.weight row : ℝ) * (ledger.entry row column : ℝ)) * x column := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ column, ((ledger.z : ℝ) * (ledger.weight column : ℝ)) * x column :=
      Finset.sum_le_sum fun column _ => mul_le_mul_of_nonneg_right (hcolumn column) (hx column)
    _ = (ledger.z : ℝ) * ledger.weightedSum x := by
      simp only [weightedSum, Finset.mul_sum, mul_assoc]

noncomputable def weightedNorm {X : Block → Type*} [∀ block, Norm (X block)]
    (ledger : BlockLedger) (x : ∀ block, X block) : ℝ :=
  ledger.weightedSum fun block => ‖x block‖

theorem weightedNorm_le {X : Block → Type*} [∀ block, SeminormedAddCommGroup (X block)]
    (ledger : BlockLedger) (accepted : ledger.check = true) {x y : ∀ block, X block}
    (rows : ∀ row, ‖y row‖ ≤ ∑ column, (ledger.entry row column : ℝ) * ‖x column‖) :
    ledger.weightedNorm y ≤ (ledger.z : ℝ) * ledger.weightedNorm x :=
  ledger.weightedSum_le accepted (fun block => norm_nonneg (x block)) rows

/-- Apply the checked column bound to a bounded operator on the actual normed state space. -/
theorem opNorm_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {E : Block → Type*} [∀ block, SeminormedAddCommGroup (E block)]
    (ledger : BlockLedger) (accepted : ledger.check = true) (defect : X →L[𝕜] X)
    (split : X → ∀ block, E block)
    (splitNorm : ∀ x, ‖x‖ = ledger.weightedNorm (split x))
    (rows : ∀ x row, ‖split (defect x) row‖ ≤
      ∑ column, (ledger.entry row column : ℝ) * ‖split x column‖) :
    ‖defect‖ ≤ (ledger.z : ℝ) := by
  obtain ⟨_, _, hz, _, _⟩ := ledger.check_eq_true.mp accepted
  apply defect.opNorm_le_bound (Rat.cast_nonneg.mpr hz)
  intro x
  simpa only [splitNorm] using ledger.weightedNorm_le accepted (rows x)

end BlockLedger

end Navier.FreeSurface.TailInverse
