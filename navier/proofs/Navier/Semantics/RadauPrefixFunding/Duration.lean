import Navier.Semantics.RadauPrefixFunding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Even with a frozen positive affine rate, first debit can peak inside a
duration interval. Its physical transfer uses the same duration as the steps. -/

namespace Navier.Semantics.RadauPrefixFunding.DurationCorner

set_option autoImplicit false

def rate : Quadratic := ⟨0, -3 / 4, 25 / 4⟩

def fineStart : ℚ := -1601 / 256

theorem rate_pos {θ : ℚ} (within : θ ≤ 1) : 0 < rate.eval θ := by
  norm_num [rate, Quadratic.eval]
  linarith

theorem halfTransfer_eq (h : ℚ) : rate.halfTransfer h = 97 / 32 * h := by
  rw [rate.halfTransfer_eq_quadrature]
  norm_num [rate, Quadratic.eval]
  ring

def debit (h : ℚ) (positive : 0 < h) : ℚ :=
  (rate.prefix h positive).debit fineStart

theorem debit_eq (h : ℚ) (positive : 0 < h) :
    debit h positive = 3169 / 2048 * h * (1 / 8 - h) ^ 2 := by
  rw [debit, Plan.debit_eq, Plan.inputs_eq]
  change h * (3 * (fineStart + (1 + h / 3) * rate.eval (1 / 6) -
      rate.halfTransfer h / 3) ^ 2 + (fineStart + rate.halfTransfer h +
      8 * rate.halfTransfer h / h - 3 * rate.eval (1 / 6)) ^ 2) / 8 = _
  have quotient : 8 * (97 / 32 * h) / h = 97 / 4 := by
    field_simp [positive.ne']
    ring
  rw [halfTransfer_eq, quotient]
  norm_num [fineStart, rate, Quadratic.eval]
  ring

private theorem peak_gap (h : ℚ) (positive : 0 < h) :
    debit (1 / 24) (by norm_num) - debit h positive =
      3169 / 2048 * (h - 1 / 24) ^ 2 * (1 / 6 - h) := by
  rw [debit_eq, debit_eq]
  ring

theorem interior_maximum {h : ℚ} (positive : 0 < h) (bounded : h ≤ 1 / 8) :
    debit h positive ≤ debit (1 / 24) (by norm_num) := by
  rw [← sub_nonneg, peak_gap]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)

/-- A budget that covers both corners can still fail at an admissible duration. -/
theorem corners_miss_budget :
    debit (1 / 48) (by norm_num) ≤ 60211 / 150994944 ∧
    debit (1 / 8) (by norm_num) ≤ 60211 / 150994944 ∧
    60211 / 150994944 < debit (1 / 24) (by norm_num) := by
  norm_num [debit_eq]

end Navier.Semantics.RadauPrefixFunding.DurationCorner
