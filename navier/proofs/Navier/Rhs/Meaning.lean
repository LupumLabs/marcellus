import Navier.Rhs.Evaluation
import Navier.Endpoint.Bounds
import Mathlib.Algebra.BigOperators.Field

/-! The returned numerator measures the existing stored-rate ODE operator. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.Signed
open reference.signed
open Navier.SourceProofs.Arithmetic
open reference.rhs

namespace Navier.SourceProofs.RhsAudit

def inputRing (words : Words) (valid : InputAdmitted words) : Navier.Endpoint.Ring :=
  ⟨words.source.val.length, valid.minimum, valid.maximum,
    ⟨words.right_rate, valid.right⟩, ⟨words.left_rate, valid.left⟩⟩

noncomputable def storedField (words : Slice Std.U64) (cells : Nat) : Fin cells → ℝ :=
  fun cell => (signedWord words.val[cell.val]! : ℝ) / (2 : ℝ) ^ 1074

theorem rotation_next_value {count : Nat} (cell : Fin count) :
    (finRotate count cell).val = (cell.val + 1) % count := by
  letI : NeZero count := cell.neZero
  rw [finRotate_apply]
  change (cell.val + 1 % count) % count = (cell.val + 1) % count
  exact Nat.add_mod_mod _ _ _

theorem rotation_previous_value {count : Nat} (cell : Fin count) :
    ((finRotate count).symm cell).val = if cell.val = 0 then count - 1 else cell.val - 1 := by
  have roundtrip : finRotate count (previousCell cell) = cell := by
    apply Fin.ext
    rw [rotation_next_value]
    dsimp only [previousCell]
    by_cases zero : cell.val = 0
    · rw [if_pos zero, Nat.sub_add_cancel (by have := cell.isLt; omega), Nat.mod_self]
      exact zero.symm
    · rw [if_neg zero, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt cell.isLt]
  calc
    _ = ((finRotate count).symm (finRotate count (previousCell cell))).val :=
      congrArg (fun index => ((finRotate count).symm index).val) roundtrip.symm
    _ = (previousCell cell).val := by rw [Equiv.symm_apply_apply]
    _ = _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem cell_error_denotes (words : Words) (valid : InputAdmitted words)
    (cell : Fin words.source.val.length) :
    (wordCellValue words cell.val : ℝ) / (2 : ℝ) ^ 2148 =
      (inputRing words valid).generator (storedField words.source words.source.val.length) cell -
        storedField words.derivative words.source.val.length cell := by
  have squared : (2 : ℝ) ^ 2148 = ((2 : ℝ) ^ 1074) ^ 2 := by rw [← pow_mul]
  rw [Navier.Endpoint.Ring.generator_apply]
  simp only [Navier.Endpoint.Ring.outgoing,
    inputRing, storedField, Navier.Endpoint.decode, Rat.cast_add, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    wordCellValue, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat, squared]
  rw [rotation_previous_value, rotation_next_value]
  generalize scale_eq : (2 : ℝ) ^ 1074 = scale
  have nonzero : scale ≠ 0 := by rw [← scale_eq]; positivity
  field_simp
  ring

theorem numerator_denotes (words : Words) (valid : InputAdmitted words) :
    (wordNumerator words : ℝ) / (2 : ℝ) ^ 2148 =
      Navier.Endpoint.distance
        ((inputRing words valid).generator (storedField words.source words.source.val.length))
        (storedField words.derivative words.source.val.length) := by
  simp only [wordNumerator, Nat.cast_sum, Finset.sum_div, Navier.Endpoint.distance]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro cell _
  rw [← cell_error_denotes words valid cell, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 2148), Nat.cast_natAbs, Int.cast_abs]

theorem successful_distance (words : Words) (budget next : AuditBudget) (residual : Residual)
    (actual : evaluate words budget = ok (.Ok residual, next)) :
    ∃ valid : InputAdmitted words,
      residual.words = words ∧ next.remaining.val + 1 = budget.remaining.val ∧
      (denote residual.numerator : ℝ) / (2 : ℝ) ^ 2148 =
        Navier.Endpoint.distance
          ((inputRing words valid).generator (storedField words.source words.source.val.length))
          (storedField words.derivative words.source.val.length) ∧
      denote residual.numerator < 2 ^ 4205 := by
  obtain ⟨retained, debit, valid, arithmetic, bound⟩ := successful_numerator words budget next residual actual
  exact ⟨valid, retained, debit, by rw [arithmetic]; exact numerator_denotes words valid, bound⟩

end Navier.SourceProofs.RhsAudit

/-- info: 'Navier.SourceProofs.RhsAudit.inputRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.inputRing

/-- info: 'Navier.SourceProofs.RhsAudit.storedField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.storedField

/-- info: 'Navier.SourceProofs.RhsAudit.rotation_next_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.rotation_next_value

/-- info: 'Navier.SourceProofs.RhsAudit.rotation_previous_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.rotation_previous_value

/-- info: 'Navier.SourceProofs.RhsAudit.cell_error_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.cell_error_denotes

/-- info: 'Navier.SourceProofs.RhsAudit.numerator_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.numerator_denotes

/-- info: 'Navier.SourceProofs.RhsAudit.successful_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.successful_distance
