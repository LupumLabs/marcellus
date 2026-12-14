import Navier.Handoff.EncodingLimit
import Navier.Verification.UniformHandoff

/-! Complete native fields carry an absolute encoding allowance through conservative advances. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Handoff
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory
open Navier.Semantics.ShellHandoff Navier.Semantics.MovingRadial
open reference.handoff reference.handoff.rounding reference.handoff.collection
open Finset

namespace Navier.Verification.CollectedHandoff

open ShellHandoff

noncomputable section

def stored (words : Words) (output : Array Std.U64 4096#usize)
    (cell : Fin words.capacities.val.length) : ℝ :=
  (Word.magnitude output.val[cell.val]! : ℝ) / 2 ^ 1074

def error (words : Words) (valid : Admitted words) (output : Array Std.U64 4096#usize)
    (cell : Fin words.capacities.val.length) : ℝ :=
  |stored words output cell - (plan words valid).lift (volume words) (amount words) cell|

def boundValue (bound : EncodingBound) : ℝ := (denote bound.numerator : ℝ) / 2 ^ 1074

def limitValue (limit : EncodingLimit) : ℝ := (Word.magnitude limit.bits : ℝ) / 2 ^ 1074

private theorem cast_distance (a b : Nat) : (Nat.dist a b : ℝ) = |(b : ℝ) - (a : ℝ)| := by
  rcases le_total a b with ordered | ordered
  · rw [Nat.dist_eq_sub_of_le ordered, Nat.cast_sub ordered, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast ordered)
  · rw [Nat.dist_eq_sub_of_le_right ordered, Nat.cast_sub ordered, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast ordered)

private theorem rational_distance (a b d : Nat) (positive : 0 < d) :
    |(b : ℝ) / 2 ^ 1074 - (a : ℝ) / ((d : ℝ) * 2 ^ 1074)| =
      (Nat.dist a (d * b) : ℝ) / ((d : ℝ) * 2 ^ 1074) := by
  have d_positive : (0 : ℝ) < d := by exact_mod_cast positive
  have difference : (b : ℝ) / 2 ^ 1074 - (a : ℝ) / ((d : ℝ) * 2 ^ 1074) =
      (((d * b : Nat) : ℝ) - (a : ℝ)) / ((d : ℝ) * 2 ^ 1074) := by
    push_cast
    field_simp
  rw [difference, abs_div, abs_of_pos (mul_pos d_positive (by positivity)), cast_distance]

theorem cell_error (words : Words) (valid : Admitted words) (output : Array Std.U64 4096#usize)
    (cell : Fin words.capacities.val.length) :
    error words valid output cell =
      (Encoding.errorNumerator words words.owners.val[cell.val]!.val cell.val output.val[cell.val]! : ℝ) /
        ((groupSum words.owners words.capacities words.owners.val[cell.val]!.val
          words.capacities.val.length : ℝ) * 2 ^ 1074) := by
  rw [error, stored, lift_units]
  exact rational_distance _ _ _ (valid.2 _ (valid.1.owners cell.val cell.isLt)).2.2.1

theorem group_error (words : Words) (valid : Admitted words) (output : Array Std.U64 4096#usize)
    (group : Fin words.amounts.val.length) :
    (plan words valid).aggregate (error words valid output) group =
      (Encoding.groupError words group.val output words.capacities.val.length : ℝ) /
        ((groupSum words.owners words.capacities group.val words.capacities.val.length : ℝ) * 2 ^ 1074) := by
  simp only [Coarsening.aggregate, plan, Fin.ext_iff]
  calc
    _ = (∑ cell : Fin words.capacities.val.length,
        ((if words.owners.val[cell.val]!.val = group.val then
          Encoding.errorNumerator words group.val cell.val output.val[cell.val]! else 0 : Nat) : ℝ)) /
        ((groupSum words.owners words.capacities group.val words.capacities.val.length : ℝ) * 2 ^ 1074) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro cell _
      split_ifs with owned
      · rw [cell_error, owned]
      · simp
    _ = _ := by
      rw [← Nat.cast_sum]
      have grouped := Fin.sum_univ_eq_sum_range
        (fun cell => if words.owners.val[cell]!.val = group.val then
          Encoding.errorNumerator words group.val cell output.val[cell]! else 0)
        words.capacities.val.length
      exact congrArg (fun total : Nat => (total : ℝ) /
        ((groupSum words.owners words.capacities group.val words.capacities.val.length : ℝ) * 2 ^ 1074)) grouped

theorem reported_l1 (words : Words) (valid : Admitted words) (output : Array Std.U64 4096#usize)
    (bound : EncodingBound) (report : Encoding.Report words output bound) :
    (∑ cell, error words valid output cell) ≤ boundValue bound := by
  obtain ⟨charges, total, bounded⟩ := report.2
  calc
    _ = ∑ group, (plan words valid).aggregate (error words valid output) group :=
      (Coarsening.aggregate_total _ _).symm
    _ ≤ ∑ group : Fin words.amounts.val.length, (charges group.val : ℝ) / 2 ^ 1074 := by
      apply Finset.sum_le_sum
      intro group _
      rw [group_error]
      have positive : (0 : ℝ) < groupSum words.owners words.capacities group.val words.capacities.val.length :=
        by exact_mod_cast (valid.2 group.val group.isLt).2.2.1
      have numerator : (Encoding.groupError words group.val output words.capacities.val.length : ℝ) ≤
          (charges group.val : ℝ) * (groupSum words.owners words.capacities group.val words.capacities.val.length : ℝ) :=
        by exact_mod_cast (bounded group.val group.isLt).1.1
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ positive).2 numerator) (by positivity)
    _ = boundValue bound := by
      rw [← Finset.sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range]
      exact congrArg (fun n : Nat => (n : ℝ) / 2 ^ 1074) total.symm

theorem reported_cells (words : Words) (accepted : Liftable)
    (admission : admit_lift words = ok (.Ok accepted)) (output : Array Std.U64 4096#usize)
    (bound : EncodingBound) (report : Encoding.Report words output bound) :
    ∃ cells : Fin words.capacities.val.length → RoundedCell,
      (∀ cell, ShellHandoff.Produced words cell (cells cell)) ∧
      ∀ cell, (cells cell).word = output.val[cell.val]! := by
  have retained := (accepted_words words accepted admission).1
  have canonical : accepted = ⟨words⟩ := by cases accepted; congr
  have each : ∀ cell : Fin words.capacities.val.length, ∃ result,
      ShellHandoff.Produced words cell result ∧ result.word = output.val[cell.val]! := by
    intro cell
    obtain ⟨group, prepared, index, index_value, result, called, same⟩ := report.1 cell.val cell.isLt
    exact ⟨result, ⟨accepted, group, index, admission, by simpa only [canonical] using prepared,
      index_value, called⟩, same⟩
  choose cells actual same using each
  exact ⟨cells, actual, same⟩

theorem reported_range (words : Words) (accepted : Liftable)
    (admission : admit_lift words = ok (.Ok accepted)) (valid : Admitted words)
    (output : Array Std.U64 4096#usize) (bound : EncodingBound)
    (report : Encoding.Report words output bound) (cell : Fin words.capacities.val.length) :
    stored words output cell ∈ Set.Icc (0 : ℝ) (volume words cell) := by
  obtain ⟨cells, actual, same⟩ := reported_cells words accepted admission output bound report
  simpa only [encoded, stored, same cell] using
    (produced_cell words valid cell (cells cell) (actual cell)).2.1

theorem reported_ledger_bound (words : Words) (accepted : Liftable)
    (admission : admit_lift words = ok (.Ok accepted)) (output : Array Std.U64 4096#usize)
    (bound : EncodingBound) (report : Encoding.Report words output bound) (stock escaped : ℝ) :
    |(∑ p, account stock (stored words output) escaped p) -
      (∑ p, account stock (amount words) escaped p)| ≤ boundValue bound := by
  have valid := (accepted_words words accepted admission).2
  obtain ⟨cells, actual, same⟩ := reported_cells words accepted admission output bound report
  have encoded_values : (fun cell => encoded (cells cell)) = stored words output := by
    funext cell
    simp only [encoded, stored, same cell]
  have errors : (fun cell => |encodingError (cells cell)|) = error words valid output := by
    funext cell
    rw [← (produced_cell words valid cell (cells cell) (actual cell)).2.2]
    rw [show encoded (cells cell) = stored words output cell from congrFun encoded_values cell]
    rfl
  have ledger := produced_ledger_bound words valid stock escaped cells actual
  rw [encoded_values, errors] at ledger
  exact ledger.trans (reported_l1 words valid output bound report)

theorem accepted_checked (words : Words) (accepted : Liftable) (budget next : ReconstructionBudget)
    (field : UniformField) (word : Std.U64) (limit : EncodingLimit) (checked : CheckedUniformField)
    (admission : admit_lift words = ok (.Ok accepted))
    (construction : Liftable.reconstruct_uniform accepted budget = ok (.Ok field, next))
    (allowance : EncodingLimit.from_bits word = ok (.Ok limit))
    (actual : UniformField.check field limit = ok (.Ok checked)) :
    checked.field.words = words ∧ checked.limit.bits = word ∧
      next.remaining.val + 1 = budget.remaining.val ∧
      ∃ valid : Admitted words,
        (∀ cell, stored words checked.field.amounts cell ∈ Set.Icc (0 : ℝ) (volume words cell)) ∧
        (∑ cell, error words valid checked.field.amounts cell) ≤ limitValue checked.limit := by
  obtain ⟨retained, valid, report, debit⟩ := Encoding.accepted_field words accepted budget next field admission construction
  have decoded := Encoding.limit_spec word
  simp only [allowance, WP.spec_ok] at decoded
  have certified := Encoding.check_spec field limit decoded.2
  simp only [actual, WP.spec_ok] at certified
  obtain ⟨same_field, same_limit, within⟩ := certified
  refine ⟨same_field ▸ retained, same_limit ▸ decoded.1, debit, valid, ?_, ?_⟩
  · intro cell
    rw [same_field]
    exact reported_range words accepted admission valid field.amounts field.bound report cell
  · rw [same_field, same_limit]
    apply (reported_l1 words valid field.amounts field.bound report).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast within) (by positivity)

theorem checked_between_advances (words : Words) (accepted : Liftable)
    (budget next : ReconstructionBudget) (field : UniformField) (word : Std.U64)
    (limit : EncodingLimit) (checked : CheckedUniformField)
    (admission : admit_lift words = ok (.Ok accepted))
    (construction : Liftable.reconstruct_uniform accepted budget = ok (.Ok field, next))
    (allowance : EncodingLimit.from_bits word = ok (.Ok limit))
    (actual : UniformField.check field limit = ok (.Ok checked))
    (stock₀ escaped₀ stock₁ escaped₁ : ℝ) (initial : Fin words.amounts.val.length → ℝ)
    (before : Fin (words.amounts.val.length + 1) → ℝ)
    (after : Fin (words.capacities.val.length + 1) → ℝ)
    (evolution : account stock₁ (amount words) escaped₁ = advance (account stock₀ initial escaped₀) before) :
    |(∑ p, advance (account stock₁ (stored words checked.field.amounts) escaped₁) after p) -
      (∑ p, account stock₀ initial escaped₀ p)| ≤ limitValue checked.limit := by
  obtain ⟨_, _, report, _⟩ := Encoding.accepted_field words accepted budget next field admission construction
  have decoded := Encoding.limit_spec word
  simp only [allowance, WP.spec_ok] at decoded
  have certified := Encoding.check_spec field limit decoded.2
  simp only [actual, WP.spec_ok] at certified
  obtain ⟨same_field, same_limit, within⟩ := certified
  have prior_total : (∑ p, account stock₀ initial escaped₀ p) =
      ∑ p, account stock₁ (amount words) escaped₁ p := by
    rw [evolution, advance_total]
  rw [advance_total, prior_total, same_field, same_limit]
  apply (reported_ledger_bound words accepted admission field.amounts field.bound report stock₁ escaped₁).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast within) (by positivity)

end

end Navier.Verification.CollectedHandoff

/-- info: 'Navier.Verification.CollectedHandoff.cell_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.cell_error

/-- info: 'Navier.Verification.CollectedHandoff.group_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.group_error

/-- info: 'Navier.Verification.CollectedHandoff.reported_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.reported_l1

/-- info: 'Navier.Verification.CollectedHandoff.reported_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.reported_cells

/-- info: 'Navier.Verification.CollectedHandoff.reported_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.reported_range

/-- info: 'Navier.Verification.CollectedHandoff.reported_ledger_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.reported_ledger_bound

/-- info: 'Navier.Verification.CollectedHandoff.accepted_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.accepted_checked

/-- info: 'Navier.Verification.CollectedHandoff.checked_between_advances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CollectedHandoff.checked_between_advances
