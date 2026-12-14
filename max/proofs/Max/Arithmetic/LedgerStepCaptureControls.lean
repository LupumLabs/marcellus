import Max.Arithmetic.LedgerStepCaptureSound

/-!
# A zero pivot denominator outside `Positive`

`zeroPivot` has the residual table `[[1, 2], [2, 1]]`, zero Gram table and reads, weight `1` and
coefficient `1/2`, so `W = [[1, 2], [2, 1]]`, which is indefinite. Its lower factor is the identity
and its pivots are zero over the denominator `0`, which `Positive` excludes and the public
`NonZeroU64` field cannot hold. `zero_pivot_accepted`: the extracted kernel accepts it, because
the zero denominator makes the factor multiplier zero and the pivots are zero, so every cleared
residual entry is zero. `zero_pivot_model`: the model, which decodes the denominator as one,
rejects it in row 0.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource

set_option autoImplicit false

/-- The zero-denominator control. -/
def zeroPivot : ledger_step.kernel.Tables where
  dimension := 2#usize
  gram := ⟨[0#i128, 0#i128, 0#i128, 0#i128], by scalar_tac⟩
  gram_denominator := 1#u64
  residual := ⟨[1#i128, 2#i128, 2#i128, 1#i128], by scalar_tac⟩
  residual_denominator := 1#u64
  read := ⟨[0#i128, 0#i128], by scalar_tac⟩
  read_denominator := 1#u64
  weight_numerator := 1#u64
  weight_denominator := 1#u64
  coefficient_numerator := 1#u64
  coefficient_denominator := 2#u64
  lower := ⟨[1#i128, 0#i128, 0#i128, 1#i128], by scalar_tac⟩
  lower_denominator := 1#u64
  pivots := ⟨[0#i128, 0#i128], by scalar_tac⟩
  pivot_denominator := 0#u64

private theorem ok_of_verdict {x : Result (core.result.Result Unit ledger_step.Error)}
    (h : verdict x = some (.ok ())) : x = ok (.Ok ()) := by
  rcases x with ((⟨⟩ | e) | e | _) <;> simp_all [verdict]

/-- The model step of `zeroPivot`, with the zero pivot denominator decoded as one. -/
def zeroPivotModel : Max.LedgerStepReplay.Step where
  dimension := 2
  gram := ⟨[0, 0, 0, 0], 1⟩
  residual := ⟨[1, 2, 2, 1], 1⟩
  read := ⟨[0, 0], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 1
  coefficientDenominator := 2
  lower := ⟨[1, 0, 0, 1], 1⟩
  pivots := ⟨[0, 0], 1⟩

theorem decode_zeroPivot : decode zeroPivot = zeroPivotModel := by
  simp [decode, decodeTable, zeroPivot, zeroPivotModel]
  exact ⟨rfl, rfl, rfl⟩

private theorem zeroPivot_dimension : zeroPivot.dimension.val = 2 := by simp [zeroPivot]

private theorem zeroPivot_shaped : Shaped zeroPivot := by
  simp [Shaped, zeroPivot]

private theorem raw_zeroPivot : rawScales zeroPivot = some ⟨2, 2, 2, 0, 2⟩ := by
  have seven : Max.LedgerStepReplay.product [2, 1, 1, 1, 1, 1, 1] = some 2 := by decide +kernel
  have five : Max.LedgerStepReplay.product [1, 1, 2, 1, 1] = some 2 := by decide +kernel
  have six : Max.LedgerStepReplay.product [1, 1, 2, 1, 1, 1] = some 2 := by decide +kernel
  have three : Max.LedgerStepReplay.product [1, 1, 0] = some 0 := by decide +kernel
  simp [rawScales, zeroPivot, seven, five, six, three]

/-- The extracted kernel accepts `zeroPivot`. -/
theorem zero_pivot_accepted : ledger_step.kernel.check zeroPivot = ok (.Ok ()) := by
  have model := decode_zeroPivot
  have small : zeroPivot.dimension.val ≤ 8 := by rw [zeroPivot_dimension]; decide
  have dimension := ok_of_verdict ((check_dimension_spec zeroPivot.dimension).trans
    (by rw [zeroPivot_dimension]; decide))
  have shapes := ok_of_verdict ((check_shapes_spec zeroPivot small).trans
    (by rw [model]; decide))
  have gram := ok_of_verdict ((check_symmetric_spec .Gram zeroPivot.gram
    zeroPivot.gram_denominator zeroPivot.dimension small (by simp [zeroPivot])).trans
    (by rw [← decode_gram, model, zeroPivot_dimension]; decide))
  have residual := ok_of_verdict ((check_symmetric_spec .Residual zeroPivot.residual
    zeroPivot.residual_denominator zeroPivot.dimension small (by simp [zeroPivot])).trans
    (by rw [← decode_residual, model, zeroPivot_dimension]; decide))
  have lower := ok_of_verdict ((check_unit_lower_spec zeroPivot.lower
    zeroPivot.lower_denominator zeroPivot.dimension (by simp [zeroPivot]) small
    (by simp [zeroPivot])).trans
    (by rw [← decode_lower, model, zeroPivot_dimension]; decide))
  have pivots := ok_of_verdict ((check_pivots_spec zeroPivot.pivots zeroPivot.pivot_denominator
    zeroPivot.dimension (by simp [zeroPivot])).trans
    (by rw [← decode_pivots, model, zeroPivot_dimension]; decide))
  obtain ⟨o, scalesRun, scalesVal, -⟩ := scales_raw_spec zeroPivot
  rw [raw_zeroPivot] at scalesVal
  rcases o with _ | sc
  · simp at scalesVal
  simp only [Option.map_some, Option.some.injEq] at scalesVal
  have rows := ok_of_verdict ((check_rows_spec zeroPivot sc zeroPivot_shaped).trans
    (by rw [model, scalesVal]; decide +kernel))
  simp only [ledger_step.kernel.check, dimension, shapes, gram, residual, lower, pivots,
    scalesRun, rows, bind_tc_ok]

/-- The model rejects the decoded `zeroPivot` in row 0. -/
theorem zero_pivot_model :
    Max.LedgerStepReplay.check (decode zeroPivot) = .error (.notDominant 0) := by
  rw [decode_zeroPivot]
  decide +kernel

end Max.LedgerStepCapture

/-- info: 'Max.LedgerStepCapture.zero_pivot_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.zero_pivot_accepted
