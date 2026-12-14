import Max.Arithmetic.LedgerStepCaptureChecks
import Max.Arithmetic.LedgerStepCaptureRows

/-!
# The captured replay agrees with the model

For tables whose denominators and weight numerator are nonzero, the extracted
`ledger_step::kernel::check` returns the verdict of `Max.LedgerStepReplay.check` on the decoded
step, error for error, and accepts if and only if the model accepts.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource

set_option autoImplicit false

/-- The model result of an extracted result value. -/
private def liftResult : core.result.Result Unit ledger_step.Error →
    Except Max.LedgerStepReplay.Error Unit
  | .Ok () => .ok ()
  | .Err e => .error (decodeError e)

private theorem of_verdict {x : Result (core.result.Result Unit ledger_step.Error)}
    {m : Except Max.LedgerStepReplay.Error Unit} (h : verdict x = some m) :
    ∃ r, x = ok r ∧ liftResult r = m := by
  rcases x with r | e | _
  · refine ⟨r, rfl, ?_⟩
    rcases r with ⟨⟩ | e <;> simpa [verdict, liftResult] using h
  · simp [verdict] at h
  · simp [verdict] at h

private theorem length_of_check {table : Max.LedgerStepReplay.TableName} {actual expected : ℕ}
    (h : Max.LedgerStepReplay.checkLength table actual expected = .ok ()) : actual = expected := by
  unfold Max.LedgerStepReplay.checkLength at h
  split_ifs at h with same
  · exact same

private theorem shapes_of_check {s : Max.LedgerStepReplay.Step}
    (h : Max.LedgerStepReplay.checkShapes s = .ok ()) :
    s.gram.numerators.length = s.dimension * s.dimension ∧
      s.residual.numerators.length = s.dimension * s.dimension ∧
      s.read.numerators.length = s.dimension ∧
      s.lower.numerators.length = s.dimension * s.dimension ∧
      s.pivots.numerators.length = s.dimension := by
  unfold Max.LedgerStepReplay.checkShapes at h
  obtain ⟨gram, h⟩ := Max.LedgerStepReplay.bind_ok h
  obtain ⟨residual, h⟩ := Max.LedgerStepReplay.bind_ok h
  obtain ⟨read, h⟩ := Max.LedgerStepReplay.bind_ok h
  obtain ⟨lower, pivots⟩ := Max.LedgerStepReplay.bind_ok h
  exact ⟨length_of_check gram, length_of_check residual, length_of_check read,
    length_of_check lower, length_of_check pivots⟩

private theorem dimension_of_check {n : ℕ} (h : Max.LedgerStepReplay.checkDimension n = .ok ()) :
    1 ≤ n ∧ n ≤ 8 := by
  unfold Max.LedgerStepReplay.checkDimension Max.LedgerStepReplay.maxDimension at h
  split_ifs at h with zero large
  omega

theorem check_spec (t : ledger_step.kernel.Tables) (positive : Positive t) :
    verdict (ledger_step.kernel.check t) = some (Max.LedgerStepReplay.check (decode t)) := by
  have lower : t.lower_denominator.val ≠ 0 := positive.2.2.2.2.2.2.1
  simp only [Max.LedgerStepReplay.check, decode_dimension, decode_gram, decode_residual,
    decode_lower, decode_pivots]
  obtain ⟨r0, run0, rel0⟩ := of_verdict (check_dimension_spec t.dimension)
  simp only [ledger_step.kernel.check, run0, bind_tc_ok]
  rw [← rel0]
  rcases r0 with ⟨⟩ | e0
  case Err => rfl
  have dimension := dimension_of_check rel0.symm
  obtain ⟨r1, run1, rel1⟩ := of_verdict (check_shapes_spec t dimension.2)
  simp only [run1, bind_tc_ok]
  rw [← rel1]
  rcases r1 with ⟨⟩ | e1
  case Err => rfl
  have shapes := shapes_of_check rel1.symm
  simp only [decode, decodeTable, List.length_map] at shapes
  obtain ⟨gramLength, residualLength, readLength, lowerLength, pivotsLength⟩ := shapes
  obtain ⟨r2, run2, rel2⟩ := of_verdict (check_symmetric_spec .Gram t.gram
    t.gram_denominator t.dimension dimension.2 gramLength)
  simp only [decodeName] at rel2
  simp only [run2, bind_tc_ok]
  rw [← rel2]
  rcases r2 with ⟨⟩ | e2
  case Err => rfl
  obtain ⟨r3, run3, rel3⟩ := of_verdict (check_symmetric_spec .Residual t.residual
    t.residual_denominator t.dimension dimension.2 residualLength)
  simp only [decodeName] at rel3
  simp only [run3, bind_tc_ok]
  rw [← rel3]
  rcases r3 with ⟨⟩ | e3
  case Err => rfl
  obtain ⟨r4, run4, rel4⟩ := of_verdict (check_unit_lower_spec t.lower
    t.lower_denominator t.dimension lower dimension.2 lowerLength)
  simp only [run4, bind_tc_ok]
  rw [← rel4]
  rcases r4 with ⟨⟩ | e4
  case Err => rfl
  obtain ⟨r5, run5, rel5⟩ := of_verdict (check_pivots_spec t.pivots t.pivot_denominator
    t.dimension pivotsLength)
  simp only [run5, bind_tc_ok]
  rw [← rel5]
  rcases r5 with ⟨⟩ | e5
  case Err => rfl
  have shaped : Shaped t := ⟨dimension.1, dimension.2, gramLength, residualLength, readLength,
    lowerLength, pivotsLength⟩
  obtain ⟨o, scalesRun, scalesVal, scalesCanonical⟩ := scales_spec t positive
  simp only [scalesRun, bind_tc_ok]
  rw [← scalesVal]
  rcases o with _ | sc
  · rfl
  · simp only [Option.map_some]
    rw [check_rows_spec t sc shaped]
    rfl

theorem check_of_source {t : ledger_step.kernel.Tables} (positive : Positive t)
    (accepted : ledger_step.kernel.check t = ok (.Ok ())) :
    Max.LedgerStepReplay.check (decode t) = .ok () := by
  have spec := check_spec t positive
  rw [accepted, verdict_ok] at spec
  exact (Option.some.inj spec).symm

end Max.LedgerStepCapture
