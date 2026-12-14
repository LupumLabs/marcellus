import Navier.Arithmetic.PeriodicCapture
import Navier.Rhs.Meaning

/-! A charged rounded derivative carries its exact stored-rate discrepancy. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations reference.transport.periodic reference.transport.periodic.audit
namespace Navier.SourceProofs.Arithmetic.PeriodicAudit

open PeriodicReference PeriodicAdmission PeriodicCapture

def field (derivative : Derivative) : Slice FiniteBinary64 :=
  ⟨derivative.values.val.take derivative.cells.val,
    (List.length_take_le' _ _).trans derivative.values.to_slice.property⟩

theorem field_length (derivative : Derivative) (bounded : derivative.cells.val ≤ 64) :
    (field derivative).val.length = derivative.cells.val := by
  simp [field, Nat.min_eq_left bounded]

theorem field_valid (derivative : Derivative) (valid : ValidValues derivative.values.val) :
    ValidValues (field derivative).val := by
  intro index inside
  have within : index < derivative.values.val.length := (Nat.lt_of_lt_of_le inside (List.length_take_le' _ _))
  simpa only [field, List.getElem_take] using valid index within

theorem field_call (derivative : Derivative) (bounded : derivative.cells.val ≤ 64) :
    Derivative.impl.values derivative = ok (field derivative) := by
  obtain ⟨result, called, same, _⟩ := spec_imp_exists (PeriodicAdmission.values_spec derivative bounded)
  have equal : result = field derivative := Subtype.ext same
  simpa only [equal] using called

def inputWords (model : Periodic) (derivative : Derivative) : reference.rhs.Words :=
  ⟨bits model.source, bits (field derivative), model.right_rate.bits, model.left_rate.bits⟩

theorem input_admitted (model : Periodic) (valid : ValidInput model) (derivative : Derivative)
    (derived : ValidReturn model.source.val.length (.Ok derivative)) : RhsAudit.InputAdmitted (inputWords model derivative) := by
  obtain ⟨count, _, finite⟩ := derived
  have bounded : derivative.cells.val ≤ 64 := by omega
  have shape : (field derivative).val.length = model.source.val.length := (field_length derivative bounded).trans count
  refine ⟨?_, ?_, ?_, valid.right_nonnegative, valid.left_nonnegative, ?_⟩
  · simpa only [inputWords, bits, List.length_map] using valid.minimum
  · simpa only [inputWords, bits, List.length_map] using valid.maximum
  · simpa only [inputWords, bits, List.length_map] using shape.symm
  · intro index inside
    have source_bound : index < model.source.val.length := by simpa only [inputWords, bits, List.length_map] using inside
    have derivative_bound : index < (field derivative).val.length := by omega
    have source_finite := (valid.source index source_bound).1.1.1
    have derivative_finite := (field_valid derivative finite index derivative_bound).1.1.1
    simp only [inputWords, bit_at _ _ source_bound, bit_at _ _ derivative_bound]
    exact ⟨by simpa only [FiniteDecoding.unsigned_exponent] using source_finite,
      by simpa only [FiniteDecoding.unsigned_exponent] using derivative_finite⟩

structure Report (model : Periodic) (returned : AuditedDerivative) : Prop where
  finite : ValidReturn model.source.val.length (.Ok returned.values)
  rounded : Navier.Semantics.PeriodicReference.Evaluates (input model.source model.right_rate model.left_rate)
    (outcome (.Ok returned.values))
  cells : returned.audit.cells = Slice.len model.source
  source : Copied model.source returned.audit.source model.source.val.length
  derivative : Copied (field returned.values) returned.audit.derivative model.source.val.length
  right : returned.audit.right_rate = model.right_rate.bits
  left : returned.audit.left_rate = model.left_rate.bits
  numerator : denote returned.audit.numerator = RhsAudit.wordNumerator (inputWords model returned.values)
  capacity : denote returned.audit.numerator < 2 ^ 4205

def Outcome (model : Periodic) : core.result.Result AuditedDerivative AuditedError → Prop
  | .Ok returned => Report model returned
  | .Err (.Overflow error) => Navier.Semantics.PeriodicReference.Evaluates
      (input model.source model.right_rate model.left_rate) (outcome (.Err error))
  | .Err (.Audit _) => False

theorem exhausted (model : Periodic) (budget : reference.rhs.AuditBudget)
    (empty : budget.remaining = 0#usize) :
    Periodic.evaluate_audited model budget = ok (.Err (.Audit .Exhausted), budget) := by
  simp! only [Periodic.evaluate_audited, evaluate, RhsAudit.charge_exhausted budget empty, bind_tc_ok]

theorem evaluate_spec (model : Periodic) (valid : ValidInput model) (budget : reference.rhs.AuditBudget) :
    Periodic.evaluate_audited model budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err (.Audit .Exhausted), budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧ Outcome model returned.1 ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [exhausted model budget empty, spec_ok, if_pos empty]
  have available : 0 < budget.remaining.val := by scalar_tac
  obtain ⟨remaining, debit, charged⟩ := RhsAudit.charge_available budget available
  obtain ⟨result, assembled, finite, rounded⟩ := spec_imp_exists
    (assemble_spec model.source model.right_rate model.left_rate valid.minimum valid.maximum valid.source valid.right valid.left)
  unfold Periodic.evaluate_audited evaluate
  simp! only [charged, assembled, bind_tc_ok]
  cases result with
  | Err error =>
    simp only [spec_ok, if_neg empty, Outcome]
    exact ⟨debit, rounded⟩
  | Ok derivative =>
    have bounded : derivative.cells.val ≤ 64 := by have := finite.1; have := valid.maximum; omega
    have shape : (field derivative).val.length = model.source.val.length := (field_length derivative bounded).trans finite.1
    obtain ⟨⟨source_words, derivative_words⟩, captured, copied_source, copied_derivative⟩ := spec_imp_exists
      (capture_spec model.source (field derivative) shape valid.maximum)
    have source_slice := copied_prefix model.source source_words (Slice.len model.source) rfl valid.maximum copied_source
    have derivative_slice := copied_prefix (field derivative) derivative_words (Slice.len model.source) shape valid.maximum copied_derivative
    have admitted := input_admitted model valid derivative finite
    obtain ⟨numerator, computed, exact_numerator, capacity⟩ := RhsAudit.compute_admitted _ admitted
    have attempt_called : reference.rhs.AuditAttempt.evaluate ⟨()⟩ (inputWords model derivative) =
        ok (.Ok ⟨inputWords model derivative, numerator⟩) := by
      simp only [reference.rhs.AuditAttempt.evaluate, computed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    simp only [inputWords] at attempt_called
    simp! only [field_call derivative bounded, bind_tc_ok, captured, FiniteBinary64.to_bits,
      source_slice, derivative_slice, attempt_called, reference.rhs.Residual.impl.numerator,
      clone_spec, spec_ok, if_neg empty, Outcome]
    exact ⟨debit, finite, rounded, rfl, copied_source, copied_derivative, rfl, rfl, exact_numerator, capacity⟩

theorem admitted_evaluate (source : Slice FiniteBinary64) (right left : FiniteBinary64)
    (source_valid : ValidValues source.val) (right_valid : FiniteOperand.Valid right)
    (left_valid : FiniteOperand.Valid left) (model : Periodic)
    (admitted : Periodic.new source right left = ok (.Ok model)) (budget : reference.rhs.AuditBudget) :
    model.source = source ∧ model.right_rate = right ∧ model.left_rate = left ∧
      Periodic.evaluate_audited model budget ⦃ returned =>
        if budget.remaining = 0#usize then returned = (.Err (.Audit .Exhausted), budget)
        else returned.2.remaining.val + 1 = budget.remaining.val ∧ Outcome model returned.1 ⦄ := by
  have checked := new_spec source right left source_valid right_valid left_valid
  simp only [admitted, spec_ok] at checked
  obtain ⟨source_eq, right_eq, left_eq, valid⟩ := checked
  exact ⟨source_eq, right_eq, left_eq, evaluate_spec model valid budget⟩

theorem observed_words (model : Periodic) (valid : ValidInput model) (returned : AuditedDerivative)
    (report : Report model returned) : Audit.words returned.audit = ok (inputWords model returned.values) := by
  have bounded : returned.values.cells.val ≤ 64 := by have := report.finite.1; have := valid.maximum; omega
  have source_slice := copied_prefix model.source returned.audit.source (Slice.len model.source) rfl valid.maximum report.source
  have derivative_shape := (field_length returned.values bounded).trans report.finite.1
  have derivative_slice := copied_prefix (field returned.values) returned.audit.derivative (Slice.len model.source)
    derivative_shape valid.maximum report.derivative
  simp only [Audit.words, report.cells, source_slice, derivative_slice, bind_tc_ok, report.right, report.left, inputWords]

theorem successful_distance (model : Periodic) (valid : ValidInput model) (budget next : reference.rhs.AuditBudget)
    (returned : AuditedDerivative) (actual : Periodic.evaluate_audited model budget = ok (.Ok returned, next)) :
    ∃ admitted : RhsAudit.InputAdmitted (inputWords model returned.values),
      Report model returned ∧ next.remaining.val + 1 = budget.remaining.val ∧
      Audit.words returned.audit = ok (inputWords model returned.values) ∧
      (denote returned.audit.numerator : ℝ) / (2 : ℝ) ^ 2148 =
        Navier.Endpoint.distance
          ((RhsAudit.inputRing (inputWords model returned.values) admitted).generator
            (RhsAudit.storedField (inputWords model returned.values).source (inputWords model returned.values).source.val.length))
          (RhsAudit.storedField (inputWords model returned.values).derivative (inputWords model returned.values).source.val.length) := by
  have nonempty : budget.remaining ≠ 0#usize := by
    intro empty
    rw [exhausted model budget empty] at actual
    cases actual
  have checked := evaluate_spec model valid budget
  simp only [actual, spec_ok, if_neg nonempty, Outcome] at checked
  obtain ⟨debit, report⟩ := checked
  have admitted := input_admitted model valid returned.values report.finite
  refine ⟨admitted, report, debit, observed_words model valid returned report, ?_⟩
  rw [report.numerator]
  exact RhsAudit.numerator_denotes (inputWords model returned.values) admitted

theorem accessors (returned : AuditedDerivative) (bounded : returned.values.cells.val ≤ 64) :
    AuditedDerivative.impl.values returned = ok (field returned.values) ∧
      AuditedDerivative.impl.audit returned = ok returned.audit ∧
      AuditedDerivative.into_parts returned = ok (returned.values, returned.audit) ∧
      Audit.impl.numerator returned.audit = ok returned.audit.numerator :=
  ⟨field_call returned.values bounded, rfl, rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.PeriodicAudit

/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.field
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.field_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.field_length
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.field_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.field_valid
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.field_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.field_call
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.inputWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.inputWords
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.input_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.input_admitted
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.Outcome
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.exhausted
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.evaluate_spec
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.admitted_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.admitted_evaluate
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.observed_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.observed_words
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.successful_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.successful_distance
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAudit.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAudit.accessors
