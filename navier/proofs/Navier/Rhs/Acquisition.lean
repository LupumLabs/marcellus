import Navier.Rhs.FieldValidation
import Navier.Rhs.Meaning
import Navier.Adapter

/-! Capture follows the selected native return under the retained stored-bit model. -/

open Aeneas Aeneas.Std Result WP
open NavierRhsCallerSource
open Navier.SourceProofs.Adapter (words Copied copied_prefix)

namespace Navier.SourceProofs.RhsAcquisition

def vectorSlice (values : alloc.vec.Vec F64) : Slice F64 := ⟨values.val, values.property⟩

theorem conversion_shared (source : Slice F64) (values : alloc.vec.Vec F64)
    (iter : core.ops.range.Range Usize) (left right : Array U64 64#usize) :
    periodic.audit.PeriodicTransport.rhs_audited_loop iter source values left right =
      NavierSource.inventory.InventoryPolicy.check_loop iter source (vectorSlice values) left right := by
  rfl

theorem clone_return {N : Usize} (value : reference.Register N) :
    reference.Register.Insts.CoreCloneClone.clone value = ok value := by
  exact Navier.SourceProofs.Arithmetic.clone_spec value

theorem product_shared : reference.product.product =
    NavierArithmeticSource.reference.product.product := by
  rfl

theorem signed_shared : reference.signed.SignedSum.product =
    NavierArithmeticSource.reference.signed.SignedSum.product := by
  unfold reference.signed.SignedSum.product NavierArithmeticSource.reference.signed.SignedSum.product
  simp only [product_shared]
  rfl

theorem magnitude_shared : reference.signed.SignedSum.magnitude =
    NavierArithmeticSource.reference.signed.SignedSum.magnitude := by
  rfl

theorem one_shared : binary64.Nonnegative.ONE = NavierArithmeticSource.binary64.Nonnegative.ONE := by
  unfold binary64.Nonnegative.ONE NavierArithmeticSource.binary64.Nonnegative.ONE
  rfl

theorem cell_shared : reference.rhs.Admitted.cell_residual =
    NavierArithmeticSource.reference.rhs.Admitted.cell_residual := by
  unfold reference.rhs.Admitted.cell_residual NavierArithmeticSource.reference.rhs.Admitted.cell_residual
  simp only [signed_shared, magnitude_shared, one_shared]
  rfl

theorem residual_body_shared : reference.rhs.Admitted.residual_loop.body =
    NavierArithmeticSource.reference.rhs.Admitted.residual_loop.body := by
  unfold reference.rhs.Admitted.residual_loop.body NavierArithmeticSource.reference.rhs.Admitted.residual_loop.body
  simp only [cell_shared]
  rfl

theorem residual_loop_shared : reference.rhs.Admitted.residual_loop =
    NavierArithmeticSource.reference.rhs.Admitted.residual_loop := by
  unfold reference.rhs.Admitted.residual_loop NavierArithmeticSource.reference.rhs.Admitted.residual_loop
  simp only [residual_body_shared]

theorem residual_shared : reference.rhs.Admitted.residual =
    NavierArithmeticSource.reference.rhs.Admitted.residual := by
  unfold reference.rhs.Admitted.residual NavierArithmeticSource.reference.rhs.Admitted.residual
  simp only [residual_loop_shared]

theorem fields_shared : reference.rhs.fields = NavierArithmeticSource.reference.rhs.fields := by
  unfold reference.rhs.fields NavierArithmeticSource.reference.rhs.fields
  unfold binary64.Finite.ZERO NavierArithmeticSource.binary64.Finite.ZERO
  rfl

theorem admit_shared : reference.rhs.admit =
    NavierArithmeticSource.reference.rhs.admit := by
  unfold reference.rhs.admit NavierArithmeticSource.reference.rhs.admit
  simp only [fields_shared]
  rfl

theorem compute_shared : reference.rhs.compute =
    NavierArithmeticSource.reference.rhs.compute := by
  unfold reference.rhs.compute NavierArithmeticSource.reference.rhs.compute
  simp only [admit_shared, residual_shared]
  rfl

theorem attempt_shared : reference.rhs.AuditAttempt.evaluate =
    NavierArithmeticSource.reference.rhs.AuditAttempt.evaluate := by
  unfold reference.rhs.AuditAttempt.evaluate NavierArithmeticSource.reference.rhs.AuditAttempt.evaluate
  simp only [compute_shared]
  rfl

theorem charge_shared : reference.rhs.AuditBudget.charge =
    NavierArithmeticSource.reference.rhs.AuditBudget.charge := rfl

variable [NavierSource.PublicTypes] [Operations]

def inputWords (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64) : reference.rhs.Words :=
  ⟨words source, words (vectorSlice values), model.right_rate.bits, model.left_rate.bits⟩

def captured (model : periodic.PeriodicTransport) (values : alloc.vec.Vec F64)
    (left right : Array U64 64#usize) (numerator : reference.Register 66#usize) :
    periodic.audit.AuditedRhs :=
  ⟨values, ⟨left, right, model.cells, model.right_rate.bits, model.left_rate.bits, numerator⟩⟩

theorem acquired_call (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64) (budget next : reference.rhs.AuditBudget)
    (charged : reference.rhs.AuditBudget.charge budget = ok (.Ok ⟨()⟩, next))
    (native : periodic.PeriodicTransport.rhs model source = ok (.Ok values))
    (bounded : model.cells.val ≤ 64) :
    ∃ left right, Copied source left model.cells.val ∧
      Copied (vectorSlice values) right model.cells.val ∧
      periodic.audit.PeriodicTransport.rhs_audited model source budget = (do
        let result ← NavierArithmeticSource.reference.rhs.AuditAttempt.evaluate ⟨()⟩
          (inputWords model source values)
        match result with
        | .Err error => ok (.Err (.Audit error), next)
        | .Ok residual => ok (.Ok (captured model values left right residual.numerator), next)) := by
  obtain ⟨source_shape, result_shape⟩ := RhsNative.rhs_shapes model source values native
  obtain ⟨⟨left, right⟩, copied, left_words, right_words⟩ := spec_imp_exists
    (Adapter.conversion_spec model.cells source (vectorSlice values) source_shape result_shape bounded)
  have left_prefix := copied_prefix source left model.cells source_shape bounded left_words
  have right_prefix := copied_prefix (vectorSlice values) right model.cells result_shape bounded right_words
  have within : ¬model.cells > 64#usize := by scalar_tac
  refine ⟨left, right, left_words, right_words, ?_⟩
  simp! only [periodic.audit.PeriodicTransport.rhs_audited, charged, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, within, ↓reduceIte, native,
    conversion_shared, copied, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits,
    left_prefix, right_prefix, attempt_shared, inputWords]
  congr 1
  funext result
  cases result with
  | Err error => rfl
  | Ok residual =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      reference.rhs.Residual.impl.numerator, clone_return, captured]


theorem exhausted (model : periodic.PeriodicTransport) (source : Slice F64)
    (budget : reference.rhs.AuditBudget) (empty : budget.remaining = 0#usize) :
    periodic.audit.PeriodicTransport.rhs_audited model source budget =
      ok (.Err (.Audit .Exhausted), budget) := by
  have charge := RhsAudit.charge_exhausted budget empty
  rw [← charge_shared] at charge
  simp! only [periodic.audit.PeriodicTransport.rhs_audited, charge, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    periodic.audit.AuditedRhsError.Insts.CoreConvertFromAuditError,
    periodic.audit.AuditedRhsError.Insts.CoreConvertFromAuditError.from]

theorem oversized (model : periodic.PeriodicTransport) (source : Slice F64)
    (budget next : reference.rhs.AuditBudget)
    (charged : reference.rhs.AuditBudget.charge budget = ok (.Ok ⟨()⟩, next))
    (large : 64 < model.cells.val) :
    periodic.audit.PeriodicTransport.rhs_audited model source budget =
      ok (.Err (.Audit (.Dimension model.cells)), next) := by
  have outside : model.cells > 64#usize := by scalar_tac
  simp! only [periodic.audit.PeriodicTransport.rhs_audited, charged, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, outside, ↓reduceIte,
    core.convert.IntoFrom.into, periodic.audit.AuditedRhsError.Insts.CoreConvertFromAuditError,
    periodic.audit.AuditedRhsError.Insts.CoreConvertFromAuditError.from]
  rfl

theorem native_refused (model : periodic.PeriodicTransport) (source : Slice F64)
    (budget next : reference.rhs.AuditBudget) (error : NumericalError)
    (charged : reference.rhs.AuditBudget.charge budget = ok (.Ok ⟨()⟩, next))
    (bounded : model.cells.val ≤ 64)
    (native : periodic.PeriodicTransport.rhs model source = ok (.Err error)) :
    periodic.audit.PeriodicTransport.rhs_audited model source budget =
      ok (.Err (.Numerical error), next) := by
  have within : ¬model.cells > 64#usize := by scalar_tac
  simp! only [periodic.audit.PeriodicTransport.rhs_audited, charged, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, within, ↓reduceIte, native,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    periodic.audit.AuditedRhsError.Insts.CoreConvertFromNumericalError,
    periodic.audit.AuditedRhsError.Insts.CoreConvertFromNumericalError.from]

theorem native_failed (model : periodic.PeriodicTransport) (source : Slice F64)
    (budget next : reference.rhs.AuditBudget) (error : Error)
    (charged : reference.rhs.AuditBudget.charge budget = ok (.Ok ⟨()⟩, next))
    (bounded : model.cells.val ≤ 64)
    (native : periodic.PeriodicTransport.rhs model source = fail error) :
    periodic.audit.PeriodicTransport.rhs_audited model source budget = fail error := by
  have within : ¬model.cells > 64#usize := by scalar_tac
  simp! only [periodic.audit.PeriodicTransport.rhs_audited, charged, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, within, ↓reduceIte, native, bind_tc_fail]

theorem native_diverged (model : periodic.PeriodicTransport) (source : Slice F64)
    (budget next : reference.rhs.AuditBudget)
    (charged : reference.rhs.AuditBudget.charge budget = ok (.Ok ⟨()⟩, next))
    (bounded : model.cells.val ≤ 64)
    (native : periodic.PeriodicTransport.rhs model source = div) :
    periodic.audit.PeriodicTransport.rhs_audited model source budget = div := by
  have within : ¬model.cells > 64#usize := by scalar_tac
  simp! only [periodic.audit.PeriodicTransport.rhs_audited, charged, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, within, ↓reduceIte, native, bind_tc_div]

theorem selected_return (model : periodic.PeriodicTransport) (source : Slice F64)
    (budget next : reference.rhs.AuditBudget) (returned : periodic.audit.AuditedRhs)
    (actual : periodic.audit.PeriodicTransport.rhs_audited model source budget = ok (.Ok returned, next)) :
    ∃ values, periodic.PeriodicTransport.rhs model source = ok (.Ok values) := by
  have available : 0 < budget.remaining.val := by
    by_contra absent
    have zero : budget.remaining = 0#usize := by scalar_tac
    rw [exhausted model source budget zero] at actual
    cases actual
  obtain ⟨remaining, _, charged⟩ := RhsAudit.charge_available budget available
  rw [← charge_shared] at charged
  have bounded : model.cells.val ≤ 64 := by
    by_contra large
    rw [oversized model source budget ⟨remaining⟩ charged (by omega)] at actual
    cases actual
  cases native : periodic.PeriodicTransport.rhs model source with
  | fail error =>
    rw [native_failed model source budget ⟨remaining⟩ error charged bounded native] at actual
    cases actual
  | div =>
    rw [native_diverged model source budget ⟨remaining⟩ charged bounded native] at actual
    cases actual
  | ok result =>
    cases result with
    | Err error =>
      rw [native_refused model source budget ⟨remaining⟩ error charged bounded native] at actual
      cases actual
    | Ok values => exact ⟨values, rfl⟩

structure Acquired (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64) (returned : periodic.audit.AuditedRhs) : Prop where
  value : returned.values = values
  cells : returned.audit.cells = model.cells
  source_words : Copied source returned.audit.source model.cells.val
  derivative_words : Copied (vectorSlice values) returned.audit.derivative model.cells.val
  right : returned.audit.right_rate = model.right_rate.bits
  left : returned.audit.left_rate = model.left_rate.bits

theorem successful_return (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64) (budget next : reference.rhs.AuditBudget)
    (returned : periodic.audit.AuditedRhs)
    (native : periodic.PeriodicTransport.rhs model source = ok (.Ok values))
    (actual : periodic.audit.PeriodicTransport.rhs_audited model source budget = ok (.Ok returned, next)) :
    Acquired model source values returned ∧ next.remaining.val + 1 = budget.remaining.val ∧
      RhsAudit.InputAdmitted (inputWords model source values) ∧
      Arithmetic.denote returned.audit.numerator = RhsAudit.wordNumerator (inputWords model source values) ∧
      Arithmetic.denote returned.audit.numerator < 2 ^ 4205 := by
  have available : 0 < budget.remaining.val := by
    by_contra absent
    have zero : budget.remaining = 0#usize := by scalar_tac
    rw [exhausted model source budget zero] at actual
    cases actual
  obtain ⟨remaining, debit, charged⟩ := RhsAudit.charge_available budget available
  rw [← charge_shared] at charged
  have bounded : model.cells.val ≤ 64 := by
    by_contra large
    rw [oversized model source budget ⟨remaining⟩ charged (by omega)] at actual
    cases actual
  obtain ⟨left, right, left_words, right_words, call⟩ :=
    acquired_call model source values budget ⟨remaining⟩ charged native bounded
  rw [call] at actual
  obtain ⟨result, computed, specification⟩ := spec_imp_exists
    (RhsAudit.compute_spec (inputWords model source values))
  cases result with
  | Err error =>
    simp! only [NavierArithmeticSource.reference.rhs.AuditAttempt.evaluate, computed,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at actual
  | Ok numerator =>
    simp! only [NavierArithmeticSource.reference.rhs.AuditAttempt.evaluate, computed,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
    obtain ⟨rfl, rfl⟩ := actual
    exact ⟨⟨rfl, rfl, left_words, right_words, rfl, rfl⟩, debit, specification⟩

theorem native_input_admitted (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64)
    (native : periodic.PeriodicTransport.rhs model source = ok (.Ok values))
    (minimum : 3 ≤ model.cells.val) (maximum : model.cells.val ≤ 64)
    (right : Word.Admitted model.right_rate.bits) (left : Word.Admitted model.left_rate.bits) :
    RhsAudit.InputAdmitted (inputWords model source values) := by
  obtain ⟨source_shape, result_shape⟩ := RhsNative.rhs_shapes model source values native
  obtain ⟨source_finite, result_finite⟩ := RhsNative.rhs_finite model source values native
  refine ⟨?_, ?_, ?_, right, left, ?_⟩
  · simpa only [inputWords, words, List.length_map, source_shape] using minimum
  · simpa only [inputWords, words, List.length_map, source_shape] using maximum
  · simp only [inputWords, words, List.length_map, vectorSlice, source_shape, result_shape]
  · intro cell inside
    change cell < (words source).val.length at inside
    simp only [words, List.length_map] at inside
    have output_inside : cell < values.val.length := by omega
    have source_at := source_finite cell inside
    have output_at := result_finite cell output_inside
    have mapped (field : Slice F64) (within : cell < field.val.length) :
        (words field).val[cell]! = field.val[cell]!.bits := by
      simp [words, getElem!_pos, within]
    change Word.exponent (words source).val[cell]! < 2047 ∧
      Word.exponent (words (vectorSlice values)).val[cell]! < 2047
    rw [mapped source inside, mapped (vectorSlice values) output_inside]
    exact ⟨source_at, output_at⟩

theorem admitted_return (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64) (budget : reference.rhs.AuditBudget)
    (available : 0 < budget.remaining.val)
    (native : periodic.PeriodicTransport.rhs model source = ok (.Ok values))
    (minimum : 3 ≤ model.cells.val) (bounded : model.cells.val ≤ 64)
    (right : Word.Admitted model.right_rate.bits) (left : Word.Admitted model.left_rate.bits) :
    ∃ returned next,
      periodic.audit.PeriodicTransport.rhs_audited model source budget = ok (.Ok returned, next) ∧
      Acquired model source values returned ∧ next.remaining.val + 1 = budget.remaining.val ∧
      Arithmetic.denote returned.audit.numerator = RhsAudit.wordNumerator (inputWords model source values) ∧
      Arithmetic.denote returned.audit.numerator < 2 ^ 4205 := by
  obtain ⟨remaining, debit, charged⟩ := RhsAudit.charge_available budget available
  rw [← charge_shared] at charged
  have valid := native_input_admitted model source values native minimum bounded right left
  obtain ⟨left, right, left_words, right_words, call⟩ :=
    acquired_call model source values budget ⟨remaining⟩ charged native bounded
  obtain ⟨numerator, computed, exact_value, bound⟩ := RhsAudit.compute_admitted _ valid
  refine ⟨captured model values left right numerator, ⟨remaining⟩, ?_,
    ⟨rfl, rfl, left_words, right_words, rfl, rfl⟩, debit, exact_value, bound⟩
  rw [call]
  simp! only [NavierArithmeticSource.reference.rhs.AuditAttempt.evaluate, computed,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem audit_refused (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64) (budget next : reference.rhs.AuditBudget)
    (error : reference.rhs.AuditError)
    (charged : reference.rhs.AuditBudget.charge budget = ok (.Ok ⟨()⟩, next))
    (native : periodic.PeriodicTransport.rhs model source = ok (.Ok values))
    (bounded : model.cells.val ≤ 64)
    (refused : NavierArithmeticSource.reference.rhs.compute (inputWords model source values) = ok (.Err error)) :
    periodic.audit.PeriodicTransport.rhs_audited model source budget = ok (.Err (.Audit error), next) ∧
      next.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨left, right, _, _, call⟩ :=
    acquired_call model source values budget next charged native bounded
  refine ⟨?_, RhsAudit.charge_returned budget next ⟨()⟩ (by simpa only [charge_shared] using charged)⟩
  rw [call]
  simp! only [NavierArithmeticSource.reference.rhs.AuditAttempt.evaluate, refused,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem successful_distance (model : periodic.PeriodicTransport) (source : Slice F64)
    (values : alloc.vec.Vec F64) (budget next : reference.rhs.AuditBudget)
    (returned : periodic.audit.AuditedRhs)
    (native : periodic.PeriodicTransport.rhs model source = ok (.Ok values))
    (actual : periodic.audit.PeriodicTransport.rhs_audited model source budget = ok (.Ok returned, next)) :
    ∃ valid : RhsAudit.InputAdmitted (inputWords model source values),
      Acquired model source values returned ∧ next.remaining.val + 1 = budget.remaining.val ∧
      (Arithmetic.denote returned.audit.numerator : ℝ) / (2 : ℝ) ^ 2148 =
        Navier.Endpoint.distance
          ((RhsAudit.inputRing _ valid).generator
            (RhsAudit.storedField (words source) (words source).val.length))
          (RhsAudit.storedField (words (vectorSlice values)) (words source).val.length) := by
  obtain ⟨captured, debit, valid, exact_value, _⟩ :=
    successful_return model source values budget next returned native actual
  refine ⟨valid, captured, debit, ?_⟩
  rw [exact_value]
  exact RhsAudit.numerator_denotes _ valid

theorem selected_distance (model : periodic.PeriodicTransport) (source : Slice F64)
    (budget next : reference.rhs.AuditBudget) (returned : periodic.audit.AuditedRhs)
    (actual : periodic.audit.PeriodicTransport.rhs_audited model source budget = ok (.Ok returned, next)) :
    ∃ values, periodic.PeriodicTransport.rhs model source = ok (.Ok values) ∧
      ∃ valid : RhsAudit.InputAdmitted (inputWords model source values),
        Acquired model source values returned ∧ next.remaining.val + 1 = budget.remaining.val ∧
        (Arithmetic.denote returned.audit.numerator : ℝ) / (2 : ℝ) ^ 2148 =
          Navier.Endpoint.distance
            ((RhsAudit.inputRing _ valid).generator
              (RhsAudit.storedField (words source) (words source).val.length))
            (RhsAudit.storedField (words (vectorSlice values)) (words source).val.length) := by
  obtain ⟨values, native⟩ := selected_return model source budget next returned actual
  exact ⟨values, native, successful_distance model source values budget next returned native actual⟩

end Navier.SourceProofs.RhsAcquisition

/-- info: 'Navier.SourceProofs.RhsAcquisition.vectorSlice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.vectorSlice

/-- info: 'Navier.SourceProofs.RhsAcquisition.conversion_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.conversion_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.clone_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.clone_return

/-- info: 'Navier.SourceProofs.RhsAcquisition.product_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.product_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.signed_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.signed_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.magnitude_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.magnitude_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.one_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.one_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.cell_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.cell_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.residual_body_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.residual_body_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.residual_loop_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.residual_loop_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.residual_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.residual_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.fields_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.fields_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.admit_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.admit_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.compute_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.compute_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.attempt_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.attempt_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.charge_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.charge_shared

/-- info: 'Navier.SourceProofs.RhsAcquisition.inputWords' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.inputWords

/-- info: 'Navier.SourceProofs.RhsAcquisition.captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.captured

/-- info: 'Navier.SourceProofs.RhsAcquisition.acquired_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.acquired_call

/-- info: 'Navier.SourceProofs.RhsAcquisition.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.exhausted

/-- info: 'Navier.SourceProofs.RhsAcquisition.oversized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.oversized

/-- info: 'Navier.SourceProofs.RhsAcquisition.native_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.native_refused

/-- info: 'Navier.SourceProofs.RhsAcquisition.native_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.native_failed

/-- info: 'Navier.SourceProofs.RhsAcquisition.native_diverged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.native_diverged

/-- info: 'Navier.SourceProofs.RhsAcquisition.selected_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.selected_return

/-- info: 'Navier.SourceProofs.RhsAcquisition.Acquired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.Acquired

/-- info: 'Navier.SourceProofs.RhsAcquisition.successful_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.successful_return

/-- info: 'Navier.SourceProofs.RhsAcquisition.admitted_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.admitted_return

/-- info: 'Navier.SourceProofs.RhsAcquisition.audit_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.audit_refused

/-- info: 'Navier.SourceProofs.RhsAcquisition.successful_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.successful_distance

/-- info: 'Navier.SourceProofs.RhsAcquisition.selected_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.selected_distance

/-- info: 'Navier.SourceProofs.RhsAcquisition.native_input_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAcquisition.native_input_admitted
