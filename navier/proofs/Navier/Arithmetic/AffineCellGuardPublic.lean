import Navier.Arithmetic.AffineCellGuard

/-! The public paid guard and its immutable report reads preserve the actual caller contract. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.transport.periodic.audit reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.AffineCellGuardPublic

theorem check_eq (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) :
    AffineBound.check_cell_guard bound cell inherited threshold budget =
      guard.evaluate bound cell inherited threshold budget := rfl

theorem audit_eq (report : CellGuardBound) : CellGuardBound.impl.audit report = ok report.audit := rfl

theorem inherited_eq (report : CellGuardBound) : CellGuardBound.impl.inherited report = ok report.inherited := rfl

theorem duration_eq (report : CellGuardBound) : CellGuardBound.impl.duration report = ok report.duration := rfl

theorem cell_eq (report : CellGuardBound) : CellGuardBound.impl.cell report = ok report.cell := rfl

theorem threshold_eq (report : CellGuardBound) : CellGuardBound.impl.threshold report = ok report.threshold := rfl

theorem local_eq (report : CellGuardBound) : CellGuardBound.local_numerator report = ok report.local := rfl

theorem total_eq (report : CellGuardBound) : CellGuardBound.total_radius report = ok report.total := rfl

theorem conclusion_eq (report : CellGuardBound) : CellGuardBound.impl.conclusion report = ok report.conclusion := rfl

theorem observers_total (report : CellGuardBound) :
    (∃ value, CellGuardBound.impl.audit report = ok value) ∧
    (∃ value, CellGuardBound.impl.inherited report = ok value) ∧
    (∃ value, CellGuardBound.impl.duration report = ok value) ∧
    (∃ value, CellGuardBound.impl.cell report = ok value) ∧
    (∃ value, CellGuardBound.impl.threshold report = ok value) ∧
    (∃ value, CellGuardBound.local_numerator report = ok value) ∧
    (∃ value, CellGuardBound.total_radius report = ok value) ∧
    (∃ value, CellGuardBound.impl.conclusion report = ok value) :=
  ⟨⟨_, audit_eq report⟩, ⟨_, inherited_eq report⟩, ⟨_, duration_eq report⟩, ⟨_, cell_eq report⟩,
    ⟨_, threshold_eq report⟩, ⟨_, local_eq report⟩, ⟨_, total_eq report⟩, ⟨_, conclusion_eq report⟩⟩

theorem check_exhausted (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (empty : budget.remaining = 0#usize) :
    AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Err .Exhausted, budget) := by
  rw [check_eq]
  exact AffineCellGuard.exhausted bound cell inherited threshold budget empty

theorem check_spec (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration) :
    AffineBound.check_cell_guard bound cell inherited threshold budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧
        AffineCellGuard.Outcome bound words cell inherited threshold returned.1 ⦄ := by
  rw [check_eq]
  exact AffineCellGuard.evaluate_spec bound words cell inherited threshold budget observed shape duration_valid

theorem check_admitted (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    ∃ words returned, Audit.words bound.audit = ok words ∧
      words.source.val.length = bound.audit.cells.val ∧
      words.derivative.val.length = bound.audit.cells.val ∧
      AffineBound.check_cell_guard bound cell inherited threshold budget = ok returned ∧
      (if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧
        AffineCellGuard.Outcome bound words cell inherited threshold returned.1) := by
  simp only [check_eq]
  exact AffineCellGuard.evaluate_admitted bound cell inherited threshold budget bounded duration_valid

theorem check_total (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    ∃ returned, AffineBound.check_cell_guard bound cell inherited threshold budget = ok returned := by
  simp only [check_eq]
  exact AffineCellGuard.evaluate_total bound cell inherited threshold budget bounded duration_valid

theorem check_no_runtime_failure (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) (error : Aeneas.Std.Error) :
    AffineBound.check_cell_guard bound cell inherited threshold budget ≠ .fail error := by
  rw [check_eq]
  exact AffineCellGuard.no_runtime_failure bound cell inherited threshold budget bounded duration_valid error

theorem check_no_divergence (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    AffineBound.check_cell_guard bound cell inherited threshold budget ≠ .div := by
  rw [check_eq]
  exact AffineCellGuard.no_divergence bound cell inherited threshold budget bounded duration_valid

theorem check_refusal_debit (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (error : CellGuardError)
    (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration) (available : 0 < budget.remaining.val)
    (called : AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Err error, updated)) :
    updated.remaining.val + 1 = budget.remaining.val ∧
      AffineCellGuard.Refused bound words cell inherited threshold error := by
  rw [check_eq] at called
  exact AffineCellGuard.refusal_keeps_debit bound words cell inherited threshold budget updated error
    observed shape duration_valid available called

theorem comparison_forwarding (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget)
    (refused : guard.evaluate bound cell inherited threshold budget = ok (.Err .Capacity, updated)) :
    AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Err .Capacity, updated) := by
  rw [check_eq]
  exact refused

theorem check_no_comparison_refusal (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (bounded : bound.audit.cells.val ≤ 64)
    (duration_valid : Duration.Valid bound.duration) :
    AffineBound.check_cell_guard bound cell inherited threshold budget ≠ ok (.Err .Capacity, updated) := by
  rw [check_eq]
  exact AffineCellGuard.admitted_no_comparison_refusal bound cell inherited threshold budget updated bounded duration_valid

structure Readout (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (report : CellGuardBound) : Prop where
  audit_read : CellGuardBound.impl.audit report = ok bound.audit
  inherited_read : CellGuardBound.impl.inherited report = ok inherited
  duration_read : CellGuardBound.impl.duration report = ok bound.duration
  cell_read : CellGuardBound.impl.cell report = ok cell
  threshold_read : CellGuardBound.impl.threshold report = ok threshold
  local_read : CellGuardBound.local_numerator report = ok bound.numerator
  total_read : CellGuardBound.total_radius report = ok report.total
  total_numerator : denote report.total = denote inherited + denote bound.numerator
  capacity : denote inherited + denote bound.numerator < radix ^ 132
  strict : CellGuardBound.impl.conclusion report = ok .StrictlyBelow ↔
    AffineCellGuard.Upper bound words cell report.total < AffineCellGuard.wordValue threshold.bits
  unresolved : CellGuardBound.impl.conclusion report = ok .Unresolved ↔
    AffineCellGuard.wordValue threshold.bits ≤ AffineCellGuard.Upper bound words cell report.total

theorem readouts_of_report (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (report : CellGuardBound) (checked : AffineCellGuard.Report bound words cell inherited threshold report) :
    Readout bound words cell inherited threshold report := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, total_eq report, checked.total, checked.capacity, ?_, ?_⟩
  · rw [audit_eq, checked.audit]
  · rw [inherited_eq, checked.retained]
  · rw [duration_eq, checked.duration]
  · rw [cell_eq, checked.index]
  · rw [threshold_eq, checked.threshold_retained]
  · rw [local_eq, checked.local]
  · simpa only [conclusion_eq, Result.ok.injEq] using checked.strict
  · simpa only [conclusion_eq, Result.ok.injEq] using checked.unresolved

theorem successful_observers (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (report : CellGuardBound)
    (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration)
    (called : AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Ok report, updated)) :
    updated.remaining.val + 1 = budget.remaining.val ∧ Readout bound words cell inherited threshold report := by
  have nonempty : budget.remaining ≠ 0#usize := by
    intro empty
    rw [check_exhausted bound cell inherited threshold budget empty] at called
    cases called
  have checked := check_spec bound words cell inherited threshold budget observed shape duration_valid
  simp only [called, spec_ok, if_neg nonempty, AffineCellGuard.Outcome] at checked
  exact ⟨checked.1, readouts_of_report bound words cell inherited threshold report checked.2⟩

theorem successful_readout_admitted (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (report : CellGuardBound)
    (bounded : bound.audit.cells.val ≤ 64) (duration_valid : Duration.Valid bound.duration)
    (called : AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Ok report, updated)) :
    ∃ words, Audit.words bound.audit = ok words ∧
      words.source.val.length = bound.audit.cells.val ∧
      words.derivative.val.length = bound.audit.cells.val ∧
      updated.remaining.val + 1 = budget.remaining.val ∧ Readout bound words cell inherited threshold report := by
  obtain ⟨words, observed, source_length, derivative_length, _⟩ := AffineCellGuard.words_spec bound.audit bounded
  obtain ⟨debit, readout⟩ := successful_observers bound words cell inherited threshold budget updated report
    observed (source_length.trans derivative_length.symm) duration_valid called
  exact ⟨words, observed, source_length, derivative_length, debit, readout⟩

theorem check_success (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration) (available : 0 < budget.remaining.val)
    (inside : cell.val < words.source.val.length)
    (source_finite : Word.exponent words.source.val[cell.val]! < 2047)
    (derivative_finite : Word.exponent words.derivative.val[cell.val]! < 2047)
    (threshold_finite : Word.exponent threshold.bits < 2047)
    (fits : denote inherited + denote bound.numerator < radix ^ 132) :
    ∃ report updated, AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Ok report, updated) ∧
      updated.remaining.val + 1 = budget.remaining.val ∧ Readout bound words cell inherited threshold report := by
  obtain ⟨report, updated, called, debit, checked⟩ := AffineCellGuard.success_report
    bound words cell inherited threshold budget observed shape duration_valid available inside
    source_finite derivative_finite threshold_finite fits
  exact ⟨report, updated, (check_eq bound cell inherited threshold budget).trans called,
    debit, readouts_of_report bound words cell inherited threshold report checked⟩

theorem strict_readout_iff (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (report : CellGuardBound)
    (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration)
    (called : AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Ok report, updated)) :
    CellGuardBound.impl.conclusion report = ok .StrictlyBelow ↔
      AffineCellGuard.Upper bound words cell report.total < AffineCellGuard.wordValue threshold.bits :=
  (successful_observers bound words cell inherited threshold budget updated report observed shape duration_valid called).2.strict

theorem equality_readout (bound : AffineBound) (words : reference.rhs.Words) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold)
    (budget updated : CellGuardBudget) (report : CellGuardBound)
    (observed : Audit.words bound.audit = ok words)
    (shape : words.source.val.length = words.derivative.val.length)
    (duration_valid : Duration.Valid bound.duration)
    (called : AffineBound.check_cell_guard bound cell inherited threshold budget = ok (.Ok report, updated))
    (contact : AffineCellGuard.Upper bound words cell report.total = AffineCellGuard.wordValue threshold.bits) :
    CellGuardBound.impl.conclusion report = ok .Unresolved :=
  (successful_observers bound words cell inherited threshold budget updated report observed shape duration_valid called).2.unresolved.mpr contact.ge

end Navier.SourceProofs.Arithmetic.AffineCellGuardPublic

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.audit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.audit_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.inherited_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.inherited_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.duration_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.duration_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.cell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.cell_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.threshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.threshold_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.local_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.local_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.total_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.conclusion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.conclusion_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.observers_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.observers_total

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_exhausted

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_total

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_no_divergence

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_refusal_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_refusal_debit

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.comparison_forwarding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.comparison_forwarding

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_no_comparison_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_no_comparison_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.Readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.Readout

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.readouts_of_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.readouts_of_report

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.successful_observers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.successful_observers

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.successful_readout_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.successful_readout_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.check_success

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.strict_readout_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.strict_readout_iff

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.equality_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublic.equality_readout
