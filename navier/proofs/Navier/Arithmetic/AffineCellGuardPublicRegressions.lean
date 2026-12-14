import Navier.Arithmetic.AffineCellGuardPublic
import Navier.Arithmetic.AffineCellGuardRegressions

/-! Actual public calls and report reads reuse the checked source-call fixtures. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.AffineCellGuardPublic
open reference.transport.periodic.audit reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions

private def zero : reference.Register 132#usize := ⟨Array.repeat 132#usize 0#u64⟩

private def zeroDuration : reference.duration.Duration := ⟨0#u64, ⟨0#u64, 0#usize⟩⟩
private def oneDuration : reference.duration.Duration := ⟨4607182418800017408#u64, DecodedProduct.one⟩

private def audit (source derivative : Std.U64) : Audit :=
  ⟨Array.repeat 64#usize source, Array.repeat 64#usize derivative, 3#usize,
    0#u64, 0#u64, ⟨Array.repeat 66#usize 0#u64⟩⟩

private def bound (source derivative : Std.U64) (charge : reference.Register 132#usize)
    (duration : reference.duration.Duration := zeroDuration) : AffineBound :=
  ⟨audit source derivative, duration, charge⟩

private def threshold (word : Std.U64) : reference.observation.Threshold := ⟨word, binary64.Finite.ZERO⟩

private def small (word : Std.U64) : reference.Register 132#usize :=
  ⟨⟨word :: List.replicate 131 0#u64, by simp⟩⟩

private def full : reference.Register 132#usize := ⟨Array.repeat 132#usize 18446744073709551615#u64⟩

theorem exhausted_before_invalid (bound : AffineBound) (cell : Std.Usize)
    (inherited : reference.history.AmountRadius) (threshold : reference.observation.Threshold) :
    AffineBound.check_cell_guard bound cell inherited threshold ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) :=
  check_exhausted bound cell inherited threshold _ rfl

theorem bounds_before_nonfinite_keeps_debit (inherited charge : reference.history.AmountRadius) :
    AffineBound.check_cell_guard (bound 9221120237041090560#u64 9218868437227405312#u64 charge)
      3#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Cell 3#usize 3#usize), ⟨0#usize⟩) := by
  rw [check_eq]
  exact AffineCellGuardRegressions.bounds_before_nonfinite inherited charge

theorem source_before_derivative_threshold_history (inherited charge : reference.history.AmountRadius) :
    AffineBound.check_cell_guard (bound 9221120237041090560#u64 9218868437227405312#u64 charge)
      0#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Nonfinite .Source 0#usize), ⟨0#usize⟩) := by
  rw [check_eq]
  exact AffineCellGuardRegressions.source_before_derivative_threshold_history inherited charge

theorem derivative_before_threshold_history (inherited charge : reference.history.AmountRadius) :
    AffineBound.check_cell_guard (bound 0#u64 9218868437227405312#u64 charge)
      0#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Nonfinite .Derivative 0#usize), ⟨0#usize⟩) := by
  rw [check_eq]
  exact AffineCellGuardRegressions.derivative_before_threshold_history inherited charge

theorem threshold_before_history (inherited charge : reference.history.AmountRadius) :
    AffineBound.check_cell_guard (bound 0#u64 0#u64 charge)
      0#usize inherited (threshold 18442240474082181120#u64) ⟨1#usize⟩ =
      ok (.Err (.Nonfinite .Threshold 0#usize), ⟨0#usize⟩) := by
  rw [check_eq]
  exact AffineCellGuardRegressions.threshold_before_history inherited charge

theorem exact_history_capacity_keeps_debit :
    denote full + denote (small 1#u64) = radix ^ 132 ∧
      AffineBound.check_cell_guard (bound 0#u64 0#u64 (small 1#u64)) 0#usize full (threshold 0#u64) ⟨1#usize⟩ =
        ok (.Err (.History (.Capacity .FieldAmount)), ⟨0#usize⟩) := by
  rw [check_eq]
  exact AffineCellGuardRegressions.exact_amount_capacity_refusal

theorem paid_refusal_then_exhaustion (inherited charge : reference.history.AmountRadius) :
    AffineBound.check_cell_guard (bound 0#u64 0#u64 charge) 3#usize inherited (threshold 0#u64) ⟨1#usize⟩ =
        ok (.Err (.Cell 3#usize 3#usize), ⟨0#usize⟩) ∧
      AffineBound.check_cell_guard (bound 0#u64 0#u64 charge) 0#usize inherited (threshold 0#u64) ⟨0#usize⟩ =
        ok (.Err .Exhausted, ⟨0#usize⟩) := by
  simp only [check_eq]
  exact AffineCellGuardRegressions.paid_refusal_then_exhaustion inherited charge

theorem success_reads_original_inputs_and_exact_total :
    ∃ report, AffineBound.check_cell_guard (bound 0#u64 0#u64 (small 11#u64)) 0#usize (small 7#u64)
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      CellGuardBound.impl.audit report = ok (audit 0#u64 0#u64) ∧
      CellGuardBound.impl.inherited report = ok (small 7#u64) ∧
      CellGuardBound.impl.duration report = ok zeroDuration ∧
      CellGuardBound.impl.cell report = ok 0#usize ∧
      CellGuardBound.impl.threshold report = ok (threshold 4607182418800017408#u64) ∧
      CellGuardBound.local_numerator report = ok (small 11#u64) ∧
      CellGuardBound.total_radius report = ok report.total ∧ denote report.total = 18 ∧
      CellGuardBound.impl.conclusion report = ok .StrictlyBelow := by
  obtain ⟨report, called, retained_audit, retained_inherited, retained_duration, retained_cell,
    retained_threshold, retained_local, total, conclusion⟩ := AffineCellGuardRegressions.inherited_local_and_report_custody
  refine ⟨report, ?_, ?_, ?_, ?_, ?_, ?_, ?_, total_eq report, total, ?_⟩
  · rw [check_eq]
    exact called
  · rw [audit_eq, retained_audit]
    rfl
  · rw [inherited_eq, retained_inherited]
    rfl
  · rw [duration_eq, retained_duration]
    rfl
  · rw [cell_eq, retained_cell]
  · rw [threshold_eq, retained_threshold]
    rfl
  · rw [local_eq, retained_local]
    rfl
  · rw [conclusion_eq, conclusion]

theorem contact_reads_unresolved :
    ∃ report, AffineBound.check_cell_guard (bound 0#u64 4607182418800017408#u64 zero oneDuration) 0#usize zero
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      CellGuardBound.impl.conclusion report = ok .Unresolved := by
  obtain ⟨report, called, conclusion⟩ := AffineCellGuardRegressions.positive_derivative_contact
  refine ⟨report, ?_, ?_⟩
  · rw [check_eq]
    exact called
  · rw [conclusion_eq, conclusion]

theorem immediately_below_capacity_reads_total :
    ∃ report, AffineBound.check_cell_guard (bound 0#u64 0#u64 zero) 0#usize full (threshold 0#u64) ⟨1#usize⟩ =
        ok (.Ok report, ⟨0#usize⟩) ∧
      CellGuardBound.total_radius report = ok report.total ∧ denote report.total + 1 = radix ^ 132 ∧
      CellGuardBound.impl.conclusion report = ok .Unresolved := by
  obtain ⟨report, called, capacity, conclusion⟩ := AffineCellGuardRegressions.immediately_below_capacity_report
  refine ⟨report, ?_, total_eq report, capacity, ?_⟩
  · rw [check_eq]
    exact called
  · rw [conclusion_eq, conclusion]

theorem zero_duration_reads_original_cut :
    ∃ report, AffineBound.check_cell_guard (bound 0#u64 4607182418800017408#u64 zero) 0#usize zero
        (threshold 4607182418800017408#u64) ⟨1#usize⟩ = ok (.Ok report, ⟨0#usize⟩) ∧
      CellGuardBound.impl.duration report = ok zeroDuration ∧
      CellGuardBound.impl.conclusion report = ok .StrictlyBelow := by
  obtain ⟨report, called, duration, conclusion⟩ := AffineCellGuardRegressions.zero_duration_ignores_positive_slope
  refine ⟨report, ?_, ?_, ?_⟩
  · rw [check_eq]
    exact called
  · rw [duration_eq, duration]
    rfl
  · rw [conclusion_eq, conclusion]

end Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.exhausted_before_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.exhausted_before_invalid

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.bounds_before_nonfinite_keeps_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.bounds_before_nonfinite_keeps_debit

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.source_before_derivative_threshold_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.source_before_derivative_threshold_history

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.derivative_before_threshold_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.derivative_before_threshold_history

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.threshold_before_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.threshold_before_history

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.exact_history_capacity_keeps_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.exact_history_capacity_keeps_debit

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.paid_refusal_then_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.paid_refusal_then_exhaustion

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.success_reads_original_inputs_and_exact_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.success_reads_original_inputs_and_exact_total

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.contact_reads_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.contact_reads_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.immediately_below_capacity_reads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.immediately_below_capacity_reads_total

/-- info: 'Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.zero_duration_reads_original_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineCellGuardPublicRegressions.zero_duration_reads_original_cut
