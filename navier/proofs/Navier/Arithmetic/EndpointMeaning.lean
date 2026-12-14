import Navier.Arithmetic.EndpointAudit

/-! Successful Rust endpoint audits bound the exact stored-rate ODE flow. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.transport.periodic.audit.affine reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint

namespace Navier.SourceProofs.Arithmetic.EndpointAudit

open EndpointJump
set_option exponentiation.threshold 16384

set_option backward.isDefEq.respectTransparency false in
theorem cell_denotes (source derivative candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (cell : Fin source.val.length) :
    (wordCellValue source derivative candidate duration.bits cell.val : ℝ) / (2 : ℝ) ^ 2148 =
      RhsAudit.storedField candidate source.val.length cell -
        Navier.Semantics.AffineTransport.path (RhsAudit.storedField source source.val.length)
          (RhsAudit.storedField derivative source.val.length) (AffineTime.elapsed duration) cell := by
  have squared : (2 : ℝ) ^ 2148 = ((2 : ℝ) ^ 1074) ^ 2 := by rw [← pow_mul]
  simp only [wordCellValue, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    RhsAudit.storedField, Navier.Semantics.AffineTransport.path, Pi.add_apply, Pi.smul_apply, smul_eq_mul, AffineTime.elapsed, squared]
  generalize scale_eq : (2 : ℝ) ^ 1074 = scale
  have nonzero : scale ≠ 0 := by rw [← scale_eq]; positivity
  field_simp
  ring

theorem jump_denotes (source derivative candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (shape : candidate.val.length = source.val.length) :
    (partialNumerator source derivative candidate duration.bits candidate.val.length : ℝ) / (2 : ℝ) ^ 2148 =
      Navier.Endpoint.distance (RhsAudit.storedField candidate source.val.length)
        (Navier.Semantics.AffineTransport.path (RhsAudit.storedField source source.val.length)
          (RhsAudit.storedField derivative source.val.length) (AffineTime.elapsed duration)) := by
  simp only [partialNumerator, shape, Nat.cast_sum, Finset.sum_div, Navier.Endpoint.distance]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro cell _
  rw [← cell_denotes source derivative candidate duration cell, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 2148), Nat.cast_natAbs, Int.cast_abs]

theorem numerator_denotes (bound : AffineBound) (words : reference.rhs.Words) (candidate : Slice Std.U64)
    (report : EndpointBound) (checked : Report bound words candidate report) :
    (denote report.numerator : ℝ) / (2 : ℝ) ^ 4297 =
      Navier.Endpoint.distance (RhsAudit.storedField candidate words.source.val.length)
        (Navier.Semantics.AffineTransport.path (RhsAudit.storedField words.source words.source.val.length)
          (RhsAudit.storedField words.derivative words.source.val.length) (AffineTime.elapsed bound.duration)) +
        (denote bound.numerator : ℝ) / (2 : ℝ) ^ 4297 := by
  rw [checked.numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    add_div, mul_div_assoc, checked.jump, ← jump_denotes words.source words.derivative candidate bound.duration checked.shape]
  have scale : (2 : ℝ) ^ 4297 = (2 : ℝ) ^ 2149 * (2 : ℝ) ^ 2148 := by rw [← pow_add]
  rw [scale]
  field_simp
  ring

theorem successful_error (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model)
    (initialBudget budget next : reference.rhs.AuditBudget)
    (rounded : reference.transport.periodic.audit.AuditedDerivative) (residual : AffineResidual)
    (word : Std.U64) (duration : reference.duration.Duration) (bound : AffineBound)
    (candidate : Slice Std.U64) (endpointBudget endpointNext : EndpointBudget) (report : EndpointBound)
    (assembled : reference.transport.periodic.Periodic.evaluate_audited model initialBudget = ok (.Ok rounded, budget))
    (audited : reference.transport.periodic.audit.Audit.affine rounded.audit budget = ok (.Ok residual, next))
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (scaled : AffineResidual.bound residual duration = ok bound)
    (endpoint : AffineBound.audit_endpoint bound candidate endpointBudget = ok (.Ok report, endpointNext)) :
    let words := PeriodicAudit.inputWords model rounded.values
    ∃ admitted : RhsAudit.InputAdmitted words,
      report.audit = rounded.audit ∧ report.duration.bits = word ∧ report.candidate = candidate ∧
      next.remaining.val + 2 = initialBudget.remaining.val ∧
      endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
      Report bound words candidate report ∧
      Navier.Endpoint.distance (RhsAudit.storedField candidate words.source.val.length)
        ((RhsAudit.inputRing words admitted).endpoint (AffineTime.elapsed duration)
          (RhsAudit.storedField words.source words.source.val.length)) ≤
        (denote report.numerator : ℝ) / (2 : ℝ) ^ 4297 := by
  have checked_time := Duration.from_bits_spec word
  simp only [admitted_time, spec_ok] at checked_time
  have computed := AffineTime.bound_spec residual duration checked_time.2
  simp only [scaled, spec_ok] at computed
  obtain ⟨admitted, retained, duration_word, debit, error⟩ := AffineTime.successful_error model valid
    initialBudget budget next rounded residual word duration bound assembled audited admitted_time scaled
  obtain ⟨_, _, _, observed, _⟩ := PeriodicAudit.successful_distance model valid initialBudget budget rounded assembled
  have nonempty : endpointBudget.remaining ≠ 0#usize := by
    intro empty
    rw [exhausted bound candidate endpointBudget empty] at endpoint
    cases endpoint
  have checked := evaluate_spec bound (PeriodicAudit.inputWords model rounded.values) candidate
    (by rwa [retained]) admitted (computed.2.1 ▸ checked_time.2) computed.2.2.2 endpointBudget
  simp only [endpoint, spec_ok, if_neg nonempty, Outcome] at checked
  obtain ⟨endpoint_debit, report_checked⟩ := checked
  refine ⟨admitted, report_checked.audit.trans retained, ?_, report_checked.retained, debit,
    endpoint_debit, report_checked, ?_⟩
  · rw [report_checked.duration, duration_word]
  · rw [numerator_denotes bound _ candidate report report_checked, computed.2.1]
    exact (Navier.Endpoint.distance_triangle _ _ _).trans
      (add_le_add le_rfl (error (AffineTime.elapsed duration) (AffineTime.elapsed_nonnegative duration) le_rfl))

end Navier.SourceProofs.Arithmetic.EndpointAudit

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.cell_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.cell_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.jump_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.jump_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.numerator_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.numerator_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.successful_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.successful_error
