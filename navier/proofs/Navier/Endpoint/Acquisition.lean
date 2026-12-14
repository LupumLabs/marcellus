import Navier.Endpoint.Capture
import Navier.Endpoint.Operator

/-! Successful native assessment calls the canonical integer graph on captured inputs. -/

open Aeneas Aeneas.Std Result WP NavierEndpointCallerSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.EndpointCapture
open reference.transport.periodic reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.SourceProofs.EndpointAcquisition

variable [NavierSource.PublicTypes]

structure Acquired (native : periodic.PeriodicTransport) (source candidate : Slice F64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport) where
  model : Periodic
  valid : PeriodicAdmission.ValidInput model
  source_length : source.val.length = native.cells.val
  candidate_length : candidate.val.length = native.cells.val
  source_bits : PeriodicCapture.bits model.source = Adapter.words source
  right_bits : model.right_rate.bits = native.right_rate.bits
  left_bits : model.left_rate.bits = native.left_rate.bits
  called : Periodic.assess_endpoint model (Adapter.words candidate) duration limit budget endpointBudget =
    ok (.Ok report, next, endpointNext)

theorem returned (native : periodic.PeriodicTransport) (source candidate : Slice F64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (actual : periodic.PeriodicTransport.assess_endpoint native source candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext)) :
    Nonempty (Acquired native source candidate duration limit budget next endpointBudget endpointNext report) := by
  unfold periodic.PeriodicTransport.assess_endpoint periodic.endpoint.assess at actual
  by_cases low : native.cells < 3#usize
  · simp only [if_pos low, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
  rw [if_neg low] at actual
  by_cases high : native.cells > 64#usize
  · simp only [if_pos high, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
  rw [if_neg high] at actual
  by_cases source_shape : Slice.len source = native.cells
  swap
  · simp! only [bne_iff_ne, if_pos source_shape,
      core.convert.IntoFrom.into, periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
    cases actual
  by_cases candidate_shape : Slice.len candidate = native.cells
  swap
  · simp! only [source_shape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne,
      if_pos candidate_shape, core.convert.IntoFrom.into,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
    cases actual
  simp only [source_shape, candidate_shape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at actual
  have source_length : source.val.length = native.cells.val := congrArg UScalar.val source_shape
  have candidate_length : candidate.val.length = native.cells.val := congrArg UScalar.val candidate_shape
  have bounded : native.cells.val ≤ 64 := by scalar_tac
  obtain ⟨captured, capture_call, capture_valid⟩ := spec_imp_exists
    (capture_spec source candidate (candidate_length.trans source_length.symm) (by omega))
  cases captured with
  | Err error =>
      simp! only [capture_call, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
        bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
  | Ok pair =>
      obtain ⟨source_words, candidate_words⟩ := pair
      simp! only [capture_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
      obtain ⟨right, right_call, right_valid⟩ := spec_imp_exists (finite_spec native.right_rate)
      cases right with
      | Err error =>
          simp! only [right_call, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
            periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
            bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
      | Ok right =>
          simp! only [right_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
          obtain ⟨left, left_call, left_valid⟩ := spec_imp_exists (finite_spec native.left_rate)
          cases left with
          | Err error =>
              simp! only [left_call, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
                periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
                bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
          | Ok left =>
              simp! only [left_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
              obtain ⟨field, field_call, field_words, field_valid⟩ := spec_imp_exists
                (source_prefix source source_words native.cells source_length bounded
                  (by simpa only [source_length] using capture_valid.1))
              rw [field_call, bind_tc_ok] at actual
              obtain ⟨admitted, admission, checked⟩ := spec_imp_exists
                (PeriodicAdmission.new_spec field right left field_valid right_valid.2 left_valid.2)
              rw [← admission_shared] at admission
              rw [admission, bind_tc_ok] at actual
              cases admitted with
              | Err error => simp only [reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
              | Ok model =>
                  have candidate_prefix := Adapter.copied_prefix candidate candidate_words native.cells candidate_length bounded
                    (by simpa only [source_length] using capture_valid.2)
                  simp only [candidate_prefix, bind_tc_ok] at actual
                  cases audited : Periodic.assess_endpoint model (Adapter.words candidate) duration limit budget endpointBudget with
                  | fail error => simp only [audited, bind_tc_fail, reduceCtorEq] at actual
                  | div => simp only [audited, bind_tc_div, reduceCtorEq] at actual
                  | ok triple =>
                      obtain ⟨result, after_rhs, after_endpoint⟩ := triple
                      cases result with
                      | Err error => simp! only [audited, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
                      | Ok output =>
                          simp only [audited, bind_tc_ok] at actual
                          obtain ⟨rfl, rfl, rfl⟩ := actual
                          exact ⟨⟨model, checked.2.2.2, source_length, candidate_length, checked.1 ▸ field_words,
                            checked.2.1 ▸ right_valid.1, checked.2.2.1 ▸ left_valid.1, audited⟩⟩

theorem bound_error (native : periodic.PeriodicTransport) (source candidate : Slice F64)
    (word : Std.U64) (duration : reference.duration.Duration) (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (admitted_limit : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (actual : periodic.PeriodicTransport.assess_endpoint native source candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext)) :
    ∃ words : NavierArithmeticSource.reference.rhs.Words,
      ∃ admitted : RhsAudit.InputAdmitted words,
        Navier.Endpoint.Operator.Matches native (RhsAudit.inputRing words admitted) ∧
        words.source = Adapter.words source ∧ words.right_rate = native.right_rate.bits ∧
        words.left_rate = native.left_rate.bits ∧
        NavierArithmeticSource.reference.transport.periodic.audit.Audit.words report.audit = ok words ∧
        report.duration.bits = word ∧ report.limit.bits = limitWord ∧
        NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport.impl.candidate report =
          ok (Adapter.words candidate) ∧
        next.remaining.val + 2 = budget.remaining.val ∧
        endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
        Navier.Endpoint.distance (RhsAudit.storedField (Adapter.words candidate) words.source.val.length)
          ((RhsAudit.inputRing words admitted).endpoint (AffineTime.elapsed report.duration)
            (RhsAudit.storedField words.source words.source.val.length)) ≤ (OwnedEndpoint.radius report : ℝ) := by
  obtain ⟨acquired⟩ := returned native source candidate duration limit budget next endpointBudget endpointNext report actual
  obtain ⟨rounded, admitted, _, observed, time, retained_limit, captured, debit, endpoint_debit, error⟩ :=
    OwnedEndpoint.bound_error acquired.model acquired.valid (Adapter.words candidate) word duration limitWord limit
      budget next endpointBudget endpointNext report (by simpa only [duration_shared] using admitted_time)
      admitted_limit acquired.called
  refine ⟨PeriodicAudit.inputWords acquired.model rounded.values, admitted,
    ⟨?_, acquired.right_bits, acquired.left_bits⟩, acquired.source_bits,
    acquired.right_bits, acquired.left_bits, observed, time, retained_limit, captured, debit, endpoint_debit, error⟩
  change (PeriodicCapture.bits acquired.model.source).val.length = native.cells.val
  rw [acquired.source_bits]
  simpa only [Adapter.words, List.length_map] using acquired.source_length

theorem successful_error (native : periodic.PeriodicTransport) (source candidate : Slice F64)
    (word : Std.U64) (duration : reference.duration.Duration) (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (admitted_limit : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (actual : periodic.PeriodicTransport.assess_endpoint native source candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext))
    (within : report.conclusion = .WithinLimit) :
    ∃ words : NavierArithmeticSource.reference.rhs.Words,
      ∃ admitted : RhsAudit.InputAdmitted words,
        words.source = Adapter.words source ∧ words.right_rate = native.right_rate.bits ∧
        words.left_rate = native.left_rate.bits ∧
        NavierArithmeticSource.reference.transport.periodic.audit.Audit.words report.audit = ok words ∧
        report.duration.bits = word ∧ report.limit.bits = limitWord ∧
        NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport.impl.candidate report =
          ok (Adapter.words candidate) ∧
        next.remaining.val + 2 = budget.remaining.val ∧
        endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
        Navier.Endpoint.distance (RhsAudit.storedField (Adapter.words candidate) words.source.val.length)
          ((RhsAudit.inputRing words admitted).endpoint (AffineTime.elapsed report.duration)
            (RhsAudit.storedField words.source words.source.val.length)) ≤ EndpointLimits.realLimit report.limit := by
  obtain ⟨acquired⟩ := returned native source candidate duration limit budget next endpointBudget endpointNext report actual
  obtain ⟨rounded, admitted, _, observed, time, retained_limit, captured, debit, endpoint_debit, error⟩ :=
    OwnedEndpoint.successful_error acquired.model acquired.valid (Adapter.words candidate) word duration limitWord limit
      budget next endpointBudget endpointNext report (by simpa only [duration_shared] using admitted_time)
      admitted_limit acquired.called within
  exact ⟨PeriodicAudit.inputWords acquired.model rounded.values, admitted, acquired.source_bits,
    acquired.right_bits, acquired.left_bits, observed, time, retained_limit, captured, debit, endpoint_debit, error⟩

end Navier.SourceProofs.EndpointAcquisition

/-- info: 'Navier.SourceProofs.EndpointAcquisition.Acquired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointAcquisition.Acquired
/-- info: 'Navier.SourceProofs.EndpointAcquisition.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointAcquisition.returned
/-- info: 'Navier.SourceProofs.EndpointAcquisition.successful_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointAcquisition.successful_error

/-- info: 'Navier.SourceProofs.EndpointAcquisition.bound_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointAcquisition.bound_error
