import Navier.Arithmetic.EndpointLimit

/-! Owned reports retain the exact endpoint certificate and its input words. -/

open scoped NNReal

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open reference.transport.periodic reference.transport.periodic.audit
open reference.transport.periodic.audit.affine reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.endpoint

namespace Navier.SourceProofs.Arithmetic.OwnedEndpoint

private abbrev CaptureState := Array Std.U64 64#usize × Std.Usize

def Copied (input : Slice Std.U64) (output : Array Std.U64 64#usize) (count : Nat) : Prop :=
  ∀ index < count, output.val[index]! = input.val[index]!

theorem capture_spec (input : Slice Std.U64) (bounded : input.val.length ≤ 64) :
    reference.transport.periodic.audit.endpoint.capture input ⦃ returned => Copied input returned input.val.length ⦄ := by
  unfold reference.transport.periodic.audit.endpoint.capture reference.transport.periodic.audit.endpoint.capture_loop
  apply loop.spec_decr_nat
    (measure := fun (state : CaptureState) => input.val.length - state.2.val)
    (inv := fun (state : CaptureState) => state.2.val ≤ input.val.length ∧ Copied input state.1 state.2.val)
    (post := fun returned => Copied input returned input.val.length)
    (body := fun (state : CaptureState) => reference.transport.periodic.audit.endpoint.capture_loop.body input (Slice.len input) state.1 state.2)
    (x := (Array.repeat 64#usize 0#u64, 0#usize))
  · rintro ⟨output, cell⟩ ⟨count, prior⟩
    dsimp only at count prior ⊢
    by_cases inside : cell.val < input.val.length
    · have active : cell < Slice.len input := by scalar_tac
      obtain ⟨word, read, word_eq⟩ := spec_imp_exists (Slice.index_usize_spec input cell inside)
      obtain ⟨updated, update, updated_eq⟩ := spec_imp_exists
        (Array.update_spec output cell word (by scalar_tac))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = cell.val + 1 := by scalar_tac
      simp only [reference.transport.periodic.audit.endpoint.capture_loop.body, if_pos active, read, update, advanced, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro index before
      by_cases old : index < cell.val
      · have unchanged := Array.getElem!_Nat_set_ne output cell index word (by omega)
        simp only [Array.getElem!_Nat_eq] at unchanged
        exact unchanged.trans (prior index old)
      · have same : index = cell.val := by omega
        subst index
        have stored := Array.getElem!_Nat_set_eq output cell cell.val word ⟨rfl, by scalar_tac⟩
        simp only [Array.getElem!_Nat_eq] at stored
        simpa only [word_eq, getElem!_pos input.val cell.val inside] using stored
    · have finished : ¬cell < Slice.len input := by scalar_tac
      have final_count : cell.val = input.val.length := by omega
      simp only [reference.transport.periodic.audit.endpoint.capture_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using prior
  · simp [Copied]

def packaged (audit : Audit) (duration : reference.duration.Duration)
    (candidate : Slice Std.U64) (captured : Array Std.U64 64#usize)
    (limit : EndpointLimit) (assessment : EndpointAssessment) : EndpointReport :=
  ⟨audit, duration, captured, Slice.len candidate, assessment.bound.jump,
    assessment.bound.numerator, limit, assessment.conclusion⟩

structure Execution (model : Periodic) (candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport) where
  rounded : AuditedDerivative
  intermediate : reference.rhs.AuditBudget
  residual : AffineResidual
  bound : AffineBound
  endpoint : EndpointBound
  assessment : EndpointAssessment
  captured : Array Std.U64 64#usize
  assembled : Periodic.evaluate_audited model budget = ok (.Ok rounded, intermediate)
  audited : Audit.affine rounded.audit intermediate = ok (.Ok residual, next)
  scaled : AffineResidual.bound residual duration = ok bound
  endpoint_call : AffineBound.audit_endpoint bound candidate endpointBudget = ok (.Ok endpoint, endpointNext)
  assessed : EndpointBound.assess endpoint limit = ok assessment
  copied : reference.transport.periodic.audit.endpoint.capture candidate = ok captured
  report_eq : report = packaged rounded.audit duration candidate captured limit assessment

theorem returned (model : Periodic) (candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (actual : Periodic.assess_endpoint model candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext)) :
    Nonempty (Execution model candidate duration limit budget next endpointBudget endpointNext report) := by
  unfold Periodic.assess_endpoint audit.assess_endpoint endpoint.assess at actual
  cases assembled : Periodic.evaluate_audited model budget with
  | fail error => simp only [assembled, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [assembled, bind_tc_div, reduceCtorEq] at actual
  | ok pair =>
    rcases pair with ⟨result, intermediate⟩
    cases result with
    | Err error => simp! only [assembled, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
    | Ok rounded =>
      simp! only [assembled, bind_tc_ok, AuditedDerivative.into_parts] at actual
      cases audited : Audit.affine rounded.audit intermediate with
      | fail error => simp only [audited, bind_tc_fail, reduceCtorEq] at actual
      | div => simp only [audited, bind_tc_div, reduceCtorEq] at actual
      | ok pair =>
        rcases pair with ⟨result, after_rhs⟩
        cases result with
        | Err error => simp! only [audited, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
        | Ok residual =>
          simp! only [audited, bind_tc_ok] at actual
          cases scaled : AffineResidual.bound residual duration with
          | fail error => simp only [scaled, bind_tc_fail, reduceCtorEq] at actual
          | div => simp only [scaled, bind_tc_div, reduceCtorEq] at actual
          | ok bound =>
            simp only [scaled, bind_tc_ok] at actual
            cases endpoint_call : AffineBound.audit_endpoint bound candidate endpointBudget with
            | fail error => simp only [endpoint_call, bind_tc_fail, reduceCtorEq] at actual
            | div => simp only [endpoint_call, bind_tc_div, reduceCtorEq] at actual
            | ok pair =>
              rcases pair with ⟨result, after_endpoint⟩
              cases result with
              | Err error => simp! only [endpoint_call, bind_tc_ok, reduceCtorEq, Result.ok.injEq, Prod.mk.injEq, false_and] at actual
              | Ok endpoint =>
                simp! only [endpoint_call, bind_tc_ok] at actual
                cases assessed : EndpointBound.assess endpoint limit with
                | fail error => simp only [assessed, bind_tc_fail, reduceCtorEq] at actual
                | div => simp only [assessed, bind_tc_div, reduceCtorEq] at actual
                | ok assessment =>
                  simp only [assessed, bind_tc_ok, EndpointAssessment.impl.bound,
                    EndpointBound.jump_numerator, EndpointBound.impl.numerator, clone_spec,
                    EndpointAssessment.impl.conclusion] at actual
                  cases copied : reference.transport.periodic.audit.endpoint.capture candidate with
                  | fail error => simp only [copied, bind_tc_fail, reduceCtorEq] at actual
                  | div => simp only [copied, bind_tc_div, reduceCtorEq] at actual
                  | ok captured =>
                    simp only [copied, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
                    rcases actual with ⟨same, rfl, rfl⟩
                    exact ⟨⟨rounded, intermediate, residual, bound, endpoint, assessment, captured,
                      assembled, audited, scaled, endpoint_call, assessed, copied, same.symm⟩⟩

theorem copied_prefix (input : Slice Std.U64) (output : Array Std.U64 64#usize)
    (copied : Copied input output input.val.length) (bounded : input.val.length ≤ 64) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
      output ⟨Slice.len input⟩ = ok input := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨result, actual, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨Slice.len input⟩ output.to_slice (by simpa using bounded))
  have exact_bits : result = input := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa using length
    · intro index in_result in_input
      have digit := copied index in_input
      simp only [values, Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero] at *
      simpa only [List.getElem_take, getElem!_pos output.val index (by simp; omega),
        getElem!_pos input.val index in_input] using digit
  rw [exact_bits] at actual
  exact actual

noncomputable def radius (report : EndpointReport) : ℝ≥0 :=
  ⟨(denote report.numerator : ℝ) / 2 ^ 4297, by positivity⟩

theorem radius_coe (report : EndpointReport) :
    (radius report : ℝ) = (denote report.numerator : ℝ) / 2 ^ 4297 := rfl

theorem bound_error (model : Periodic) (valid : PeriodicAdmission.ValidInput model)
    (candidate : Slice Std.U64) (word : Std.U64) (duration : reference.duration.Duration)
    (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (admitted_limit : EndpointLimit.from_bits limitWord = ok (.Ok limit))
    (actual : Periodic.assess_endpoint model candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext)) :
    ∃ rounded : AuditedDerivative,
      let words := PeriodicAudit.inputWords model rounded.values
      ∃ admitted : RhsAudit.InputAdmitted words,
        report.audit = rounded.audit ∧ Audit.words report.audit = ok words ∧
        report.duration.bits = word ∧ report.limit.bits = limitWord ∧
        EndpointReport.impl.candidate report = ok candidate ∧
        next.remaining.val + 2 = budget.remaining.val ∧
        endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
        Navier.Endpoint.distance (RhsAudit.storedField candidate words.source.val.length)
          ((RhsAudit.inputRing words admitted).endpoint (AffineTime.elapsed report.duration)
            (RhsAudit.storedField words.source words.source.val.length)) ≤ (radius report : ℝ) := by
  obtain ⟨execution⟩ := returned model candidate duration limit budget next endpointBudget endpointNext report actual
  obtain ⟨admitted, retained_audit, duration_bits, retained_candidate,
    debit, endpoint_debit, checked, error⟩ :=
    EndpointAudit.successful_error model valid budget execution.intermediate next execution.rounded
      execution.residual word duration execution.bound candidate endpointBudget endpointNext execution.endpoint
      execution.assembled execution.audited admitted_time execution.scaled execution.endpoint_call
  have admitted_limit_spec := EndpointLimits.from_bits_spec limitWord
  simp only [admitted_limit, spec_ok] at admitted_limit_spec
  have assessed := EndpointLimits.assess_spec execution.endpoint limit admitted_limit_spec.2
  simp only [execution.assessed, spec_ok] at assessed
  have bounded : candidate.val.length ≤ 64 := checked.shape ▸ admitted.maximum
  have copied := capture_spec candidate bounded
  simp only [execution.copied, spec_ok] at copied
  have captured := copied_prefix candidate execution.captured copied bounded
  obtain ⟨_, _, _, observed, _⟩ := PeriodicAudit.successful_distance model valid budget
    execution.intermediate execution.rounded execution.assembled
  have time := Duration.from_bits_spec word
  simp only [admitted_time, spec_ok] at time
  refine ⟨execution.rounded, admitted, ?_⟩
  simp only [execution.report_eq, packaged]
  refine ⟨True.intro, observed, time.1, admitted_limit_spec.1, ?_, debit, endpoint_debit, ?_⟩
  · simpa only [EndpointReport.impl.candidate] using captured
  · simpa only [radius_coe, assessed.1] using error

theorem radius_within (model : Periodic) (candidate : Slice Std.U64)
    (duration : reference.duration.Duration) (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (admitted_limit : EndpointLimit.from_bits limitWord = ok (.Ok limit))
    (actual : Periodic.assess_endpoint model candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext))
    (within : report.conclusion = .WithinLimit) :
    (radius report : ℝ) ≤ EndpointLimits.realLimit report.limit := by
  obtain ⟨execution⟩ := returned model candidate duration limit budget next endpointBudget endpointNext report actual
  have valid := EndpointLimits.from_bits_spec limitWord
  simp only [admitted_limit, spec_ok] at valid
  have assessed := EndpointLimits.assess_spec execution.endpoint limit valid.2
  simp only [execution.assessed, spec_ok] at assessed
  have conclusion : execution.assessment.conclusion = .WithinLimit := by
    simpa only [execution.report_eq, packaged] using within
  have bounded := EndpointLimits.within_real execution.endpoint limit valid.2
    execution.assessment execution.assessed conclusion
  simpa only [execution.report_eq, packaged, radius_coe, assessed.1] using bounded

theorem successful_error (model : Periodic) (valid : PeriodicAdmission.ValidInput model)
    (candidate : Slice Std.U64) (word : Std.U64) (duration : reference.duration.Duration)
    (limitWord : Std.U64) (limit : EndpointLimit)
    (budget next : reference.rhs.AuditBudget) (endpointBudget endpointNext : EndpointBudget)
    (report : EndpointReport)
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (admitted_limit : EndpointLimit.from_bits limitWord = ok (.Ok limit))
    (actual : Periodic.assess_endpoint model candidate duration limit budget endpointBudget =
      ok (.Ok report, next, endpointNext))
    (within : report.conclusion = .WithinLimit) :
    ∃ rounded : AuditedDerivative,
      let words := PeriodicAudit.inputWords model rounded.values
      ∃ admitted : RhsAudit.InputAdmitted words,
        report.audit = rounded.audit ∧ Audit.words report.audit = ok words ∧
        report.duration.bits = word ∧ report.limit.bits = limitWord ∧
        EndpointReport.impl.candidate report = ok candidate ∧
        next.remaining.val + 2 = budget.remaining.val ∧
        endpointNext.remaining.val + 1 = endpointBudget.remaining.val ∧
        Navier.Endpoint.distance (RhsAudit.storedField candidate words.source.val.length)
          ((RhsAudit.inputRing words admitted).endpoint (AffineTime.elapsed report.duration)
            (RhsAudit.storedField words.source words.source.val.length)) ≤ EndpointLimits.realLimit report.limit := by
  obtain ⟨rounded, admitted, retained, observed, time, limit_bits, captured, debit, endpoint_debit, error⟩ :=
    bound_error model valid candidate word duration limitWord limit budget next endpointBudget endpointNext
      report admitted_time admitted_limit actual
  exact ⟨rounded, admitted, retained, observed, time, limit_bits, captured, debit, endpoint_debit,
    error.trans (radius_within model candidate duration limitWord limit budget next endpointBudget endpointNext
      report admitted_limit actual within)⟩

theorem accessors (report : EndpointReport) :
    EndpointReport.impl.audit report = ok report.audit ∧
    EndpointReport.impl.duration report = ok report.duration ∧
    EndpointReport.jump_numerator report = ok report.jump ∧
    EndpointReport.impl.numerator report = ok report.numerator ∧
    EndpointReport.impl.limit report = ok report.limit ∧
    EndpointReport.impl.conclusion report = ok report.conclusion := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.OwnedEndpoint

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.Copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.Copied

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.capture_spec

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.packaged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.packaged

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.Execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.Execution

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.returned

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.copied_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.copied_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.successful_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.successful_error

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.accessors

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.radius

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.bound_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.bound_error

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.radius_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.radius_within

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedEndpoint.radius_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedEndpoint.radius_coe
