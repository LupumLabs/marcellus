import Navier.Arithmetic.EndpointProgress
import Navier.Endpoint.Prepared

/-! Native endpoint capture and assessment return without a successful-call premise. -/

open Aeneas Aeneas.Std Result WP NavierEndpointCallerSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.EndpointCapture
open reference.transport.periodic reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.SourceProofs.EndpointAcquisition

variable [NavierSource.PublicTypes]

theorem assess_total (native : periodic.PeriodicTransport) (source candidate : Slice F64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (duration_valid : Duration.Valid duration) (limit_valid : EndpointLimits.Valid limit)
    (budget : reference.rhs.AuditBudget) (endpointBudget : EndpointBudget) :
    ∃ decision next endpointNext,
      periodic.PeriodicTransport.assess_endpoint native source candidate duration limit budget endpointBudget =
        ok (decision, next, endpointNext) := by
  unfold periodic.PeriodicTransport.assess_endpoint periodic.endpoint.assess
  by_cases low : native.cells < 3#usize
  · simp only [if_pos low]
    exact ⟨_, _, _, rfl⟩
  rw [if_neg low]
  by_cases high : native.cells > 64#usize
  · simp only [if_pos high]
    exact ⟨_, _, _, rfl⟩
  rw [if_neg high]
  by_cases source_shape : Slice.len source = native.cells
  swap
  · simp! only [bne_iff_ne, if_pos source_shape, core.convert.IntoFrom.into,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from, bind_tc_ok]
    exact ⟨_, _, _, rfl⟩
  by_cases candidate_shape : Slice.len candidate = native.cells
  swap
  · simp! only [source_shape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      bne_iff_ne, if_pos candidate_shape, core.convert.IntoFrom.into,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from, bind_tc_ok]
    exact ⟨_, _, _, rfl⟩
  simp only [source_shape, candidate_shape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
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
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from, bind_tc_ok]
    exact ⟨_, _, _, rfl⟩
  | Ok pair =>
    obtain ⟨source_words, candidate_words⟩ := pair
    simp! only [capture_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨right, right_call, right_valid⟩ := spec_imp_exists (finite_spec native.right_rate)
    cases right with
    | Err error =>
      simp! only [right_call, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from, bind_tc_ok]
      exact ⟨_, _, _, rfl⟩
    | Ok right =>
      simp! only [right_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      obtain ⟨left, left_call, left_valid⟩ := spec_imp_exists (finite_spec native.left_rate)
      cases left with
      | Err error =>
        simp! only [left_call, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
          periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from, bind_tc_ok]
        exact ⟨_, _, _, rfl⟩
      | Ok left =>
        simp! only [left_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨field, field_call, _, field_valid⟩ := spec_imp_exists
          (source_prefix source source_words native.cells source_length bounded
            (by simpa only [source_length] using capture_valid.1))
        rw [field_call, bind_tc_ok]
        obtain ⟨admitted, admission, checked⟩ := spec_imp_exists
          (PeriodicAdmission.new_spec field right left field_valid right_valid.2 left_valid.2)
        rw [← admission_shared] at admission
        rw [admission, bind_tc_ok]
        cases admitted with
        | Err error => exact ⟨_, _, _, rfl⟩
        | Ok model =>
          have copied := Adapter.copied_prefix candidate candidate_words native.cells candidate_length bounded
            (by simpa only [source_length] using capture_valid.2)
          simp only [copied, bind_tc_ok]
          obtain ⟨decision, next, endpointNext, audited⟩ := OwnedEndpoint.assess_total model checked.2.2.2
            (Adapter.words candidate) duration limit duration_valid limit_valid budget endpointBudget
          rw [← assessment_shared] at audited
          cases decision <;> simp! only [audited, bind_tc_ok] <;> exact ⟨_, _, _, rfl⟩

end Navier.SourceProofs.EndpointAcquisition

namespace Navier.SourceProofs.PreparedEndpoint

variable [NavierSource.PublicTypes]

theorem assess_total (prepared : Prepared) (native : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (duration_valid : Duration.Valid duration) (limit_valid : EndpointLimits.Valid limit)
    (budget : reference.rhs.AuditBudget) (endpointBudget : EndpointBudget) :
    ∃ decision back next endpointNext,
      hybrid.endpoint.assess_prepared prepared native duration limit budget endpointBudget =
        ok (decision, back, next, endpointNext) := by
  obtain ⟨decision, next, endpointNext, actual⟩ := EndpointAcquisition.assess_total native
    (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
    duration limit duration_valid limit_valid budget endpointBudget
  cases decision with
  | Err error => exact ⟨_, _, _, _, refused prepared native duration limit budget next endpointBudget endpointNext error actual⟩
  | Ok report => exact ⟨_, _, _, _, assessed prepared native duration limit budget next endpointBudget endpointNext report actual⟩

end Navier.SourceProofs.PreparedEndpoint

/-- info: 'Navier.SourceProofs.EndpointAcquisition.assess_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointAcquisition.assess_total

/-- info: 'Navier.SourceProofs.PreparedEndpoint.assess_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.PreparedEndpoint.assess_total
