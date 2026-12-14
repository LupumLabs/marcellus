import Navier.Arithmetic.EndpointTraversal
import Navier.Arithmetic.AffineTime

/-! Endpoint reports retain provenance, exact arithmetic, and charged refusal semantics. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.transport.periodic.audit.affine.time
open reference.transport.periodic.audit.affine.time.endpoint

namespace Navier.SourceProofs.Arithmetic.EndpointAudit

open EndpointJump
set_option exponentiation.threshold 16384

def Refused (words : reference.rhs.Words) (candidate : Slice Std.U64) (error : EndpointError) : Prop :=
  (candidate.val.length ≠ words.source.val.length ∧
    error = .Shape (Slice.len words.source) (Slice.len candidate)) ∨
  (candidate.val.length = words.source.val.length ∧ EndpointJump.Refusal candidate error)

def JumpOutcome (words : reference.rhs.Words) (duration : Std.U64) (candidate : Slice Std.U64)
    (returned : core.result.Result (reference.Register 66#usize) EndpointError) : Prop :=
  match returned with
  | .Ok numerator => candidate.val.length = words.source.val.length ∧
      Traversed words.source words.derivative candidate duration (.Ok numerator)
  | .Err error => Refused words candidate error

theorem jump_spec (bound : AffineBound) (words : reference.rhs.Words) (candidate : Slice Std.U64)
    (observed : reference.transport.periodic.audit.Audit.words bound.audit = ok words)
    (valid : RhsAudit.InputAdmitted words) (duration_valid : Duration.Valid bound.duration) :
    jump bound candidate ⦃ returned => JumpOutcome words bound.duration.bits candidate returned ⦄ := by
  by_cases shape : candidate.val.length = words.source.val.length
  · have same : Slice.len candidate = Slice.len words.source := by scalar_tac
    have minimum := shape ▸ valid.minimum
    have maximum := shape ▸ valid.maximum
    have source_valid : FinitePrefix words.source candidate.val.length :=
      fun cell inside => (valid.fields cell (shape ▸ inside)).1
    have derivative_valid : FinitePrefix words.derivative candidate.val.length :=
      fun cell inside => (valid.fields cell (shape ▸ inside)).2
    obtain ⟨result, called, checked⟩ := spec_imp_exists
      (cells_spec words.source words.derivative candidate bound.duration shape.symm
        (valid.shape.symm.trans shape.symm) minimum maximum source_valid derivative_valid duration_valid)
    simp only [jump, observed, bind_tc_ok, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      reference.duration.Duration.magnitude, called, spec_ok]
    cases result with
    | Ok numerator => exact ⟨shape, checked⟩
    | Err error => exact Or.inr ⟨shape, checked⟩
  · have different : (Slice.len candidate != Slice.len words.source) = true := by
      simp only [bne_iff_ne]
      intro same
      exact shape (congrArg UScalar.val same)
    simp only [jump, observed, bind_tc_ok, different, ↓reduceIte, spec_ok, JumpOutcome]
    exact Or.inl ⟨shape, rfl⟩

structure Report (bound : AffineBound) (words : reference.rhs.Words) (candidate : Slice Std.U64)
    (report : EndpointBound) : Prop where
  audit : report.audit = bound.audit
  duration : report.duration = bound.duration
  retained : report.candidate = candidate
  shape : candidate.val.length = words.source.val.length
  finite : FinitePrefix candidate candidate.val.length
  jump : denote report.jump = partialNumerator words.source words.derivative candidate bound.duration.bits candidate.val.length
  jump_capacity : denote report.jump < 2 ^ 4204
  numerator : denote report.numerator = denote bound.numerator + denote report.jump * 2 ^ 2149
  capacity : denote report.numerator < 2 ^ 8422

def Outcome (bound : AffineBound) (words : reference.rhs.Words) (candidate : Slice Std.U64)
    (returned : core.result.Result EndpointBound EndpointError) : Prop :=
  match returned with
  | .Ok report => Report bound words candidate report
  | .Err error => Refused words candidate error

theorem attempt_spec (bound : AffineBound) (words : reference.rhs.Words) (candidate : Slice Std.U64)
    (observed : reference.transport.periodic.audit.Audit.words bound.audit = ok words)
    (valid : RhsAudit.InputAdmitted words) (duration_valid : Duration.Valid bound.duration)
    (bounded : denote bound.numerator < 2 ^ 8421) :
    EndpointAttempt.evaluate ⟨()⟩ bound candidate ⦃ returned => Outcome bound words candidate returned ⦄ := by
  obtain ⟨result, called, checked⟩ := spec_imp_exists (jump_spec bound words candidate observed valid duration_valid)
  cases result with
  | Err error =>
    simpa only [EndpointAttempt.evaluate, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, Outcome, JumpOutcome] using checked
  | Ok value =>
    obtain ⟨aligned, placed, aligned_value, aligned_bound⟩ := AffineTime.place_exact value 2149#usize (by decide)
    have sum_bound : denote bound.numerator + denote aligned < 2 ^ 8422 := by
      have aligned_small : denote aligned < 2 ^ 8421 :=
        aligned_bound.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
      calc
        _ < 2 ^ 8421 + 2 ^ 8421 := Nat.add_lt_add bounded aligned_small
        _ = _ := by rw [pow_succ]; omega
    obtain ⟨numerator, added, arithmetic⟩ := overflowing_add_exact bound.numerator aligned
      (AffineTime.capacity sum_bound (by decide))
    simp! only [EndpointAttempt.evaluate, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      placed, clone_spec, added, Bool.false_eq_true, ↓reduceIte, spec_ok, Outcome]
    exact ⟨rfl, rfl, rfl, checked.1, checked.2.1, checked.2.2.1, checked.2.2.2,
      by simpa only [aligned_value, show (2149#usize).val = 2149 from rfl] using arithmetic, arithmetic ▸ sum_bound⟩

theorem exhausted (bound : AffineBound) (candidate : Slice Std.U64) (budget : EndpointBudget)
    (empty : budget.remaining = 0#usize) :
    AffineBound.audit_endpoint bound candidate budget = ok (.Err .Exhausted, budget) := by
  simp [AffineBound.audit_endpoint, EndpointBudget.charge, empty,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem charge_available (budget : EndpointBudget) (available : 0 < budget.remaining.val) :
    ∃ remaining, remaining.val + 1 = budget.remaining.val ∧
      EndpointBudget.charge budget = ok (.Ok ⟨()⟩, ⟨remaining⟩) := by
  obtain ⟨remaining, subtracted, count⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
  refine ⟨remaining, by scalar_tac, ?_⟩
  have nonzero : budget.remaining ≠ 0#usize := by scalar_tac
  simp [EndpointBudget.charge, nonzero, subtracted]

theorem evaluate_spec (bound : AffineBound) (words : reference.rhs.Words) (candidate : Slice Std.U64)
    (observed : reference.transport.periodic.audit.Audit.words bound.audit = ok words)
    (valid : RhsAudit.InputAdmitted words) (duration_valid : Duration.Valid bound.duration)
    (bounded : denote bound.numerator < 2 ^ 8421) (budget : EndpointBudget) :
    AffineBound.audit_endpoint bound candidate budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧ Outcome bound words candidate returned.1 ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [exhausted bound candidate budget empty, spec_ok, if_pos empty]
  have available : 0 < budget.remaining.val := by scalar_tac
  obtain ⟨remaining, debit, charged⟩ := charge_available budget available
  obtain ⟨result, called, checked⟩ := spec_imp_exists
    (attempt_spec bound words candidate observed valid duration_valid bounded)
  simp! only [AffineBound.audit_endpoint, charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    called, spec_ok, if_neg empty]
  exact ⟨debit, checked⟩

theorem accessors (report : EndpointBound) (budget : EndpointBudget) :
    EndpointBound.impl.audit report = ok report.audit ∧
      EndpointBound.impl.duration report = ok report.duration ∧
      EndpointBound.impl.candidate report = ok report.candidate ∧
      EndpointBound.jump_numerator report = ok report.jump ∧
      EndpointBound.impl.numerator report = ok report.numerator ∧
      EndpointBudget.impl.remaining budget = ok budget.remaining := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.EndpointAudit

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.Refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.Refused

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.JumpOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.JumpOutcome

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.jump_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.jump_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.Report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.Report

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.Outcome

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.attempt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.attempt_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.exhausted

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.charge_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.charge_available

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.evaluate_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointAudit.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointAudit.accessors
