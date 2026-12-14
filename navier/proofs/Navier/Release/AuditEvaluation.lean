import Navier.Release.AuditCompute

/-! Returned audit evidence binds the complete field residual to its reserved work debit. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

theorem evaluate_admitted (words : Words) (valid : InputAdmitted words) (budget : AuditBudget)
    (available : 0 < budget.remaining.val) :
    ∃ residual next, evaluate words budget = ok (.Ok residual, next) := by
  obtain ⟨remaining, _, charged⟩ := charge_available budget available
  obtain ⟨length, numerator, computed, _, _⟩ := compute_admitted words valid
  refine ⟨⟨words, length, numerator⟩, ⟨remaining⟩, ?_⟩
  simp! only [evaluate, AuditAttempt.evaluate, charged, computed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem evaluate_returned (words : Words) (budget next : AuditBudget) (residual : Residual)
    (actual : evaluate words budget = ok (.Ok residual, next)) :
    next.remaining.val + 1 = budget.remaining.val ∧ residual.words = words ∧
      ∃ valid : InputAdmitted words, denote residual.scaled_length = Word.magnitude words.length ∧
        denote residual.numerator = (wordSubject words valid).numerator := by
  obtain ⟨debit, retained, computed⟩ := successful_return words budget next residual actual
  exact ⟨debit, retained, compute_returned words residual.scaled_length residual.numerator computed⟩

theorem evaluate_success_iff (words : Words) (budget : AuditBudget) :
    (∃ residual next, evaluate words budget = ok (.Ok residual, next)) ↔
      InputAdmitted words ∧ 0 < budget.remaining.val := by
  constructor
  · rintro ⟨residual, next, actual⟩
    obtain ⟨debit, _, valid, _, _⟩ := evaluate_returned words budget next residual actual
    exact ⟨valid, by omega⟩
  · rintro ⟨valid, available⟩
    exact evaluate_admitted words valid budget available

def residualValue (residual : Residual) : ℚ :=
  (denote residual.numerator : ℚ) /
    (Endpoint.Uniformization.wordDenominator.val * denote residual.scaled_length : Nat)

theorem evaluate_residual (words : Words) (budget next : AuditBudget) (residual : Residual)
    (actual : evaluate words budget = ok (.Ok residual, next)) :
    ∃ valid : InputAdmitted words, residualValue residual = (wordSubject words valid).residual := by
  obtain ⟨_, _, valid, length_value, numerator_value⟩ := evaluate_returned words budget next residual actual
  refine ⟨valid, ?_⟩
  simp only [residualValue, Navier.Release.WordSubject.residual, length_value, numerator_value]
  rfl

theorem evaluate_distance (words : Words) (budget next : AuditBudget) (residual : Residual)
    (actual : evaluate words budget = ok (.Ok residual, next)) :
    ∃ valid : InputAdmitted words,
      let subject := wordSubject words valid
      (residualValue residual : ℝ) = Endpoint.distance
        (fun i => (Endpoint.decode (subject.candidate i).val : ℝ))
        ((subject.lattice.grid.barycentric subject.lattice.point).reset
          (subject.lattice.stockValue (Word.magnitude words.stock))
          (fun i => (Endpoint.decode (subject.source i).val : ℝ))) := by
  obtain ⟨valid, value⟩ := evaluate_residual words budget next residual actual
  refine ⟨valid, ?_⟩
  rw [value]
  exact (wordSubject words valid).residual_denotes

/-- The staged call uses the attempt returned by this exact budget charge. -/
theorem charged_distance (words : Words) (budget next : AuditBudget)
    (attempt : AuditAttempt) (residual : Residual)
    (charged : AuditBudget.charge budget = ok (.Ok attempt, next))
    (evaluated : AuditAttempt.evaluate attempt words = ok (.Ok residual)) :
    next.remaining.val + 1 = budget.remaining.val ∧ residual.words = words ∧
      ∃ valid : InputAdmitted words,
        let subject := wordSubject words valid
        (residualValue residual : ℝ) = Endpoint.distance
          (fun i => (Endpoint.decode (subject.candidate i).val : ℝ))
          ((subject.lattice.grid.barycentric subject.lattice.point).reset
            (subject.lattice.stockValue (Word.magnitude words.stock))
            (fun i => (Endpoint.decode (subject.source i).val : ℝ))) := by
  have actual : evaluate words budget = ok (.Ok residual, next) := by
    rw [charged_evaluation words budget next attempt charged, evaluated]
    rfl
  obtain ⟨debit, retained, _⟩ := evaluate_returned words budget next residual actual
  exact ⟨debit, retained, evaluate_distance words budget next residual actual⟩

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.charged_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.charged_distance

/-- info: 'Navier.SourceProofs.ReleaseAudit.evaluate_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.evaluate_admitted
/-- info: 'Navier.SourceProofs.ReleaseAudit.evaluate_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.evaluate_returned
/-- info: 'Navier.SourceProofs.ReleaseAudit.evaluate_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.evaluate_success_iff
/-- info: 'Navier.SourceProofs.ReleaseAudit.residualValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.residualValue
/-- info: 'Navier.SourceProofs.ReleaseAudit.evaluate_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.evaluate_residual
/-- info: 'Navier.SourceProofs.ReleaseAudit.evaluate_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.evaluate_distance
