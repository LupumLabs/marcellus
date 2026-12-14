import Navier.Release.AuditEvaluation

/-! Every stored-word input produces an ordinary audit decision, including refusal. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

theorem compute_total (words : Words) : ∃ decision, compute words = ok decision := by
  classical
  by_cases refused : ∃ error, compute words = ok (.Err error)
  · obtain ⟨error, actual⟩ := refused
    exact ⟨.Err error, actual⟩
  · have valid := compute_admitted_of_no_refusal words (by simpa using refused)
    obtain ⟨length, numerator, actual, _, _⟩ := compute_admitted words valid
    exact ⟨.Ok (length, numerator), actual⟩

theorem attempt_total (attempt : AuditAttempt) (words : Words) :
    ∃ decision, AuditAttempt.evaluate attempt words = ok decision := by
  obtain ⟨decision, actual⟩ := compute_total words
  cases decision <;> simp! [AuditAttempt.evaluate, actual]

theorem evaluate_total (words : Words) (budget : AuditBudget) :
    ∃ decision next, evaluate words budget = ok (decision, next) := by
  by_cases empty : budget.remaining = 0#usize
  · exact ⟨.Err .Exhausted, budget, evaluate_exhausted words budget empty⟩
  · obtain ⟨remaining, _, charged⟩ := charge_available budget (by scalar_tac)
    obtain ⟨decision, actual⟩ := attempt_total ⟨()⟩ words
    exact ⟨decision, ⟨remaining⟩, by rw [charged_evaluation words budget ⟨remaining⟩ ⟨()⟩ charged, actual]; rfl⟩

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.compute_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseAudit.compute_total

/-- info: 'Navier.SourceProofs.ReleaseAudit.attempt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseAudit.attempt_total

/-- info: 'Navier.SourceProofs.ReleaseAudit.evaluate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseAudit.evaluate_total
