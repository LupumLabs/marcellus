import Navier.ArithmeticSource.Funs
import Navier.Word

/-! Actual audit returns retain their input words and reserved work debit. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

theorem charge_exhausted (budget : AuditBudget) (empty : budget.remaining = 0#usize) :
    AuditBudget.charge budget = ok (.Err .Exhausted, budget) := by
  simp [AuditBudget.charge, empty]

theorem charge_available (budget : AuditBudget) (available : 0 < budget.remaining.val) :
    ∃ remaining, remaining.val + 1 = budget.remaining.val ∧
      AuditBudget.charge budget = ok (.Ok ⟨()⟩, ⟨remaining⟩) := by
  obtain ⟨remaining, subtracted, count⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
  refine ⟨remaining, by scalar_tac, ?_⟩
  have nonzero : budget.remaining ≠ 0#usize := by scalar_tac
  simp [AuditBudget.charge, nonzero, subtracted]

theorem charge_returned (budget next : AuditBudget) (attempt : AuditAttempt)
    (actual : AuditBudget.charge budget = ok (.Ok attempt, next)) :
    next.remaining.val + 1 = budget.remaining.val := by
  have available : 0 < budget.remaining.val := by
    by_contra absent
    have zero : budget.remaining = 0#usize := by scalar_tac
    rw [charge_exhausted budget zero] at actual
    cases actual
  obtain ⟨remaining, debit, charged⟩ := charge_available budget available
  rw [charged] at actual
  have same := (Prod.mk.inj (Result.ok.inj actual)).2
  cases same
  exact debit

theorem charged_evaluation (words : Words) (budget next : AuditBudget) (attempt : AuditAttempt)
    (actual : AuditBudget.charge budget = ok (.Ok attempt, next)) :
    evaluate words budget = (do
      let result ← AuditAttempt.evaluate attempt words
      ok (result, next)) := by
  simp! only [evaluate, actual, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem evaluate_exhausted (words : Words) (budget : AuditBudget)
    (empty : budget.remaining = 0#usize) :
    evaluate words budget = ok (.Err .Exhausted, budget) := by
  simp [evaluate, AuditAttempt.evaluate, charge_exhausted budget empty,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem returned_boundary (words : Words) (budget next : AuditBudget)
    (result : core.result.Result Residual AuditError)
    (available : 0 < budget.remaining.val)
    (actual : evaluate words budget = ok (result, next)) :
    next.remaining.val + 1 = budget.remaining.val ∧
      (∀ residual, result = .Ok residual → residual.words = words ∧
        compute words = ok (.Ok (residual.scaled_length, residual.numerator))) ∧
      (∀ error, result = .Err error → compute words = ok (.Err error)) := by
  obtain ⟨remaining, count, charged⟩ := charge_available budget available
  cases computed : compute words with
  | fail error => simp [evaluate, AuditAttempt.evaluate, charged, computed,
      core.result.Result.Insts.CoreOpsTry.branch] at actual
  | div => simp [evaluate, AuditAttempt.evaluate, charged, computed,
      core.result.Result.Insts.CoreOpsTry.branch] at actual
  | ok value =>
    cases value with
    | Err error =>
      simp! [evaluate, AuditAttempt.evaluate, charged, computed,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      obtain ⟨rfl, rfl⟩ := actual
      simp [count]
    | Ok pair =>
      obtain ⟨length, numerator⟩ := pair
      simp! [evaluate, AuditAttempt.evaluate, charged, computed,
        core.result.Result.Insts.CoreOpsTry.branch] at actual
      obtain ⟨rfl, rfl⟩ := actual
      simp [count]

theorem successful_return (words : Words) (budget next : AuditBudget) (residual : Residual)
    (actual : evaluate words budget = ok (.Ok residual, next)) :
    next.remaining.val + 1 = budget.remaining.val ∧ residual.words = words ∧
      compute words = ok (.Ok (residual.scaled_length, residual.numerator)) := by
  have available : 0 < budget.remaining.val := by
    by_contra absent
    have zero : budget.remaining = 0#usize := by scalar_tac
    rw [evaluate_exhausted words budget zero] at actual
    cases actual
  obtain ⟨debit, retained, _⟩ := returned_boundary words budget next (.Ok residual) available actual
  exact ⟨debit, retained residual rfl⟩

theorem decoder_shared (word : Std.U64) :
    binary64.Nonnegative.from_bits word = NavierSource.binary64.Nonnegative.from_bits word := rfl

theorem parts_shared (word : binary64.Nonnegative) :
    binary64.Nonnegative.parts word = NavierSource.binary64.Nonnegative.parts word := rfl

theorem decoded_return (word : Std.U64) (decoded : binary64.Nonnegative)
    (actual : binary64.Nonnegative.from_bits word = ok (.Ok decoded)) :
    Word.Decoded word decoded := by
  rw [decoder_shared] at actual
  exact Word.from_bits_value word decoded actual

theorem words_return (residual : Residual) :
    Residual.impl.words residual = ok residual.words := rfl

theorem numerator_return (residual : Residual) :
    Residual.impl.numerator residual = ok residual.numerator := rfl

theorem length_return (residual : Residual) :
    Residual.impl.scaled_length residual = ok residual.scaled_length := rfl

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.charge_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.charge_returned

/-- info: 'Navier.SourceProofs.ReleaseAudit.charged_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.charged_evaluation

/-- info: 'Navier.SourceProofs.ReleaseAudit.charge_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.charge_exhausted

/-- info: 'Navier.SourceProofs.ReleaseAudit.charge_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.charge_available

/-- info: 'Navier.SourceProofs.ReleaseAudit.evaluate_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.evaluate_exhausted

/-- info: 'Navier.SourceProofs.ReleaseAudit.returned_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.returned_boundary

/-- info: 'Navier.SourceProofs.ReleaseAudit.successful_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.successful_return

/-- info: 'Navier.SourceProofs.ReleaseAudit.decoder_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.decoder_shared

/-- info: 'Navier.SourceProofs.ReleaseAudit.parts_shared' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.parts_shared

/-- info: 'Navier.SourceProofs.ReleaseAudit.decoded_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.decoded_return

/-- info: 'Navier.SourceProofs.ReleaseAudit.words_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.words_return

/-- info: 'Navier.SourceProofs.ReleaseAudit.numerator_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.numerator_return

/-- info: 'Navier.SourceProofs.ReleaseAudit.length_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.length_return
