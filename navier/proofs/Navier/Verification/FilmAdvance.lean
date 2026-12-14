import Navier.Film.Advance
import Navier.Verification.DependentOutcome

/-! Evidence retains the complete advanced candidate and exact move refusal. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film

namespace Navier.Verification.FilmAdvance

open MinervaExtract.ResultModel

variable (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
  (allowance : U32) (input : Array (Option film.Drop) N)

structure SuccessEvidence (value : film.advance.Advanced N) : Type where
  actual : film.advance.evaluate input pane law wind allowance = ok (.Ok value)
  specification : Advance.Successful N pane law wind allowance input value

structure RefusalEvidence (refusal : film.Refusal) : Type where
  actual : film.advance.evaluate input pane law wind allowance = ok (.Err refusal)
  specification : Advance.Refused N pane law wind allowance input refusal

def successEvidence (bounded : N.val ≤ 64) (value : film.advance.Advanced N)
    (actual : film.advance.evaluate input pane law wind allowance = ok (.Ok value)) :
    SuccessEvidence N pane law wind allowance input value :=
  ⟨actual, Advance.evaluate_returns N pane law wind allowance input bounded (.Ok value) actual⟩

def refusalEvidence (bounded : N.val ≤ 64) (refusal : film.Refusal)
    (actual : film.advance.evaluate input pane law wind allowance = ok (.Err refusal)) :
    RefusalEvidence N pane law wind allowance input refusal :=
  ⟨actual, Advance.evaluate_returns N pane law wind allowance input bounded (.Err refusal) actual⟩

/-- Certification retains both actual branches without acquiring installation authority. -/
def certified (bounded : N.val ≤ 64) :
    Dependent.Computation
      (Sigma (SuccessEvidence N pane law wind allowance input))
      (Sigma (RefusalEvidence N pane law wind allowance input)) :=
  DependentOutcome.certify (film.advance.evaluate input pane law wind allowance)
    (successEvidence N pane law wind allowance input bounded)
    (refusalEvidence N pane law wind allowance input bounded)

def erase
    (call : Dependent.Computation
      (Sigma (SuccessEvidence N pane law wind allowance input))
      (Sigma (RefusalEvidence N pane law wind allowance input))) :
    Dependent.Computation (film.advance.Advanced N) film.Refusal :=
  DependentOutcome.erase call

theorem certified_agrees (bounded : N.val ≤ 64) :
    Dependent.mapError (fun refusal => refusal.1)
      (certified N pane law wind allowance input bounded) =
      Dependent.certifyType (SuccessEvidence N pane law wind allowance input)
        (film.advance.evaluate input pane law wind allowance)
        (successEvidence N pane law wind allowance input bounded) := by
  exact DependentOutcome.certify_agrees _ _ _

theorem certified_erases (bounded : N.val ≤ 64) :
    erase N pane law wind allowance input
      (certified N pane law wind allowance input bounded) =
      film.advance.evaluate input pane law wind allowance := by
  exact DependentOutcome.certify_erases _ _ _

theorem certified_success (bounded : N.val ≤ 64) (value : film.advance.Advanced N)
    (actual : film.advance.evaluate input pane law wind allowance = ok (.Ok value)) :
    certified N pane law wind allowance input bounded = ok (.Ok ⟨value,
      successEvidence N pane law wind allowance input bounded value actual⟩) := by
  exact DependentOutcome.certify_success _ _ _ _ actual

theorem certified_refusal (bounded : N.val ≤ 64) (refusal : film.Refusal)
    (actual : film.advance.evaluate input pane law wind allowance = ok (.Err refusal)) :
    certified N pane law wind allowance input bounded = ok (.Err ⟨refusal,
      refusalEvidence N pane law wind allowance input bounded refusal actual⟩) := by
  exact DependentOutcome.certify_refusal _ _ _ _ actual

theorem erased_refusal_iff (bounded : N.val ≤ 64) (refusal : film.Refusal) :
    erase N pane law wind allowance input
      (certified N pane law wind allowance input bounded) = ok (.Err refusal) ↔
      film.advance.evaluate input pane law wind allowance = ok (.Err refusal) := by
  rw [certified_erases]

theorem SuccessEvidence.balance_and_work (value : film.advance.Advanced N)
    (evidence : SuccessEvidence N pane law wind allowance input value) :
    Advance.totalVolume input = Advance.totalVolume value.drops +
      value.runoff_nl.val + value.evaporated_nl.val ∧
    value.work.arrivals = 0#u32 ∧ value.work.merges = 0#u32 ∧
    value.work.pair_checks = 0#u32 ∧ value.work.moves.val ≤ min allowance.val N.val := by
  have properties := Advance.successful_properties evidence.specification
  exact ⟨properties.1, properties.2.1, properties.2.2.1,
    properties.2.2.2.1, properties.2.2.2.2.1⟩

theorem RefusalEvidence.reason_and_work (refusal : film.Refusal)
    (evidence : RefusalEvidence N pane law wind allowance input refusal) :
    refusal.reason = .Moves ∧ refusal.work.arrivals = 0#u32 ∧
    refusal.work.merges = 0#u32 ∧ refusal.work.pair_checks = 0#u32 ∧
    refusal.work.moves = allowance ∧ allowance.val < N.val := by
  have properties := Advance.refused_prefix_properties evidence.specification
  exact ⟨properties.1, properties.2.1, properties.2.2.1,
    properties.2.2.2.1, properties.2.2.2.2.1, properties.2.2.2.2.2.1⟩

end Navier.Verification.FilmAdvance

/-- info: 'Navier.Verification.FilmAdvance.successEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.successEvidence

/-- info: 'Navier.Verification.FilmAdvance.refusalEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.refusalEvidence

/-- info: 'Navier.Verification.FilmAdvance.certified_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.certified_agrees

/-- info: 'Navier.Verification.FilmAdvance.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.certified_erases

/-- info: 'Navier.Verification.FilmAdvance.certified_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.certified_success

/-- info: 'Navier.Verification.FilmAdvance.certified_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.certified_refusal

/-- info: 'Navier.Verification.FilmAdvance.erased_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.erased_refusal_iff

/-- info: 'Navier.Verification.FilmAdvance.SuccessEvidence.balance_and_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.SuccessEvidence.balance_and_work

/-- info: 'Navier.Verification.FilmAdvance.RefusalEvidence.reason_and_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmAdvance.RefusalEvidence.reason_and_work
