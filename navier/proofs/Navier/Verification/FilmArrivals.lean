import Navier.Film.Arrivals
import Navier.Verification.DependentOutcome

/-! Evidence retains complete arrival arrays or the exact first refusal. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film

namespace Navier.Verification.FilmArrivals

open MinervaExtract.ResultModel

variable (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
  (tick : film.Tick) (allowance moves : U32) (input : Array (Option film.Drop) N)

structure SuccessEvidence (value : film.arrivals.Arrived N) : Type where
  actual : film.arrivals.evaluate input source seed tick allowance moves = ok (.Ok value)
  specification : Arrivals.Successful N source seed tick allowance moves input value

structure RefusalEvidence (refusal : film.Refusal) : Type where
  actual : film.arrivals.evaluate input source seed tick allowance moves = ok (.Err refusal)
  specification : Arrivals.Refused N source seed tick allowance moves input refusal

def successEvidence (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (value : film.arrivals.Arrived N)
    (actual : film.arrivals.evaluate input source seed tick allowance moves = ok (.Ok value)) :
    SuccessEvidence N source seed tick allowance moves input value :=
  ⟨actual, Arrivals.evaluate_returns N source seed tick allowance moves input bounded
    admitted (.Ok value) actual⟩

def refusalEvidence (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (refusal : film.Refusal)
    (actual : film.arrivals.evaluate input source seed tick allowance moves = ok (.Err refusal)) :
    RefusalEvidence N source seed tick allowance moves input refusal :=
  ⟨actual, Arrivals.evaluate_returns N source seed tick allowance moves input bounded
    admitted (.Err refusal) actual⟩

/-- Certification adds outcome evidence without acquiring installation authority. -/
def certified (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) :
    Dependent.Computation
      (Sigma (SuccessEvidence N source seed tick allowance moves input))
      (Sigma (RefusalEvidence N source seed tick allowance moves input)) :=
  DependentOutcome.certify (film.arrivals.evaluate input source seed tick allowance moves)
    (successEvidence N source seed tick allowance moves input bounded admitted)
    (refusalEvidence N source seed tick allowance moves input bounded admitted)

def erase
    (call : Dependent.Computation
      (Sigma (SuccessEvidence N source seed tick allowance moves input))
      (Sigma (RefusalEvidence N source seed tick allowance moves input))) :
    Dependent.Computation (film.arrivals.Arrived N) film.Refusal :=
  DependentOutcome.erase call

theorem certified_agrees (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) :
    Dependent.mapError (fun refusal => refusal.1)
      (certified N source seed tick allowance moves input bounded admitted) =
      Dependent.certifyType (SuccessEvidence N source seed tick allowance moves input)
        (film.arrivals.evaluate input source seed tick allowance moves)
        (successEvidence N source seed tick allowance moves input bounded admitted) := by
  exact DependentOutcome.certify_agrees _ _ _

theorem certified_erases (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) :
    erase N source seed tick allowance moves input
      (certified N source seed tick allowance moves input bounded admitted) =
      film.arrivals.evaluate input source seed tick allowance moves := by
  exact DependentOutcome.certify_erases _ _ _

theorem certified_success (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (value : film.arrivals.Arrived N)
    (actual : film.arrivals.evaluate input source seed tick allowance moves = ok (.Ok value)) :
    certified N source seed tick allowance moves input bounded admitted = ok (.Ok ⟨value,
      successEvidence N source seed tick allowance moves input bounded admitted value actual⟩) := by
  exact DependentOutcome.certify_success _ _ _ _ actual

theorem certified_refusal (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (refusal : film.Refusal)
    (actual : film.arrivals.evaluate input source seed tick allowance moves = ok (.Err refusal)) :
    certified N source seed tick allowance moves input bounded admitted = ok (.Err ⟨refusal,
      refusalEvidence N source seed tick allowance moves input bounded admitted refusal actual⟩) := by
  exact DependentOutcome.certify_refusal _ _ _ _ actual

theorem erased_refusal_iff (bounded : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (refusal : film.Refusal) :
    erase N source seed tick allowance moves input
      (certified N source seed tick allowance moves input bounded admitted) = ok (.Err refusal) ↔
      film.arrivals.evaluate input source seed tick allowance moves = ok (.Err refusal) := by
  rw [certified_erases]

theorem SuccessEvidence.balance_and_work (value : film.arrivals.Arrived N)
    (evidence : SuccessEvidence N source seed tick allowance moves input value) :
    Arrivals.totalVolume input + value.arrived_nl.val = Arrivals.totalVolume value.drops ∧
    value.work.moves = moves ∧ value.work.merges = 0#u32 ∧ value.work.pair_checks = 0#u32 ∧
    value.work.arrivals.val ≤ min allowance.val (min source.law.rain.attempts.val N.val) := by
  have properties := Arrivals.successful_properties evidence.specification
  exact ⟨properties.volume_balance, properties.moves, properties.merges, properties.pairs,
    properties.arrivals_le⟩

theorem RefusalEvidence.reason_and_work (refusal : film.Refusal)
    (evidence : RefusalEvidence N source seed tick allowance moves input refusal) :
    (refusal.reason = .Arrivals ∨ refusal.reason = .Capacity) ∧
    refusal.work.moves = moves ∧ refusal.work.merges = 0#u32 ∧ refusal.work.pair_checks = 0#u32 ∧
    refusal.work.arrivals.val ≤ min allowance.val source.law.rain.attempts.val := by
  have properties := Arrivals.refused_properties evidence.specification
  exact ⟨properties.reason, properties.moves, properties.merges, properties.pairs,
    properties.arrivals_le⟩

end Navier.Verification.FilmArrivals

/-- info: 'Navier.Verification.FilmArrivals.certified_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmArrivals.certified_agrees

/-- info: 'Navier.Verification.FilmArrivals.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmArrivals.certified_erases

/-- info: 'Navier.Verification.FilmArrivals.certified_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmArrivals.certified_success

/-- info: 'Navier.Verification.FilmArrivals.certified_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmArrivals.certified_refusal

/-- info: 'Navier.Verification.FilmArrivals.erased_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmArrivals.erased_refusal_iff

/-- info: 'Navier.Verification.FilmArrivals.SuccessEvidence.balance_and_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmArrivals.SuccessEvidence.balance_and_work

/-- info: 'Navier.Verification.FilmArrivals.RefusalEvidence.reason_and_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmArrivals.RefusalEvidence.reason_and_work
