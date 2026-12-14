import Navier.Film.Coalescence
import Navier.Verification.DependentOutcome

/-! Evidence retains the complete phase result and the first charged refusal. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film

namespace Navier.Verification.FilmCoalescence

open MinervaExtract.ResultModel

variable {N : Usize} (input : Coalescence.Drops N) (radius : U16)
  (allowance arrivals moves : U32)

structure SuccessEvidence (value : Coalescence.Value N) : Type where
  actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Ok value)
  specification : Coalescence.Successful input radius allowance arrivals moves value

structure RefusalEvidence (refusal : film.Refusal) : Type where
  actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Err refusal)
  specification : Coalescence.Refused input radius allowance arrivals moves refusal

def successEvidence (bounded : N.val ≤ 64) (value : Coalescence.Value N)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Ok value)) :
    SuccessEvidence input radius allowance arrivals moves value :=
  ⟨actual, Coalescence.evaluate_returns input radius allowance arrivals moves bounded (.Ok value) actual⟩

def refusalEvidence (bounded : N.val ≤ 64) (refusal : film.Refusal)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Err refusal)) :
    RefusalEvidence input radius allowance arrivals moves refusal :=
  ⟨actual, Coalescence.evaluate_returns input radius allowance arrivals moves bounded (.Err refusal) actual⟩

/-- Certification adds evidence to the actual source return without installing state. -/
def certified (bounded : N.val ≤ 64) :
    Dependent.Computation
      (Sigma (SuccessEvidence input radius allowance arrivals moves))
      (Sigma (RefusalEvidence input radius allowance arrivals moves)) :=
  DependentOutcome.certify (film.coalescence.evaluate input radius allowance arrivals moves)
    (successEvidence input radius allowance arrivals moves bounded)
    (refusalEvidence input radius allowance arrivals moves bounded)

def erase
    (call : Dependent.Computation
      (Sigma (SuccessEvidence input radius allowance arrivals moves))
      (Sigma (RefusalEvidence input radius allowance arrivals moves))) :
    Dependent.Computation (Coalescence.Value N) film.Refusal :=
  DependentOutcome.erase call

theorem certified_agrees (bounded : N.val ≤ 64) :
    Dependent.mapError (fun refusal => refusal.1)
      (certified input radius allowance arrivals moves bounded) =
      Dependent.certifyType (SuccessEvidence input radius allowance arrivals moves)
        (film.coalescence.evaluate input radius allowance arrivals moves)
        (successEvidence input radius allowance arrivals moves bounded) := by
  exact DependentOutcome.certify_agrees _ _ _

theorem certified_erases (bounded : N.val ≤ 64) :
    erase input radius allowance arrivals moves
      (certified input radius allowance arrivals moves bounded) =
      film.coalescence.evaluate input radius allowance arrivals moves := by
  exact DependentOutcome.certify_erases _ _ _

theorem certified_success (bounded : N.val ≤ 64) (value : Coalescence.Value N)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Ok value)) :
    certified input radius allowance arrivals moves bounded = ok (.Ok ⟨value,
      successEvidence input radius allowance arrivals moves bounded value actual⟩) := by
  exact DependentOutcome.certify_success _ _ _ _ actual

theorem certified_refusal (bounded : N.val ≤ 64) (refusal : film.Refusal)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Err refusal)) :
    certified input radius allowance arrivals moves bounded = ok (.Err ⟨refusal,
      refusalEvidence input radius allowance arrivals moves bounded refusal actual⟩) := by
  exact DependentOutcome.certify_refusal _ _ _ _ actual

theorem erased_refusal_iff (bounded : N.val ≤ 64) (refusal : film.Refusal) :
    erase input radius allowance arrivals moves
      (certified input radius allowance arrivals moves bounded) = ok (.Err refusal) ↔
      film.coalescence.evaluate input radius allowance arrivals moves = ok (.Err refusal) := by
  rw [certified_erases]

theorem SuccessEvidence.properties (value : Coalescence.Value N)
    (evidence : SuccessEvidence input radius allowance arrivals moves value) :
    Coalescence.WorkBounds N allowance arrivals moves value.2 ∧
      Coalescence.totalVolume value.1 = Coalescence.totalVolume input ∧
      Coalescence.Refines input value.1 ∧ Coalescence.Separated value.1 radius :=
  Coalescence.successful_properties evidence.specification

theorem RefusalEvidence.work_bounds (refusal : film.Refusal)
    (evidence : RefusalEvidence input radius allowance arrivals moves refusal) :
    Coalescence.WorkBounds N allowance arrivals moves refusal.work :=
  Coalescence.refusal_work_bounds evidence.specification

end Navier.Verification.FilmCoalescence

/-- info: 'Navier.Verification.FilmCoalescence.successEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.successEvidence

/-- info: 'Navier.Verification.FilmCoalescence.refusalEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.refusalEvidence

/-- info: 'Navier.Verification.FilmCoalescence.certified_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.certified_agrees

/-- info: 'Navier.Verification.FilmCoalescence.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.certified_erases

/-- info: 'Navier.Verification.FilmCoalescence.certified_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.certified_success

/-- info: 'Navier.Verification.FilmCoalescence.certified_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.certified_refusal

/-- info: 'Navier.Verification.FilmCoalescence.erased_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.erased_refusal_iff

/-- info: 'Navier.Verification.FilmCoalescence.SuccessEvidence.properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.SuccessEvidence.properties

/-- info: 'Navier.Verification.FilmCoalescence.RefusalEvidence.work_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmCoalescence.RefusalEvidence.work_bounds
