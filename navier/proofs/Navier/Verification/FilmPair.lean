import Navier.Film.Pair
import Navier.Verification.DependentOutcome

/-! Evidence attaches to the actual pair return, retaining the complete refusal work. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film

namespace Navier.Verification.FilmPair

open MinervaExtract.ResultModel

variable (left right : film.Drop) (radius : U16) (allowance : U32) (work : film.Work)

structure SuccessEvidence (value : Pair.Value) : Type where
  actual : film.pair.inspect left right radius allowance work = ok (.Ok value)
  specification : Pair.Successful left right radius allowance work value

structure RefusalEvidence (refusal : film.Refusal) : Type where
  actual : film.pair.inspect left right radius allowance work = ok (.Err refusal)
  specification : Pair.Refused left right radius allowance work refusal

def successEvidence (admitted : Pair.Admitted work allowance) (value : Pair.Value)
    (actual : film.pair.inspect left right radius allowance work = ok (.Ok value)) :
    SuccessEvidence left right radius allowance work value :=
  ⟨actual, Pair.inspect_returns left right radius allowance work admitted (.Ok value) actual⟩

def refusalEvidence (admitted : Pair.Admitted work allowance) (refusal : film.Refusal)
    (actual : film.pair.inspect left right radius allowance work = ok (.Err refusal)) :
    RefusalEvidence left right radius allowance work refusal :=
  ⟨actual, Pair.inspect_returns left right radius allowance work admitted (.Err refusal) actual⟩

/-- Both fibres retain their exact raw values; evidence is not a second runtime owner. -/
def certified (admitted : Pair.Admitted work allowance) :
    Dependent.Computation
      (Sigma (SuccessEvidence left right radius allowance work))
      (Sigma (RefusalEvidence left right radius allowance work)) :=
  DependentOutcome.certify (film.pair.inspect left right radius allowance work)
    (successEvidence left right radius allowance work admitted)
    (refusalEvidence left right radius allowance work admitted)

def erase
    (call : Dependent.Computation
      (Sigma (SuccessEvidence left right radius allowance work))
      (Sigma (RefusalEvidence left right radius allowance work))) :
    Dependent.Computation Pair.Value film.Refusal :=
  Dependent.mapError (fun refusal => refusal.1)
    (Dependent.chain call (fun value => ok (.Ok value.1)))

/-- Forgetting only refusal evidence gives Minerva's existing success certification. -/
theorem certified_agrees (admitted : Pair.Admitted work allowance) :
    Dependent.mapError (fun refusal => refusal.1)
      (certified left right radius allowance work admitted) =
      Dependent.certifyType (SuccessEvidence left right radius allowance work)
        (film.pair.inspect left right radius allowance work)
        (successEvidence left right radius allowance work admitted) := by
  exact DependentOutcome.certify_agrees _ _ _

theorem certified_erases (admitted : Pair.Admitted work allowance) :
    erase left right radius allowance work
      (certified left right radius allowance work admitted) =
      film.pair.inspect left right radius allowance work := by
  unfold erase
  rw [Dependent.mapError_chain, certified_agrees]
  exact Dependent.certifyType_erases _ _ _

theorem certified_success (admitted : Pair.Admitted work allowance) (value : Pair.Value)
    (actual : film.pair.inspect left right radius allowance work = ok (.Ok value)) :
    certified left right radius allowance work admitted = ok (.Ok ⟨value,
      successEvidence left right radius allowance work admitted value actual⟩) := by
  exact DependentOutcome.certify_success _ _ _ _ actual

theorem certified_refusal (admitted : Pair.Admitted work allowance) (refusal : film.Refusal)
    (actual : film.pair.inspect left right radius allowance work = ok (.Err refusal)) :
    certified left right radius allowance work admitted = ok (.Err ⟨refusal,
      refusalEvidence left right radius allowance work admitted refusal actual⟩) := by
  exact DependentOutcome.certify_refusal _ _ _ _ actual

theorem erased_refusal_iff (admitted : Pair.Admitted work allowance) (refusal : film.Refusal) :
    erase left right radius allowance work
      (certified left right radius allowance work admitted) = ok (.Err refusal) ↔
      film.pair.inspect left right radius allowance work = ok (.Err refusal) := by
  rw [certified_erases]

theorem SuccessEvidence.merge_semantics (admitted : Pair.Admitted work allowance)
    (value : Pair.Value) (evidence : SuccessEvidence left right radius allowance work value)
    (contact : Contact.touches left right radius) :
    Contact.meaning value.1 = Navier.Film.merge (Contact.meaning left) (Contact.meaning right) ∧
      value.2.1 = none ∧ Pair.WorkStep work value.2.2 1 :=
  Pair.success_merge_semantics left right radius allowance work admitted value evidence.actual contact

end Navier.Verification.FilmPair

/-- info: 'Navier.Verification.FilmPair.successEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.successEvidence

/-- info: 'Navier.Verification.FilmPair.refusalEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.refusalEvidence

/-- info: 'Navier.Verification.FilmPair.certified_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.certified_agrees

/-- info: 'Navier.Verification.FilmPair.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.certified_erases

/-- info: 'Navier.Verification.FilmPair.certified_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.certified_success

/-- info: 'Navier.Verification.FilmPair.certified_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.certified_refusal

/-- info: 'Navier.Verification.FilmPair.erased_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.erased_refusal_iff

/-- info: 'Navier.Verification.FilmPair.SuccessEvidence.merge_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.FilmPair.SuccessEvidence.merge_semantics
