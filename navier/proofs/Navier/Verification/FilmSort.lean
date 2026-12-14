import Navier.Film.Sort
import ResultModel.Dependent

/-! Sorting evidence preserves the complete raw result without installation authority. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film MinervaExtract.ResultModel

namespace Navier.Verification.FilmSort

variable (N : Usize) (input : Sort.Drops N)

structure SuccessEvidence (output : Sort.Drops N) : Type where
  actual : film.sort input = ok output
  specification : Sort.Canonical input output

/-- The native sort has no business refusal branch. -/
def ordinary : Dependent.Computation (Sort.Drops N) Empty := do
  let output ← film.sort input
  ok (.Ok output)

private def unwrap {A : Type} (call : Dependent.Computation A Empty) : Result A :=
  match call with
  | .ok (.Ok value) => .ok value
  | .ok (.Err impossible) => nomatch impossible
  | .fail error => .fail error
  | .div => .div

theorem ordinary_success_iff (output : Sort.Drops N) :
    ordinary N input = ok (.Ok output) ↔ film.sort input = ok output := by
  cases actual : film.sort input <;> simp [ordinary, actual]

theorem ordinary_erases : unwrap (ordinary N input) = film.sort input := by
  cases actual : film.sort input <;> simp [ordinary, unwrap, actual]

def successEvidence (bounded : N.val ≤ 64) (output : Sort.Drops N)
    (returned : ordinary N input = ok (.Ok output)) : SuccessEvidence N input output :=
  let actual := (ordinary_success_iff N input output).mp returned
  ⟨actual, Sort.sort_returns input bounded output actual⟩

def certified (bounded : N.val ≤ 64) :
    Dependent.Computation (Sigma (SuccessEvidence N input)) Empty :=
  Dependent.certifyType (SuccessEvidence N input) (ordinary N input)
    (successEvidence N input bounded)

def erase (call : Dependent.Computation (Sigma (SuccessEvidence N input)) Empty) :
    Result (Sort.Drops N) :=
  unwrap (Dependent.chain call (fun output => ok (.Ok output.1)))

theorem certified_erases (bounded : N.val ≤ 64) :
    erase N input (certified N input bounded) = film.sort input := by
  unfold erase certified
  rw [Dependent.certifyType_erases]
  exact ordinary_erases N input

theorem certified_success (bounded : N.val ≤ 64) (output : Sort.Drops N)
    (actual : film.sort input = ok output) :
    certified N input bounded = ok (.Ok ⟨output,
      successEvidence N input bounded output
        ((ordinary_success_iff N input output).mpr actual)⟩) := by
  exact Dependent.certifyType_of_return _ _ _ output
    ((ordinary_success_iff N input output).mpr actual)

theorem erased_return_iff (bounded : N.val ≤ 64) (output : Sort.Drops N) :
    erase N input (certified N input bounded) = ok output ↔ Sort.Canonical input output := by
  rw [certified_erases]
  exact Sort.sort_return_iff input bounded output

theorem erased_no_failure (bounded : N.val ≤ 64) (error : Error) :
    erase N input (certified N input bounded) ≠ fail error := by
  rw [certified_erases, Sort.sort_eq_model input bounded]
  simp

theorem erased_no_divergence (bounded : N.val ≤ 64) :
    erase N input (certified N input bounded) ≠ div := by
  rw [certified_erases, Sort.sort_eq_model input bounded]
  simp

theorem SuccessEvidence.permutation_and_order {N : Usize} {input output : Sort.Drops N}
    (evidence : SuccessEvidence N input output) :
    output.val.Perm input.val ∧ output.val.Pairwise Sort.SlotLE :=
  ⟨evidence.specification.2, evidence.specification.1⟩

end Navier.Verification.FilmSort

/-- info: 'Navier.Verification.FilmSort.ordinary_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.ordinary_success_iff
/-- info: 'Navier.Verification.FilmSort.ordinary_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.ordinary_erases
/-- info: 'Navier.Verification.FilmSort.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.certified_erases
/-- info: 'Navier.Verification.FilmSort.certified_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.certified_success
/-- info: 'Navier.Verification.FilmSort.erased_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.erased_return_iff
/-- info: 'Navier.Verification.FilmSort.erased_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.erased_no_failure
/-- info: 'Navier.Verification.FilmSort.erased_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.erased_no_divergence
/-- info: 'Navier.Verification.FilmSort.SuccessEvidence.permutation_and_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.Verification.FilmSort.SuccessEvidence.permutation_and_order
