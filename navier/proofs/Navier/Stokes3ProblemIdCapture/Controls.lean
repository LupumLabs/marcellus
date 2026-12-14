import Navier.Stokes3ProblemIdCapture.Guard

namespace Navier.Stokes3ProblemIdCapture

open Aeneas Aeneas.Std Result
open Navier.Stokes3OriginalPhasesCapture (ProblemCode problemIdBytes)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalProblem3)

set_option autoImplicit false

/-- The native signed frequency and signed rational use distinct encodings. -/
theorem native_negative_words : fixedBytes 4 ((-1)#i32).bv.toNat = [255, 255, 255, 255] ∧
    (exactRationalCode ⟨(-3)#i128, 10#i128⟩).bytes = [1, 0, 1, 3, 0, 1, 10] := by
  decide +kernel

theorem canonical_zero_bytes : (exactRationalCode ⟨0#i128, 1#i128⟩).bytes = [0, 0, 0, 0, 1, 1] := by
  decide +kernel

private theorem last_real (problem : TerminalProblem3) (field : problem.field = .Real) :
    (encodedProblem problem).bytes.getLast? = some 2 := by
  simp only [ProblemCode.bytes, encodedProblem, List.getLast?_append, field]
  rfl

private theorem last_complex (problem : TerminalProblem3) (field : problem.field = .Complex) :
    (encodedProblem problem).bytes.getLast? = some 1 := by
  simp only [ProblemCode.bytes, encodedProblem, List.getLast?_append, field]
  rfl

/-- The modeled archive guard rejects a final field-class byte change even
when all phases match and the surface owner has no result. -/
theorem guard_refuses_field_suffix (problem primary : TerminalProblem3)
    (complex : problem.field = .Complex) (real : primary.field = .Real)
    (pWritten : NativeIdWritten problem) (qWritten : NativeIdWritten primary) :
    archiveOwnerGuard problem (ok (.Ok primary)) .div = ok (.Err .ProblemMismatch) := by
  have different : problemIdBytes problem ≠ problemIdBytes primary := by
    rw [pWritten, qWritten]
    intro equal
    have last := congrArg List.getLast? equal
    rw [last_complex problem complex, last_real primary real] at last
    exact (by decide : (some 1 : Option ℕ) ≠ some 2) last
  have wrote := id_compare_exact problem.id primary.id (written_id_length problem pWritten).1
    (written_id_length primary qWritten).1
  change idCompare problem.id primary.id = ok (decide (problemIdBytes problem = problemIdBytes primary)) at wrote
  rw [decide_eq_false_iff_not.mpr different] at wrote
  exact guard_short_circuits_wrong_primary _ _ _ wrote

end Navier.Stokes3ProblemIdCapture

/-- info: 'Navier.Stokes3ProblemIdCapture.guard_refuses_field_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdCapture.guard_refuses_field_suffix
