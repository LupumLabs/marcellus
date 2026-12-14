import Navier.Rhs.Boundary
import Navier.Arithmetic.FiniteDecoding

/-! RHS admission follows the shared finite stored-word decoder. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.FiniteDecoding

namespace Navier.SourceProofs.RhsAudit

theorem finite_admitted (word : Std.U64) (component : reference.rhs.Component)
    (finite : Word.exponent word < 2047) :
    ∃ decoded, reference.rhs.finite word component = ok (.Ok decoded) ∧
      FiniteDecoded word decoded := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases result with
  | none => omega
  | some decoded =>
    exact ⟨decoded, by simp only [reference.rhs.finite, called, bind_tc_ok], specification⟩

theorem finite_refused (word : Std.U64) (component : reference.rhs.Component)
    (nonfinite : Word.exponent word = 2047) :
    reference.rhs.finite word component = ok (.Err (.Nonfinite component)) := by
  simp only [reference.rhs.finite, finite_nonfinite word nonfinite, bind_tc_ok]

end Navier.SourceProofs.RhsAudit

/-- info: 'Navier.SourceProofs.RhsAudit.finite_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.finite_admitted

/-- info: 'Navier.SourceProofs.RhsAudit.finite_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.finite_refused
