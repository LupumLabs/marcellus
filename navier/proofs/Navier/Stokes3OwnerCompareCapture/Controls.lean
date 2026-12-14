import Navier.Stokes3OwnerCompareCapture.Guard

namespace Navier.Stokes3OwnerCompareCapture

open Aeneas Aeneas.Std Result
open NavierStokes3OwnerCompareCapture (checked_problem_id_eq checked_problem_id_ne)
open NavierStokes3OwnerCompareCapture.cartesian.stokes3.certificate.identity (ProblemId)
open Navier.Stokes3ProblemIdCapture (idValues idCompare id_compare_exact)

set_option autoImplicit false
set_option maxRecDepth 8192

private def zeroBuffer : Array U8 1024#usize := Array.repeat 1024#usize 0#u8
private def single : ProblemId := ⟨zeroBuffer, 1#usize⟩
private def padded : ProblemId := ⟨zeroBuffer.set 5#usize 9#u8, 1#usize⟩
private def double : ProblemId := ⟨zeroBuffer, 2#usize⟩

/-- A byte outside the native slice does not affect the emitted comparison. -/
theorem native_padding_ignored : checked_problem_id_eq single padded = ok true := by
  rw [native_id_eq_exact _ _ (by decide) (by decide)]
  have equal : idValues single = idValues padded := by decide +kernel
  simp only [equal, decide_true]

/-- Equal leading bytes with different stored lengths are distinct identities. -/
theorem native_length_is_part_of_identity : checked_problem_id_ne single double = ok true := by
  rw [native_id_ne]
  have called : idCompare single double = ok false := by
    rw [id_compare_exact _ _ (by decide) (by decide)]
    have unequal : idValues single ≠ idValues double := by decide +kernel
    rw [decide_eq_false_iff_not.mpr unequal]
  rw [called]
  rfl

end Navier.Stokes3OwnerCompareCapture

/-- info: 'Navier.Stokes3OwnerCompareCapture.native_length_is_part_of_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OwnerCompareCapture.native_length_is_part_of_identity
