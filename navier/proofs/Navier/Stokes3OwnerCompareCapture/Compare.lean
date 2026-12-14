import Navier.Stokes3OwnerCompareCapture.Funs
import Navier.Stokes3ProblemIdCapture.Guard

/-! The unchanged emitted byte-slice reads and comparison of the same problem IDs. -/

namespace Navier.Stokes3OwnerCompareCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3OwnerCompareCapture (checked_problem_id_eq checked_problem_id_ne)
open NavierStokes3OwnerCompareCapture.cartesian.stokes3.certificate.identity (ProblemId)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalProblem3)
open Navier.Stokes3OriginalPhasesCapture (problemIdBytes)
open Navier.Stokes3ProblemIdCapture (idCompare idView id_view_success id_compare_exact id_compare_true)
open Navier.FreeSurfaceResponseDetailBoundSource.Context (scalar_u8_ne)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false

theorem native_id_view (id : ProblemId) : ProblemId.as_bytes id = idView id := rfl

theorem native_id_view_success (id : ProblemId) {read : Slice U8}
    (actual : ProblemId.as_bytes id = ok read) :
    id.len.val ≤ id.bytes.val.length ∧ read.val = id.bytes.val.take id.len.val :=
  id_view_success id ((native_id_view id).symm.trans actual)

private theorem byte_slice_eq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  obtain ⟨returned, called, reflects⟩ := spec_imp_exists
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b scalar_u8_ne)
  have word : returned = decide (a.val = b.val) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, Slice.eq_iff] using reflects
  exact word ▸ called

/-- The actual `ProblemId::eq` compares the complete retained byte slices. -/
theorem native_id_eq (left right : ProblemId) :
    checked_problem_id_eq left right = idCompare left right := by
  simp only [checked_problem_id_eq, ProblemId.Insts.CoreCmpPartialEqProblemId.eq, native_id_view, byte_slice_eq, idCompare]

/-- The native guard uses `!=` on shared references. It transports the same
concrete equality instance and retains errors from the same two slice reads. -/
theorem native_id_ne (left right : ProblemId) :
    checked_problem_id_ne left right = (do let same ← idCompare left right; ok (!same)) := by
  have throughEq : checked_problem_id_ne left right =
      (do let same ← checked_problem_id_eq left right; ok (¬ same)) := rfl
  rw [throughEq, native_id_eq]
  congr 1
  funext same
  cases same <;> rfl

theorem native_id_eq_exact (left right : ProblemId)
    (leftFit : left.len.val ≤ left.bytes.val.length) (rightFit : right.len.val ≤ right.bytes.val.length) :
    checked_problem_id_eq left right =
      ok (decide (Navier.Stokes3ProblemIdCapture.idValues left = Navier.Stokes3ProblemIdCapture.idValues right)) :=
  (native_id_eq left right).trans (id_compare_exact left right leftFit rightFit)

theorem native_owner_ne_false (problem primary : TerminalProblem3)
    (actual : checked_problem_id_ne problem.id primary.id = ok false) :
    problemIdBytes problem = problemIdBytes primary := by
  rw [native_id_ne] at actual
  obtain ⟨same, called, returned⟩ := bind_success (idCompare problem.id primary.id) _ _ actual
  cases same
  · cases returned
  · exact id_compare_true problem.id primary.id called

end Navier.Stokes3OwnerCompareCapture

/-- info: 'Navier.Stokes3OwnerCompareCapture.native_id_view_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OwnerCompareCapture.native_id_view_success

/-- info: 'Navier.Stokes3OwnerCompareCapture.native_id_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OwnerCompareCapture.native_id_eq

/-- info: 'Navier.Stokes3OwnerCompareCapture.native_owner_ne_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OwnerCompareCapture.native_owner_ne_false
