import Navier.PeriodicPatchTractionSource.SharedArithmetic
import Navier.PeriodicPatchTractionSource.Library
import Navier.PeriodicPatchTractionSource.Natural104

/-! Exact signed values of the production 104-limb operations. Capacity
refusals supply no result. Zero has one integer value for either stored sign. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Accumulation Navier.SourceProofs.Tolerance

namespace Navier.PeriodicPatchTractionSource.Register104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized Meaning)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192


theorem compare_abs_body_call (left right : Integer) (index : Usize) :
    Integer.compare_abs_loop.body left right index =
      reference.Register.compare_loop.body left.magnitude right.magnitude index := by
  unfold Integer.compare_abs_loop.body reference.Register.compare_loop.body
  by_cases zero : index = 0#usize
  · simp [zero]
  · have nonzero : (index != 0#usize) = true := by simp [zero]
    simp only [nonzero, ↓reduceIte]
    cases decremented : index - 1#usize with
    | fail error => simp
    | div => simp
    | ok previous =>
      simp only [bind_tc_ok, reference.Register.impl.limbs]
      cases first_call : Array.index_usize left.magnitude.limbs previous with
      | fail error => simp
      | div => simp
      | ok first =>
        cases second_call : Array.index_usize right.magnitude.limbs previous with
        | fail error => simp
        | div => simp
        | ok second =>
          have comparison : core.cmp.impls.OrdU64.cmp first second =
              if first < second then Ordering.lt else if first > second then Ordering.gt else Ordering.eq := by
            change compare first.val second.val = _
            rw [Nat.compare_eq_ite_lt]
            simp only [UScalar.lt_equiv]
          simp only [bind_tc_ok, lift, comparison]
          split_ifs <;> rfl

theorem compare_abs_call (left right : Integer) :
    Integer.compare_abs left right = reference.Register.compare left.magnitude right.magnitude := by
  have body := funext (compare_abs_body_call left right)
  unfold Integer.compare_abs Integer.compare_abs_loop reference.Register.compare reference.Register.compare_loop
  rw [body]
  unfold LIMBS
  rfl

theorem compare_abs_spec (left right : Integer) :
    Integer.compare_abs left right ⦃ output => Ordered (natDenote left.magnitude) (natDenote right.magnitude) output ⦄ := by
  rw [compare_abs_call, SharedArithmetic.compare_call]
  exact compare_spec left.magnitude right.magnitude

theorem difference_loop_call (left right : Integer) (words : Array U64 104#usize)
    (borrow : Bool) (index : Usize) :
    Integer.difference_loop left right words borrow index =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.subtract_loop
        left.magnitude right.magnitude words borrow index := by
  unfold Integer.difference_loop Integer.difference_loop.body LIMBS
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.subtract_loop
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.subtract_loop.body
  rfl

theorem negate_spec (value : Integer) :
    Integer.negate value ⦃ output => intDenote output = -intDenote value ∧ Normalized output ⦄ := by
  obtain ⟨zero, zero_call, correct⟩ := spec_imp_exists (Navier.SourceProofs.Arithmetic.is_zero_spec value.magnitude)
  cases negative : value.negative <;> cases zero <;>
    simp_all [Integer.negate, SharedArithmetic.clone_call,
      Navier.SourceProofs.Arithmetic.clone_spec, SharedArithmetic.zero_call,
      intDenote_eq, signed, Normalized]

theorem absolute_spec (value : Integer) :
    Integer.absolute value ⦃ output => intDenote output = |intDenote value| ∧
      output.negative = false ∧ output.magnitude = value.magnitude ⦄ := by
  simp only [Integer.absolute, SharedArithmetic.clone_call,
    Navier.SourceProofs.Arithmetic.clone_spec, bind_tc_ok, spec_ok]
  cases negative : value.negative <;> simp [intDenote_eq, signed, negative]

end Navier.PeriodicPatchTractionSource.Register104
