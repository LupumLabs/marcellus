import Navier.PeriodicPatchTractionSource.SameAdd104

/-! Successful signed operations of the emitted fixed-capacity implementation.
The checked unsigned loops supply equations; an arithmetic refusal supplies no
signed result and no fit premise is assumed from the caller. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Signed104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem signed_difference_sum (left right : Nat) (negative other : Bool)
    (different : negative ≠ other) (within : right ≤ left) :
    signed negative (left - right) = signed negative left + signed other right := by
  have cast_sub := Int.ofNat_sub within
  cases negative <;> cases other <;> simp_all [signed] <;> omega

theorem add_successful (left right output : Integer)
    (actual : Integer.add left right = ok (.Ok output)) :
    intDenote output = intDenote left + intDenote right := by
  unfold Integer.add at actual
  by_cases same : left.negative = right.negative
  · exact add_same_successful left right output same actual
  · rw [if_neg same] at actual
    obtain ⟨order,called,ordered⟩ := spec_imp_exists (Register104.compare_abs_spec left right)
    rw [called,bind_tc_ok] at actual
    cases order with
    | lt =>
      change Integer.difference right left right.negative = ok (.Ok output) at actual
      have arithmetic := difference_successful right left output right.negative actual
      have within : natDenote left.magnitude ≤ natDenote right.magnitude := by
        change natDenote left.magnitude < natDenote right.magnitude at ordered
        omega
      rw [arithmetic.1,signed_difference_sum _ _ _ _ (Ne.symm same) within]
      rw [intDenote_eq,intDenote_eq,add_comm]
    | eq =>
      change Integer.difference left right left.negative = ok (.Ok output) at actual
      have arithmetic := difference_successful left right output left.negative actual
      have within : natDenote right.magnitude ≤ natDenote left.magnitude := by
        change natDenote left.magnitude = natDenote right.magnitude at ordered
        omega
      rw [arithmetic.1,signed_difference_sum _ _ _ _ same within]
      rw [intDenote_eq,intDenote_eq]
    | gt =>
      change Integer.difference left right left.negative = ok (.Ok output) at actual
      have arithmetic := difference_successful left right output left.negative actual
      have within : natDenote right.magnitude ≤ natDenote left.magnitude := by
        change natDenote right.magnitude < natDenote left.magnitude at ordered
        omega
      rw [arithmetic.1,signed_difference_sum _ _ _ _ same within]
      rw [intDenote_eq,intDenote_eq]

theorem subtract_successful (left right output : Integer)
    (actual : Integer.subtract left right = ok (.Ok output)) :
    intDenote output = intDenote left - intDenote right := by
  obtain ⟨negated,called,equation,_⟩ := spec_imp_exists (Register104.negate_spec right)
  unfold Integer.subtract at actual
  rw [called,bind_tc_ok] at actual
  simpa only [equation,sub_eq_add_neg] using add_successful left negated output actual


end Navier.PeriodicPatchTractionSource.Signed104
