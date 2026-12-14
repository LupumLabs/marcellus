import Navier.PeriodicPatchTractionSource.Signed104

/-! Signed weights and numeric comparisons. Ordering is weak at differently
signed zero magnitudes; extrema need only these non-strict numeric bounds. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Order104

open SharedArithmetic (natDenote intDenote intDenote_eq signed)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem signed_abs_word (word : I64) :
    (if word < 0#i64 then -(word.val.natAbs : ℤ) else word.val.natAbs) = word.val := by
  by_cases negative : word < 0#i64
  · rw [if_pos negative,Int.ofNat_natAbs_of_nonpos (by scalar_tac),neg_neg]
  · rw [if_neg negative,Int.ofNat_natAbs_of_nonneg (by scalar_tac)]

theorem signed_weight_successful (input output : Integer) (word : I64)
    (actual : Integer.signed_weight input word = ok (.Ok output)) :
    intDenote output = intDenote input * word.val := by
  unfold Integer.signed_weight at actual
  obtain ⟨magnitude,called,rest⟩ := SharedArithmetic.bind_success _ _ _ actual
  have magnitude_value := Library.unsigned_abs_successful word magnitude called
  have product := Signed104.multiply_successful input output magnitude (decide (word < 0#i64)) rest
  simpa only [magnitude_value,decide_eq_true_eq,signed_abs_word] using product.1

def WeakOrdered (left right : ℤ) : Ordering → Prop
  | .lt => left ≤ right
  | .eq => left = right
  | .gt => right ≤ left

def reversed : Ordering → Ordering
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

theorem signed_order (first second : Nat) (negative : Bool) (order : Ordering)
    (ordered : Ordered first second order) :
    WeakOrdered (signed negative first) (signed negative second)
      (if negative then reversed order else order) := by
  cases negative <;> cases order <;> simp_all [WeakOrdered,Ordered,signed,reversed]
  all_goals omega

theorem compare_spec (left right : Integer) : Integer.compare left right ⦃ order =>
    WeakOrdered (intDenote left) (intDenote right) order ⦄ := by
  unfold Integer.compare
  by_cases same : left.negative = right.negative
  · have flag : (left.negative != right.negative) = false := by simp [same]
    rw [flag,if_neg Bool.false_ne_true]
    obtain ⟨order,called,ordered⟩ := spec_imp_exists (Register104.compare_abs_spec left right)
    rw [called,bind_tc_ok]
    have numeric := signed_order (natDenote left.magnitude) (natDenote right.magnitude)
      left.negative order ordered
    rw [intDenote_eq,intDenote_eq,←same]
    cases negative : left.negative with
    | false => simpa only [negative,Bool.false_eq_true,↓reduceIte,spec_ok] using numeric
    | true =>
      cases order <;> simpa only [negative,↓reduceIte,
        core.cmp.Ordering.reverse,reversed,spec_ok] using numeric
  · have flag : (left.negative != right.negative) = true := by simp [same]
    rw [if_pos flag]
    cases first : left.negative <;> cases second : right.negative <;>
      simp_all [spec_ok,intDenote_eq,signed,WeakOrdered]

theorem absolute_value (input : Integer) :
    |intDenote input| = (natDenote input.magnitude : ℤ) := by
  rw [intDenote_eq]
  cases input.negative <;> simp [signed]

end Navier.PeriodicPatchTractionSource.Order104
