import Navier.CompleteWork.Scalar
import Navier.CompleteWork.Meaning

/-! Exact source primitive equations used by the inline budget/accuracy tail.
The strict comparison is a work-budget comparison; it is not a physical
admission or a height/response accuracy decision. -/
namespace Navier.CompleteWork.BudgetLeaves

open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Kernel Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem signed_is_negative_encoded (value : ℤ) :
    free_surface.complete_work.arithmetic.Signed.is_negative (encodeSigned value)=
      ok (decide (value<0)) := by
  rfl

theorem signed_magnitude_encoded (value : ℤ) :
    free_surface.complete_work.arithmetic.Signed.impl.magnitude (encodeSigned value)=
      ok (encodeNat value.natAbs) := by
  rfl

theorem register_is_zero_encoded (value : ℕ)
    (small : value<Navier.FreeSurface.ResidualArithmetic.capacity) :
    reference.Register.is_zero (encodeNat value)=ok (decide (value=0)) := by
  obtain ⟨zero,called,correct⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.is_zero_spec (encodeNat value))
  rw [Arithmetic.register_is_zero_eq,called]
  change zero=true ↔ natValue (encodeNat value)=0 at correct
  rw [encodeNat_value value small] at correct
  have same : zero=decide (value=0) := by
    by_cases is_zero : value=0
    · simp only [is_zero,decide_true]
      exact correct.mpr is_zero
    · have false_zero : zero=false := by
        cases zero
        · rfl
        · exact False.elim (is_zero (correct.mp rfl))
      simp only [false_zero,is_zero,decide_false]
  rw [same]

theorem compare_encoded (left right : ℕ)
    (left_small : left<Navier.FreeSurface.ResidualArithmetic.capacity)
    (right_small : right<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.arithmetic.compare (encodeNat left) (encodeNat right)=
      ok (if left<right then Ordering.lt else if left=right then Ordering.eq else Ordering.gt) := by
  obtain ⟨order,called,correct⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.compare_spec (encodeNat left) (encodeNat right))
  rw [Arithmetic.compare_eq,called]
  change Navier.SourceProofs.Inventory.Ordered (natValue (encodeNat left))
    (natValue (encodeNat right)) order at correct
  rw [encodeNat_value left left_small,encodeNat_value right right_small] at correct
  cases order with
  | lt =>
    change left<right at correct
    simp only [if_pos correct]
  | eq =>
    change left=right at correct
    simp only [correct,lt_self_iff_false,if_false,eq_self,if_true]
  | gt =>
    change right<left at correct
    simp only [if_neg (by omega : ¬left<right),if_neg (by omega : ¬left=right)]

theorem canonical_denominator_positive (numerator denominator : ℕ) (positive : 0<denominator) :
    0<(if numerator=0 then 1 else denominator) := by
  split
  · decide
  · exact positive

theorem canonical_ratio (numerator denominator : ℕ) :
    (numerator:ℚ)/(if numerator=0 then (1:ℕ) else denominator:ℕ)=
      (numerator:ℚ)/(denominator:ℚ) := by
  by_cases zero : numerator=0 <;> simp [zero]

theorem ratio_lt_iff_cross (numerator denominator toleranceNum toleranceDen : ℕ)
    (positive : 0<denominator) (tolerance_positive : 0<toleranceDen) :
    (numerator:ℚ)/(if numerator=0 then (1:ℕ) else denominator:ℕ)<
      (toleranceNum:ℚ)/(toleranceDen:ℚ) ↔ numerator*toleranceDen<denominator*toleranceNum := by
  rw [canonical_ratio,Nat.mul_comm denominator toleranceNum]
  have denominator_positive : (0:ℚ)<denominator := by exact_mod_cast positive
  have tolerance_den_positive : (0:ℚ)<toleranceDen := by exact_mod_cast tolerance_positive
  rw [div_lt_div_iff₀ denominator_positive tolerance_den_positive]
  norm_cast

theorem equality_is_inconclusive (value : ℕ) :
    (if value<value then free_surface.complete_work.WorkAccuracy.BelowTolerance
      else .Inconclusive)=.Inconclusive := by
  simp only [lt_self_iff_false,if_false]

end
end Navier.CompleteWork.BudgetLeaves
