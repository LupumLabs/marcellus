import Navier.PoloidalCompleteWork.TensorArrays

/-! Exact primitives and scalar interpretation of the captured budget tail.
Accuracy is strict: equal raw work budgets remain inconclusive. -/
namespace Navier.PoloidalCompleteWork.BudgetLeaves
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem compare_spec (left right : Natural) :
    free_surface.complete_work.arithmetic.compare left right ⦃ order =>
      Navier.SourceProofs.Inventory.Ordered (natValue left) (natValue right) order ⦄ := by
  rw [Arithmetic.compare_eq]
  exact Navier.FreeSurface.ResidualArithmetic.compare_spec left right

theorem compare_accuracy_spec (left right : Natural) :
    (do
      let order ← free_surface.complete_work.arithmetic.compare left right
      let below ← match order with
        | .lt => ok true
        | .eq => ok false
        | .gt => ok false
      if below then ok free_surface.complete_work.WorkAccuracy.BelowTolerance
      else ok free_surface.complete_work.WorkAccuracy.Inconclusive) ⦃ accuracy =>
      accuracy=if natValue left < natValue right then .BelowTolerance else .Inconclusive ⦄ := by
  obtain ⟨order,called,meaning⟩ := spec_imp_exists (compare_spec left right)
  rw [called,bind_tc_ok]
  cases order with
  | lt =>
    change natValue left < natValue right at meaning
    simp only [bind_tc_ok,if_true,spec_ok,if_pos meaning]
  | eq =>
    change natValue left=natValue right at meaning
    simp only [bind_tc_ok,Bool.false_eq_true,if_false,spec_ok,meaning,lt_self_iff_false]
  | gt =>
    change natValue right < natValue left at meaning
    simp only [bind_tc_ok,Bool.false_eq_true,if_false,spec_ok,if_neg (by omega : ¬natValue left < natValue right)]

def denominatorValue (numerator denominator : Natural) : ℕ :=
  if natValue numerator=0 then 1 else natValue denominator

theorem denominator_spec (numerator denominator : Natural) :
    (do
      let zero ← reference.Register.is_zero numerator
      if zero then free_surface.complete_work.poloidal.natural 1#u64 else ok denominator) ⦃ out =>
      natValue out=denominatorValue numerator denominator ⦄ := by
  obtain ⟨zero,called,meaning⟩ := spec_imp_exists (Kernel.is_zero_spec numerator)
  rw [called,bind_tc_ok]
  cases zero with
  | true =>
    have is_zero := meaning.mp rfl
    simpa [denominatorValue,is_zero] using Kernel.natural_spec 1#u64
  | false =>
    have nonzero : natValue numerator≠0 := fun h => Bool.false_ne_true (meaning.mpr h)
    simp only [Bool.false_eq_true,if_false,spec_ok,denominatorValue,if_neg nonzero]

theorem canonical_ratio (numerator denominator : Natural) :
    (natValue numerator:ℝ)/(denominatorValue numerator denominator:ℝ)=
      (natValue numerator:ℝ)/(natValue denominator:ℝ) := by
  by_cases zero : natValue numerator=0 <;> simp [denominatorValue,zero]

theorem denominator_positive (numerator denominator : Natural) (positive : 0 < natValue denominator) :
    0 < denominatorValue numerator denominator := by
  unfold denominatorValue
  split
  · decide
  · exact positive

theorem ratio_lt_iff_cross (numerator denominator : Natural) (tolerance : free_surface.complete_work.RawRatio)
    (positive : 0 < natValue denominator) (tolerance_positive : 0 < tolerance.denominator.val) :
    (natValue numerator:ℝ)/(denominatorValue numerator denominator:ℝ) < ratioValue tolerance ↔
      natValue numerator*tolerance.denominator.val < natValue denominator*tolerance.numerator.val := by
  rw [canonical_ratio]
  unfold ratioValue
  rw [div_lt_div_iff₀ (by exact_mod_cast positive) (by exact_mod_cast tolerance_positive)]
  rw [mul_comm (tolerance.numerator.val:ℝ) (natValue denominator:ℝ)]
  norm_cast

theorem equality_is_inconclusive (value : ℕ) :
    (if value < value then free_surface.complete_work.WorkAccuracy.BelowTolerance else .Inconclusive)=.Inconclusive := by
  simp only [lt_self_iff_false,if_false]

theorem nonnegative_magnitude (a : Signed) (not_negative : a.negative=false) :
    (natValue a.magnitude:ℤ)=signedValue a := by
  change (natValue a.magnitude:ℤ)=(if a.negative then -(natValue a.magnitude:ℤ) else (natValue a.magnitude:ℤ))
  simp only [not_negative,Bool.false_eq_true,if_false]

end
end Navier.PoloidalCompleteWork.BudgetLeaves
