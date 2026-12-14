import Navier.Arithmetic.Subtract
import Navier.Release.AuditArithmetic
import Navier.Release.AuditAddition
import Mathlib.Data.Int.NatAbs

/-! Signed field differences and absolute support residuals follow actual calls. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def DifferenceDenotes (source candidate : Nat) : Difference → Prop
  | .Increase amount => source ≤ candidate ∧ denote amount + source = candidate
  | .Decrease amount => candidate < source ∧ denote amount + candidate = source

def signedValue : Difference → Int
  | .Increase amount => denote amount
  | .Decrease amount => -(denote amount : Int)

def magnitudeRegister : Difference → reference.Register 33#usize
  | .Increase amount => amount
  | .Decrease amount => amount

theorem magnitude_call (delta : Difference) :
    Difference.magnitude delta = ok (magnitudeRegister delta) := by
  cases delta <;> rfl

theorem magnitude_signed (delta : Difference) :
    denote (magnitudeRegister delta) = (signedValue delta).natAbs := by
  cases delta with
  | Increase amount =>
    change denote amount = (denote amount : Int).natAbs
    exact (Int.natAbs_natCast (denote amount)).symm
  | Decrease amount =>
    change denote amount = (-(denote amount : Int)).natAbs
    rw [Int.natAbs_neg]
    exact (Int.natAbs_natCast (denote amount)).symm

theorem difference_spec (source_word candidate_word : Std.U64)
    (source candidate : binary64.Nonnegative)
    (source_actual : binary64.Nonnegative.from_bits source_word = ok (.Ok source))
    (candidate_actual : binary64.Nonnegative.from_bits candidate_word = ok (.Ok candidate)) :
    difference source candidate ⦃ returned =>
      DifferenceDenotes (Word.magnitude source_word) (Word.magnitude candidate_word) returned ⦄ := by
  obtain ⟨left, left_call, left_value⟩ := spec_imp_exists (register_spec source_word source source_actual)
  obtain ⟨right, right_call, right_value⟩ := spec_imp_exists
    (register_spec candidate_word candidate candidate_actual)
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (Arithmetic.compare_spec right left)
  change Ordered (denote right) (denote left) order at ordered
  unfold difference
  rw [left_call, bind_tc_ok, right_call, bind_tc_ok, compared, bind_tc_ok]
  cases order with
  | lt =>
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact left right (Nat.le_of_lt ordered))
    simp only [bind_tc_ok, ↓reduceIte, subtracted, spec_ok, DifferenceDenotes]
    exact ⟨by simpa [left_value, right_value, Ordered] using ordered,
      by simpa [left_value, right_value] using arithmetic⟩
  | eq =>
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact right left (by simp only [Ordered] at ordered; omega))
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, spec_ok, DifferenceDenotes]
    exact ⟨by simp only [Ordered] at ordered; omega,
      by simpa [left_value, right_value] using arithmetic⟩
  | gt =>
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact right left (Nat.le_of_lt ordered))
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, spec_ok, DifferenceDenotes]
    exact ⟨by simp only [Ordered] at ordered; omega,
      by simpa [left_value, right_value] using arithmetic⟩

theorem difference_signed (source candidate : Nat) (delta : Difference)
    (actual : DifferenceDenotes source candidate delta) :
    signedValue delta = (candidate : Int) - source := by
  cases delta <;> simp only [DifferenceDenotes, signedValue] at * <;> omega

theorem difference_magnitude (delta : Difference) :
    Difference.magnitude delta ⦃ returned => denote returned = (signedValue delta).natAbs ⦄ := by
  rw [magnitude_call]
  exact magnitude_signed delta

theorem difference_bound (source candidate bound : Nat) (delta : Difference)
    (actual : DifferenceDenotes source candidate delta)
    (source_bound : source ≤ bound) (candidate_bound : candidate ≤ bound) :
    (signedValue delta).natAbs ≤ bound := by
  rw [difference_signed source candidate delta actual]
  by_cases ordered : source ≤ candidate
  · rw [Int.natAbs_natCast_sub_natCast_of_ge ordered]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega

theorem support_products_fit (amount weight : reference.Register 33#usize)
    (length_word stock_word : Std.U64) (length stock : binary64.Nonnegative)
    (length_actual : binary64.Nonnegative.from_bits length_word = ok (.Ok length))
    (stock_actual : binary64.Nonnegative.from_bits stock_word = ok (.Ok stock)) :
    denote amount * Word.magnitude length_word + denote weight * Word.magnitude stock_word <
      radix ^ 66 := by
  obtain ⟨_, length_value, length_small, length_shift⟩ := decoded_return length_word length length_actual
  obtain ⟨_, stock_value, stock_small, stock_shift⟩ := decoded_return stock_word stock stock_actual
  have actual_bound := product_bound amount length length_small length_shift
  have ideal_bound := product_bound weight stock stock_small stock_shift
  rw [Nat.mul_assoc, length_value] at actual_bound
  rw [Nat.mul_assoc, stock_value] at ideal_bound
  calc
    _ < 2 ^ 4210 + 2 ^ 4210 := Nat.add_lt_add actual_bound ideal_bound
    _ = 2 ^ 4211 := by rw [show 4211 = 4210 + 1 from rfl, pow_succ]; omega
    _ ≤ radix ^ 66 := by
      change 2 ^ 4211 ≤ (2 ^ 64) ^ 66
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)

theorem support_error_spec (delta : Difference) (weight : reference.Register 33#usize)
    (length_word stock_word : Std.U64) (length stock : binary64.Nonnegative)
    (length_actual : binary64.Nonnegative.from_bits length_word = ok (.Ok length))
    (stock_actual : binary64.Nonnegative.from_bits stock_word = ok (.Ok stock)) :
    support_error delta weight length stock ⦃ returned => ∃ result, returned = .Ok result ∧
      denote result = ((Word.magnitude length_word : Int) * signedValue delta -
        (Word.magnitude stock_word : Int) * denote weight).natAbs ⦄ := by
  obtain ⟨amount, magnitude_call, magnitude_value⟩ := spec_imp_exists (difference_magnitude delta)
  obtain ⟨actual, actual_call, actual_value⟩ := spec_imp_exists
    (product_spec amount length_word length length_actual)
  obtain ⟨ideal, ideal_call, ideal_value⟩ := spec_imp_exists
    (product_spec weight stock_word stock stock_actual)
  have fits : denote actual + denote ideal < radix ^ (66#usize).val := by
    rw [actual_value, ideal_value]
    exact support_products_fit amount weight length_word stock_word length stock length_actual stock_actual
  unfold support_error
  rw [magnitude_call, bind_tc_ok, actual_call, bind_tc_ok, ideal_call, bind_tc_ok]
  cases delta with
  | Increase magnitude =>
    have same : amount = magnitude := by simpa only [Difference.magnitude, Result.ok.injEq] using magnitude_call.symm
    subst amount
    have target : ((Word.magnitude length_word : Int) * signedValue (.Increase magnitude) -
        (Word.magnitude stock_word : Int) * denote weight).natAbs =
        ((denote actual : Int) - denote ideal).natAbs := by
      rw [actual_value, ideal_value]
      simp only [signedValue, Nat.cast_mul, mul_comm]
    rw [target]
    obtain ⟨order, compared, ordered⟩ := spec_imp_exists (Arithmetic.compare_spec actual ideal)
    change Ordered (denote actual) (denote ideal) order at ordered
    rw [compared, bind_tc_ok]
    cases order with
    | lt =>
      obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
        (subtract_exact ideal actual (Nat.le_of_lt ordered))
      simp only [bind_tc_ok, ↓reduceIte, subtracted, spec_ok]
      refine ⟨result, rfl, ?_⟩
      rw [Int.natAbs_natCast_sub_natCast_of_le (Nat.le_of_lt ordered)]
      omega
    | eq =>
      obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
        (subtract_exact actual ideal (by simp only [Ordered] at ordered; omega))
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, spec_ok]
      refine ⟨result, rfl, ?_⟩
      rw [Int.natAbs_natCast_sub_natCast_of_ge (by simp only [Ordered] at ordered; omega)]
      omega
    | gt =>
      obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
        (subtract_exact actual ideal (Nat.le_of_lt ordered))
      simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, spec_ok]
      refine ⟨result, rfl, ?_⟩
      rw [Int.natAbs_natCast_sub_natCast_of_ge (Nat.le_of_lt ordered)]
      omega
  | Decrease magnitude =>
    have same : amount = magnitude := by simpa only [Difference.magnitude, Result.ok.injEq] using magnitude_call.symm
    subst amount
    obtain ⟨⟨status, result⟩, added, status_value, arithmetic⟩ := spec_imp_exists (add_exact actual ideal fits)
    dsimp only at status_value arithmetic
    subst status
    simp! only [added, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
    refine ⟨result, rfl, ?_⟩
    have negative : (Word.magnitude length_word : Int) * signedValue (.Decrease magnitude) -
        (Word.magnitude stock_word : Int) * denote weight =
        -((denote actual + denote ideal : Nat) : Int) := by
      rw [actual_value, ideal_value]
      simp only [signedValue, Nat.cast_add, Nat.cast_mul]
      ring
    simp only [signedValue] at negative
    rw [negative, Int.natAbs_neg, Int.natAbs_natCast]
    exact arithmetic

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.DifferenceDenotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.DifferenceDenotes
/-- info: 'Navier.SourceProofs.ReleaseAudit.signedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.signedValue
/-- info: 'Navier.SourceProofs.ReleaseAudit.magnitudeRegister' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.magnitudeRegister
/-- info: 'Navier.SourceProofs.ReleaseAudit.magnitude_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.magnitude_call
/-- info: 'Navier.SourceProofs.ReleaseAudit.magnitude_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.magnitude_signed
/-- info: 'Navier.SourceProofs.ReleaseAudit.difference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.difference_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.difference_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.difference_signed
/-- info: 'Navier.SourceProofs.ReleaseAudit.difference_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.difference_magnitude
/-- info: 'Navier.SourceProofs.ReleaseAudit.difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.difference_bound
/-- info: 'Navier.SourceProofs.ReleaseAudit.support_products_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.support_products_fit
/-- info: 'Navier.SourceProofs.ReleaseAudit.support_error_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.support_error_spec
