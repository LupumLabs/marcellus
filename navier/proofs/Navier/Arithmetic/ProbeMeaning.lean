import Navier.Arithmetic.ProbeEvaluation
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! Finite observation meaning of the actual scalar and its two arithmetic charges. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.ProbeEvaluation

namespace Navier.SourceProofs.Arithmetic.ProbeMeaning

set_option exponentiation.threshold 8192

def tentNumerator (field : Slice Std.U64) : Nat :=
  ∑ cell ∈ Finset.range field.val.length,
    TentCoefficient.numerator field.val.length (min cell (field.val.length - cell)) *
      Word.magnitude field.val[cell]!

def storedNumerator (field : Slice Std.U64) (reading : reference.observation.probe.Evaluation) : Nat :=
  ∑ cell ∈ Finset.range field.val.length,
    Word.magnitude reading.coefficients.val[cell]! * Word.magnitude field.val[cell]!

private theorem admitted_signed (word : Std.U64) (valid : Word.Admitted word) :
    signedWord word = (Word.magnitude word : Int) := by
  unfold signedWord
  rcases valid.2 with sign | ⟨exponent, fraction⟩
  · rw [if_pos sign]
  · have zero : Word.magnitude word = 0 := by simp [Word.magnitude, exponent, fraction]
    simp [zero]

theorem exact_stored_numerator (field : Slice Std.U64)
    (reading : reference.observation.probe.Evaluation) (account : Account field reading) :
    prefixExact field reading.coefficients field.val.length = (storedNumerator field reading : Int) := by
  unfold prefixExact storedNumerator
  push_cast
  apply Finset.sum_congr rfl
  intro cell member
  have inside : cell < field.val.length := Finset.mem_range.mp member
  let index := Std.Usize.ofNatCore cell (by have := account.dimension.2; scalar_tac)
  have valid := (account.coefficients index inside).1
  change Word.Admitted field.val[cell]! at valid
  rw [admitted_signed _ valid]

/-- Exact tent coefficients are enclosed collectively by the actual global coefficient charge. -/
theorem coefficient_sum (field : Slice Std.U64)
    (reading : reference.observation.probe.Evaluation) (account : Account field reading) :
    2 ^ 1074 * tentNumerator field ≤ (8 * field.val.length) * storedNumerator field reading ∧
      (8 * field.val.length) * storedNumerator field reading ≤
        2 ^ 1074 * tentNumerator field + (8 * field.val.length) *
          Word.magnitude reading.coefficient.bits * Word.magnitude reading.norm.bits := by
  have local_bounds : ∀ cell ∈ Finset.range field.val.length,
      TentCoefficient.numerator field.val.length (min cell (field.val.length - cell)) * 2 ^ 1074 ≤
        (8 * field.val.length) * Word.magnitude reading.coefficients.val[cell]! ∧
      (8 * field.val.length) * Word.magnitude reading.coefficients.val[cell]! ≤
        TentCoefficient.numerator field.val.length (min cell (field.val.length - cell)) * 2 ^ 1074 +
          (8 * field.val.length) * Word.magnitude reading.coefficient.bits := by
    intro cell member
    have inside := Finset.mem_range.mp member
    let index := Std.Usize.ofNatCore cell (by have := account.dimension.2; scalar_tac)
    exact (account.coefficient_enclosure field reading index inside).2.2
  have lower := Finset.sum_le_sum (fun cell member =>
    Nat.mul_le_mul_right (Word.magnitude field.val[cell]!) (local_bounds cell member).1)
  have upper := Finset.sum_le_sum (fun cell member =>
    Nat.mul_le_mul_right (Word.magnitude field.val[cell]!) (local_bounds cell member).2)
  have total_upper : (8 * field.val.length) * storedNumerator field reading ≤
      2 ^ 1074 * tentNumerator field + (8 * field.val.length) *
        Word.magnitude reading.coefficient.bits * prefixNorm field field.val.length := by
    simpa [storedNumerator, tentNumerator, prefixNorm, Finset.mul_sum, Finset.sum_mul,
      Nat.add_mul, Finset.sum_add_distrib, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using upper
  constructor
  · simpa [storedNumerator, tentNumerator, Finset.mul_sum, Finset.sum_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using lower
  · exact total_upper.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left ((8 * field.val.length) * Word.magnitude reading.coefficient.bits) account.norm) _)

private theorem observation_triangle (scale denominator ideal stored coefficient norm evaluation : Nat)
    (scalar : Int)
    (lower : scale * ideal ≤ denominator * stored)
    (upper : denominator * stored ≤ scale * ideal + denominator * coefficient * norm)
    (discrepancy : evaluation = ((stored : Int) - (scale : Int) * scalar).natAbs) :
    ((scale : Int) * ideal - (denominator : Int) * scale * scalar).natAbs ≤
      denominator * (evaluation + coefficient * norm) := by
  have lower_int : (scale : Int) * ideal ≤ (denominator : Int) * stored := by exact_mod_cast lower
  have upper_int : (denominator : Int) * stored - (scale : Int) * ideal ≤
      (denominator : Int) * coefficient * norm := by
    have cast_upper : (denominator : Int) * stored ≤
        (scale : Int) * ideal + (denominator : Int) * coefficient * norm := by exact_mod_cast upper
    linarith
  have coefficient_abs : ((scale : Int) * ideal - (denominator : Int) * stored).natAbs ≤
      denominator * coefficient * norm := by
    rw [← Int.natAbs_neg]
    have nonnegative : 0 ≤ -((scale : Int) * ideal - (denominator : Int) * stored) := by linarith
    have bound : -((scale : Int) * ideal - (denominator : Int) * stored) ≤
        (denominator : Int) * coefficient * norm := by linarith
    have cast_bound : ((-((scale : Int) * ideal - (denominator : Int) * stored)).natAbs : Int) ≤
        (denominator : Int) * coefficient * norm := by
      rw [Int.natAbs_of_nonneg nonnegative]
      exact bound
    exact_mod_cast cast_bound
  have evaluation_abs : ((denominator : Int) * stored -
      (denominator : Int) * scale * scalar).natAbs = denominator * evaluation := by
    rw [show (denominator : Int) * stored - (denominator : Int) * scale * scalar =
      (denominator : Int) * ((stored : Int) - (scale : Int) * scalar) by ring]
    rw [Int.natAbs_mul, Int.natAbs_natCast, ← discrepancy]
  calc
    _ ≤ ((scale : Int) * ideal - (denominator : Int) * stored).natAbs +
        ((denominator : Int) * stored - (denominator : Int) * scale * scalar).natAbs :=
      by
        have triangle := Int.natAbs_add_le ((scale : Int) * ideal - (denominator : Int) * stored)
          ((denominator : Int) * stored - (denominator : Int) * scale * scalar)
        convert triangle using 1
        congr 1
        ring
    _ ≤ denominator * coefficient * norm + denominator * evaluation := by omega
    _ = denominator * (evaluation + coefficient * norm) := by ring

/-- The ideal finite tent reading and the returned scalar differ by the executed arithmetic account. -/
theorem arithmetic_enclosure (field : Slice Std.U64)
    (reading : reference.observation.probe.Evaluation) (account : Account field reading) :
    ((2 ^ 1074 : Int) * tentNumerator field -
      (8 * field.val.length : Nat) * (2 ^ 1074 : Int) * signedWord reading.value).natAbs ≤
      (8 * field.val.length) * (denote reading.evaluation +
        Word.magnitude reading.coefficient.bits * Word.magnitude reading.norm.bits) := by
  obtain ⟨lower, upper⟩ := coefficient_sum field reading account
  have discrepancy := account.evaluation
  rw [exact_stored_numerator field reading account] at discrepancy
  exact observation_triangle _ _ _ _ _ _ _ _ lower upper discrepancy

def idealReading (field : Slice Std.U64) : ℚ :=
  (tentNumerator field : ℚ) / (8 * field.val.length : Nat) / 2 ^ 1074

def scalarReading (reading : reference.observation.probe.Evaluation) : ℚ :=
  (signedWord reading.value : ℚ) / 2 ^ 1074

def arithmeticRadius (reading : reference.observation.probe.Evaluation) : ℚ :=
  ((denote reading.evaluation : ℚ) +
    (Word.magnitude reading.coefficient.bits : ℚ) * Word.magnitude reading.norm.bits) / (2 ^ 1074) ^ 2

/-- Decoded observation units preserve the exact lattice bound. -/
theorem rational_enclosure (field : Slice Std.U64)
    (reading : reference.observation.probe.Evaluation) (account : Account field reading) :
    |idealReading field - scalarReading reading| ≤ arithmeticRadius reading := by
  have denominator_positive : (0 : ℚ) < (8 * field.val.length : Nat) := by
    have := account.dimension.1
    positivity
  have scale_positive : (0 : ℚ) < 2 ^ 1074 := by positivity
  have total_positive : (0 : ℚ) < (8 * field.val.length : Nat) * (2 ^ 1074) ^ 2 := by positivity
  have discrete := arithmetic_enclosure field reading account
  have cast_bound := (Nat.cast_le (α := ℚ)).mpr discrete
  have scaled_bound : |(2 ^ 1074 : ℚ) * tentNumerator field -
      (8 * field.val.length : Nat) * (2 ^ 1074 : ℚ) * (signedWord reading.value : ℚ)| ≤
      (8 * field.val.length : Nat) * ((denote reading.evaluation : ℚ) +
        (Word.magnitude reading.coefficient.bits : ℚ) * Word.magnitude reading.norm.bits) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using cast_bound
  have difference : idealReading field - scalarReading reading =
      ((2 ^ 1074 : ℚ) * tentNumerator field -
        (8 * field.val.length : Nat) * (2 ^ 1074 : ℚ) * (signedWord reading.value : ℚ)) /
        ((8 * field.val.length : Nat) * (2 ^ 1074 : ℚ) ^ 2) := by
    unfold idealReading scalarReading
    field_simp
  rw [difference, abs_div, abs_of_pos total_positive]
  apply (div_le_iff₀ total_positive).mpr
  calc
    _ ≤ (8 * field.val.length : Nat) * ((denote reading.evaluation : ℚ) +
        (Word.magnitude reading.coefficient.bits : ℚ) * Word.magnitude reading.norm.bits) := scaled_bound
    _ = arithmeticRadius reading * ((8 * field.val.length : Nat) * (2 ^ 1074 : ℚ) ^ 2) := by
      unfold arithmeticRadius
      field_simp

/-- Every successful executed readout satisfies the ideal finite-tent observation enclosure. -/
theorem successful_enclosure (field : Slice Std.U64)
    (reading : reference.observation.probe.Evaluation)
    (actual : reference.observation.probe.evaluate field = ok (.Ok reading)) :
    |idealReading field - scalarReading reading| ≤ arithmeticRadius reading :=
  rational_enclosure field reading (successful_account field reading actual)

end Navier.SourceProofs.Arithmetic.ProbeMeaning

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeMeaning.exact_stored_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeMeaning.exact_stored_numerator
/-- info: 'Navier.SourceProofs.Arithmetic.ProbeMeaning.coefficient_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeMeaning.coefficient_sum
/-- info: 'Navier.SourceProofs.Arithmetic.ProbeMeaning.arithmetic_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeMeaning.arithmetic_enclosure
/-- info: 'Navier.SourceProofs.Arithmetic.ProbeMeaning.rational_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeMeaning.rational_enclosure
/-- info: 'Navier.SourceProofs.Arithmetic.ProbeMeaning.successful_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeMeaning.successful_enclosure
