import Navier.Arithmetic.EndpointJump
import Navier.Arithmetic.AffineTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-! Exact strict separation of one stored affine cell and a supplied amount radius. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.DecodedProduct

namespace Navier.SourceProofs.Arithmetic.AffineGuard

set_option exponentiation.threshold 16384

def gapValue (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative) : Int :=
  (2 ^ 1074 : Int) * (scaledFinite threshold - scaledFinite source) -
    (scaledMagnitude duration : Int) * max (scaledFinite derivative) 0

theorem positive_part (derivative : binary64.Finite) :
    max (scaledFinite derivative) 0 = if derivative.negative then 0 else scaledFinite derivative := by
  cases sign : derivative.negative
  · simp only [scaledFinite, sign, Bool.false_eq_true, ↓reduceIte]
    exact max_eq_left (Int.natCast_nonneg _)
  · simp only [scaledFinite, sign, ↓reduceIte]
    exact max_eq_right (by omega)

private theorem compare_gap (gap : reference.signed.SignedSum) (radius : reference.Register 132#usize) :
    ∃ decision,
      (do
        let order ← reference.Register.compare gap.positive gap.negative
        let positive ← match order with
          | Ordering.lt => ok false
          | Ordering.eq => ok false
          | Ordering.gt => ok true
        if positive then
          let magnitude ← reference.Register.subtract gap.positive gap.negative
          let aligned ← reference.transport.periodic.audit.affine.time.place magnitude 2149#usize
          let compared ← reference.Register.compare radius aligned
          match compared with
          | Ordering.lt => ok (core.result.Result.Ok true)
          | Ordering.eq => ok (core.result.Result.Ok false)
          | Ordering.gt => ok (core.result.Result.Ok false)
        else ok (core.result.Result.Ok false)) = ok (.Ok decision : core.result.Result Bool reference.signed.Capacity) ∧
      (decision = true ↔ (denote radius : Int) < sumValue gap * 2 ^ 2149) := by
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec gap.positive gap.negative)
  change Ordered (denote gap.positive) (denote gap.negative) order at ordered
  rw [compared]
  cases order with
  | lt =>
    change denote gap.positive < denote gap.negative at ordered
    have nonpositive : sumValue gap ≤ 0 := by unfold sumValue; omega
    have aligned_nonpositive : sumValue gap * 2 ^ 2149 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg nonpositive (by positivity)
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    omega
  | eq =>
    have nonpositive : sumValue gap ≤ 0 := by unfold sumValue; simp only [Ordered] at ordered; omega
    have aligned_nonpositive : sumValue gap * 2 ^ 2149 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg nonpositive (by positivity)
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    omega
  | gt =>
    change denote gap.negative < denote gap.positive at ordered
    obtain ⟨magnitude, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact gap.positive gap.negative (Nat.le_of_lt ordered))
    obtain ⟨aligned, placed, alignment, _⟩ := AffineTime.place_exact magnitude 2149#usize (by decide)
    have magnitude_value : (denote magnitude : Int) = sumValue gap := by unfold sumValue; omega
    have aligned_value : (denote aligned : Int) = sumValue gap * 2 ^ 2149 := by
      rw [alignment, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, magnitude_value]
      rfl
    obtain ⟨comparison, radius_compared, radius_ordered⟩ := spec_imp_exists (compare_spec radius aligned)
    change Ordered (denote radius) (denote aligned) comparison at radius_ordered
    simp only [bind_tc_ok, ↓reduceIte, subtracted, placed, radius_compared]
    rw [← aligned_value]
    cases comparison with
    | lt => exact ⟨true, rfl, by simp only [true_iff, Ordered] at *; omega⟩
    | eq => exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, Ordered] at *; omega⟩
    | gt => exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, Ordered] at *; omega⟩

theorem below_success (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative)
    (radius : reference.Register 132#usize) (source_valid : MagnitudeValid source.magnitude)
    (derivative_valid : MagnitudeValid derivative.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (duration_valid : MagnitudeValid duration) :
    ∃ decision, reference.transport.periodic.audit.affine.time.guard.below
        source derivative duration radius threshold = ok (.Ok decision) ∧
      (decision = true ↔ (denote radius : Int) < gapValue source derivative threshold duration * 2 ^ 2149) := by
  obtain ⟨gap1, call1, size1, value1⟩ := product_bounded emptySum 0
    (by rw [empty_sum_size]; exact Nat.le_refl _) one threshold false one_valid threshold_valid
    (EndpointJump.cell_capacity 1 (by decide))
  obtain ⟨gap2, call2, size2, value2⟩ := product_bounded gap1 1 size1 one source true one_valid source_valid
    (EndpointJump.cell_capacity 2 (by decide))
  obtain ⟨gap3, call3, _, value3⟩ := product_bounded gap2 2 size2 duration derivative true duration_valid derivative_valid
    (EndpointJump.cell_capacity 3 (by decide))
  have first_two : sumValue gap2 = (2 ^ 1074 : Int) * (scaledFinite threshold - scaledFinite source) := by
    rw [value2, value1]
    simp only [empty_sum_value, one_magnitude, Nat.cast_pow, Nat.cast_ofNat,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    ring
  dsimp only [emptySum] at call1
  cases sign : derivative.negative with
  | false =>
    obtain ⟨decision, called, sound⟩ := compare_gap gap3 radius
    have exact_gap : sumValue gap3 = gapValue source derivative threshold duration := by
      rw [value3, first_two, gapValue, positive_part]
      simp only [sign, Bool.false_eq_true, ↓reduceIte]
      ring
    refine ⟨decision, ?_, by simpa only [exact_gap] using sound⟩
    simp! only [reference.transport.periodic.audit.affine.time.guard.below,
      one_call, call1, call2, call3, core.result.Result.Insts.CoreOpsTry.branch,
      binary64.Finite.is_negative, sign, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    exact called
  | true =>
    obtain ⟨decision, called, sound⟩ := compare_gap gap2 radius
    have exact_gap : sumValue gap2 = gapValue source derivative threshold duration := by
      rw [gapValue, positive_part]
      simp only [sign, ↓reduceIte, mul_zero, sub_zero]
      exact first_two
    refine ⟨decision, ?_, by simpa only [exact_gap] using sound⟩
    simp! only [reference.transport.periodic.audit.affine.time.guard.below,
      one_call, call1, call2, core.result.Result.Insts.CoreOpsTry.branch,
      binary64.Finite.is_negative, sign, ↓reduceIte, bind_tc_ok]
    exact called

theorem below_spec (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative)
    (radius : reference.Register 132#usize) (source_valid : MagnitudeValid source.magnitude)
    (derivative_valid : MagnitudeValid derivative.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (duration_valid : MagnitudeValid duration) :
    reference.transport.periodic.audit.affine.time.guard.below source derivative duration radius threshold ⦃ returned =>
      ∃ decision, returned = .Ok decision ∧
        (decision = true ↔ (denote radius : Int) < gapValue source derivative threshold duration * 2 ^ 2149) ⦄ := by
  obtain ⟨decision, called, sound⟩ := below_success source derivative threshold duration radius
    source_valid derivative_valid threshold_valid duration_valid
  rw [called]
  exact ⟨decision, rfl, sound⟩

theorem admitted_no_capacity (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative)
    (radius : reference.Register 132#usize) (source_valid : MagnitudeValid source.magnitude)
    (derivative_valid : MagnitudeValid derivative.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (duration_valid : MagnitudeValid duration) (error : reference.signed.Capacity) :
    reference.transport.periodic.audit.affine.time.guard.below source derivative duration radius threshold ≠
      ok (.Err error) := by
  obtain ⟨decision, called, _⟩ := below_success source derivative threshold duration radius
    source_valid derivative_valid threshold_valid duration_valid
  simp only [called, ne_eq, Result.ok.injEq, reduceCtorEq, not_false_eq_true]

noncomputable def finiteValue (value : binary64.Finite) : ℝ := (scaledFinite value : ℝ) / 2 ^ 1074

noncomputable def durationValue (duration : binary64.Nonnegative) : ℝ := (scaledMagnitude duration : ℝ) / 2 ^ 1074

noncomputable def radiusValue (radius : reference.Register 132#usize) : ℝ := (denote radius : ℝ) / 2 ^ 4297

theorem gap_lattice (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative) :
    (gapValue source derivative threshold duration : ℝ) / 2 ^ 2148 =
      finiteValue threshold - finiteValue source - durationValue duration * max (finiteValue derivative) 0 := by
  have positive : ((max (scaledFinite derivative) 0 : Int) : ℝ) / 2 ^ 1074 = max (finiteValue derivative) 0 := by
    rw [Int.cast_max, Int.cast_zero]
    simpa only [finiteValue, zero_div] using (max_div_div_right (by positivity : (0 : ℝ) ≤ 2 ^ 1074)
      (scaledFinite derivative : ℝ) 0).symm
  have scale : (2 : ℝ) ^ 2148 = (2 ^ 1074) ^ 2 := by rw [← pow_mul]
  rw [← positive]
  simp only [gapValue, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    finiteValue, durationValue, scale]
  field_simp

theorem strict_scalar_iff (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative)
    (radius : reference.Register 132#usize) :
    ((denote radius : Int) < gapValue source derivative threshold duration * 2 ^ 2149) ↔
      finiteValue source + durationValue duration * max (finiteValue derivative) 0 + radiusValue radius <
        finiteValue threshold := by
  have scale : (2 : ℝ) ^ 4297 = 2 ^ 2149 * 2 ^ 2148 := by rw [← pow_add]
  have aligned : ((gapValue source derivative threshold duration * 2 ^ 2149 : Int) : ℝ) / 2 ^ 4297 =
      finiteValue threshold - finiteValue source - durationValue duration * max (finiteValue derivative) 0 := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, scale,
      mul_comm (gapValue source derivative threshold duration : ℝ) (2 ^ 2149),
      mul_div_mul_left _ _ (by positivity)]
    exact gap_lattice source derivative threshold duration
  have divided : ((denote radius : Int) < gapValue source derivative threshold duration * 2 ^ 2149) ↔
      radiusValue radius < ((gapValue source derivative threshold duration * 2 ^ 2149 : Int) : ℝ) / 2 ^ 4297 := by
    unfold radiusValue
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    norm_cast
  rw [divided, aligned]
  constructor <;> intro separated <;> linarith

theorem below_scalar (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative)
    (radius : reference.Register 132#usize) (source_valid : MagnitudeValid source.magnitude)
    (derivative_valid : MagnitudeValid derivative.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (duration_valid : MagnitudeValid duration) :
    ∃ decision, reference.transport.periodic.audit.affine.time.guard.below
        source derivative duration radius threshold = ok (.Ok decision) ∧
      (decision = true ↔ finiteValue source + durationValue duration * max (finiteValue derivative) 0 +
        radiusValue radius < finiteValue threshold) := by
  obtain ⟨decision, called, sound⟩ := below_success source derivative threshold duration radius
    source_valid derivative_valid threshold_valid duration_valid
  exact ⟨decision, called, sound.trans (strict_scalar_iff source derivative threshold duration radius)⟩

theorem below_whole_time (source derivative threshold : binary64.Finite) (duration : binary64.Nonnegative)
    (radius : reference.Register 132#usize) (source_valid : MagnitudeValid source.magnitude)
    (derivative_valid : MagnitudeValid derivative.magnitude) (threshold_valid : MagnitudeValid threshold.magnitude)
    (duration_valid : MagnitudeValid duration)
    (separated : reference.transport.periodic.audit.affine.time.guard.below
      source derivative duration radius threshold = ok (.Ok true))
    (time : ℝ) (nonnegative : 0 ≤ time) (within : time ≤ durationValue duration) :
    finiteValue source + time * finiteValue derivative + radiusValue radius < finiteValue threshold := by
  obtain ⟨decision, called, sound⟩ := below_scalar source derivative threshold duration radius
    source_valid derivative_valid threshold_valid duration_valid
  rw [called] at separated
  have decision_true : decision = true := by simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using separated
  have upper := sound.mp decision_true
  have affine_upper : time * finiteValue derivative ≤ durationValue duration * max (finiteValue derivative) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) nonnegative).trans
      (mul_le_mul_of_nonneg_right within (le_max_right _ _))
  linarith

end Navier.SourceProofs.Arithmetic.AffineGuard

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.gapValue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.gapValue

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.positive_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.positive_part

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.below_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.below_success

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.below_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.below_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.admitted_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.admitted_no_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.finiteValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.finiteValue

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.durationValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.durationValue

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.radiusValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.radiusValue

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.gap_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.gap_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.strict_scalar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.strict_scalar_iff

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.below_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.below_scalar

/-- info: 'Navier.SourceProofs.Arithmetic.AffineGuard.below_whole_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineGuard.below_whole_time
