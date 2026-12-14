import Navier.Arithmetic.PolygonEndpointGuard
import Navier.Arithmetic.Observation

/-! Strict source decisions at endpoint contact and stored-word lattice edges. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.AffineGuard
open Navier.SourceProofs.Arithmetic.PolygonEndpointGuard
open reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions

set_option exponentiation.threshold 16384
set_option maxRecDepth 2048

private def decoded (word : Std.U64) : binary64.Finite :=
  match binary64.Finite.from_bits word with
  | ok (some value) => value
  | _ => binary64.Finite.ZERO

private theorem decoded_spec (word : Std.U64) (finite : Word.exponent word < 2047) :
    binary64.Finite.from_bits word = ok (some (decoded word)) ∧ FiniteDecoded word (decoded word) := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases returned with
  | none => omega
  | some value => exact ⟨by simp only [decoded, called],
      by simpa only [decoded, called] using sound⟩

private theorem decoded_magnitude_valid (word : Std.U64) (finite : Word.exponent word < 2047) :
    MagnitudeValid (decoded word).magnitude := decoded_valid word _ (decoded_spec word finite).2

private theorem decoded_value (word : Std.U64) (finite : Word.exponent word < 2047) :
    finiteValue (decoded word) = (signedWord word : ℝ) / 2 ^ 1074 := by
  rw [finiteValue, decoded_signed word _ (decoded_spec word finite).2]

private theorem zero_value : finiteValue (decoded 0#u64) = 0 := by
  rw [decoded_value _ (by decide)]
  norm_num [signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem negative_zero_value : finiteValue (decoded 9223372036854775808#u64) = 0 := by
  rw [decoded_value _ (by decide)]
  norm_num [signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem unit_magnitude : Word.magnitude 4607182418800017408#u64 = 2 ^ 1074 := by
  have exponent : Word.exponent 4607182418800017408#u64 = 1023 := by decide
  have fraction : Word.fraction 4607182418800017408#u64 = 0 := by decide
  simp only [Word.magnitude, exponent, show 1023 ≠ 0 from by decide, ↓reduceIte, fraction, Nat.add_zero]
  rw [← pow_add]

private theorem unit_value : finiteValue (decoded 4607182418800017408#u64) = 1 := by
  rw [decoded_value _ (by decide)]
  have sign : (4607182418800017408#u64).val / 2 ^ 63 = 0 := rfl
  simp only [signedWord, sign, ↓reduceIte, unit_magnitude, Nat.cast_pow, Nat.cast_ofNat,
    Int.cast_pow, Int.cast_ofNat]
  exact div_self (by positivity : (2 : ℝ) ^ 1074 ≠ 0)

private theorem two_value : finiteValue (decoded 4611686018427387904#u64) = 2 := by
  rw [decoded_value _ (by decide)]
  norm_num [signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem subnormal_value : finiteValue (decoded 1#u64) = 1 / 2 ^ 1074 := by
  rw [decoded_value _ (by decide)]
  norm_num [signedWord, Word.magnitude, Word.exponent, Word.fraction]

private def small (N : Std.Usize) (positive : 0 < N.val) (word : Std.U64) : reference.Register N :=
  ⟨⟨word :: List.replicate (N.val - 1) 0#u64, by
    simp only [List.length_cons, List.length_replicate]
    omega⟩⟩

private theorem head_only_value (words : List Std.U64)
    (zero : ∀ index, 0 < index → words[index]!.val = 0) (count : Nat) :
    value words (count + 1) = words[0]!.val := by
  induction count with
  | zero => simp only [value_succ, value_zero, pow_zero, mul_one, zero_add]
  | succ count ih =>
    rw [value_succ, zero (count + 1) (by omega), zero_mul, Nat.add_zero]
    exact ih

private theorem small_value (N : Std.Usize) (positive : 0 < N.val) (word : Std.U64) :
    denote (small N positive word) = word.val := by
  have zero : ∀ index, 0 < index →
      (word :: List.replicate (N.val - 1) 0#u64)[index]!.val = 0 := by
    intro index pos
    cases index with
    | zero => omega
    | succ index =>
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl
  have numeral := head_only_value (word :: List.replicate (N.val - 1) 0#u64) zero (N.val - 1)
  have length : N.val - 1 + 1 = N.val := by omega
  simpa only [small, denote, length, List.getElem!_cons_zero] using numeral

private def zeroRadius : reference.Register 132#usize := small 132#usize (by decide) 0#u64
private def oneLatticeUnit : reference.Register 132#usize := small 132#usize (by decide) 1#u64

private theorem zero_radius_value : radiusValue zeroRadius = 0 := by
  simp only [zeroRadius, radiusValue, small_value, show (0#u64).val = 0 from rfl, Nat.cast_zero, zero_div]

private theorem lattice_unit_value : radiusValue oneLatticeUnit = 1 / 2 ^ 4297 := by
  simp only [oneLatticeUnit, radiusValue, small_value, show (1#u64).val = 1 from rfl, Nat.cast_one]

private theorem physical_unit_radius : ∃ radius : reference.Register 132#usize,
    denote radius = 2 ^ 4297 ∧ radiusValue radius = 1 := by
  obtain ⟨radius, _, numeric⟩ := spec_imp_exists (Observation.scaled_magnitude_spec
    4607182418800017408#u64 (decoded 4607182418800017408#u64) (decoded_spec _ (by decide)).2)
  rw [unit_magnitude, ← pow_add] at numeric
  change denote radius = 2 ^ 4297 at numeric
  refine ⟨radius, numeric, ?_⟩
  have real_value : (denote radius : ℝ) = (2 : ℝ) ^ 4297 := by exact_mod_cast numeric
  rw [radiusValue, real_value, div_self (by positivity)]

private theorem finite_zero_valid : MagnitudeValid binary64.Finite.ZERO.magnitude := by
  norm_num [MagnitudeValid, binary64.Finite.ZERO]

private theorem finite_zero_duration : durationValue binary64.Finite.ZERO.magnitude = 0 := by
  simp only [durationValue, scaledMagnitude, binary64.Finite.ZERO]
  norm_num

theorem first_passes_last_touches :
    reference.transport.periodic.audit.affine.time.guard.below (decoded 0#u64)
        binary64.Finite.ZERO binary64.Finite.ZERO.magnitude zeroRadius (decoded 4607182418800017408#u64) =
        ok (.Ok true) ∧
      endpoints_below (decoded 0#u64) (decoded 4607182418800017408#u64) zeroRadius
        (decoded 4607182418800017408#u64) = ok (.Ok false) := by
  obtain ⟨decision, called, sound⟩ := below_scalar (decoded 0#u64) binary64.Finite.ZERO
    (decoded 4607182418800017408#u64) binary64.Finite.ZERO.magnitude zeroRadius
    (decoded_magnitude_valid _ (by decide)) finite_zero_valid
    (decoded_magnitude_valid _ (by decide)) finite_zero_valid
  have accepted : decision = true := sound.mpr (by
    rw [zero_value, finite_zero_duration, zero_radius_value, unit_value]
    norm_num)
  refine ⟨by simpa only [accepted] using called, ?_⟩
  apply equality_false _ _ _ _ (decoded_magnitude_valid _ (by decide))
    (decoded_magnitude_valid _ (by decide)) (decoded_magnitude_valid _ (by decide))
  rw [zero_value, unit_value, zero_radius_value]
  norm_num

theorem common_radius_contact :
    ∃ radius : reference.Register 132#usize, denote radius = 2 ^ 4297 ∧
      endpoints_below (decoded 0#u64) (decoded 4607182418800017408#u64) radius
        (decoded 4611686018427387904#u64) = ok (.Ok false) ∧
      endpoints_below (decoded 0#u64) (decoded 4607182418800017408#u64) zeroRadius
        (decoded 4611686018427387904#u64) = ok (.Ok true) := by
  obtain ⟨radius, numerator, physical⟩ := physical_unit_radius
  refine ⟨radius, numerator, ?_, ?_⟩
  · apply equality_false _ _ _ _ (decoded_magnitude_valid _ (by decide))
      (decoded_magnitude_valid _ (by decide)) (decoded_magnitude_valid _ (by decide))
    rw [zero_value, unit_value, physical, two_value]
    norm_num
  · apply (endpoints_true_iff _ _ _ _ (decoded_magnitude_valid _ (by decide))
      (decoded_magnitude_valid _ (by decide)) (decoded_magnitude_valid _ (by decide))).mpr
    rw [zero_value, unit_value, zero_radius_value, two_value]
    norm_num

theorem one_lattice_unit_below_contact :
    ∃ radius : reference.Register 132#usize, denote radius + 1 = 2 ^ 4297 ∧
      endpoints_below (decoded 0#u64) (decoded 4607182418800017408#u64) radius
        (decoded 4611686018427387904#u64) = ok (.Ok true) := by
  obtain ⟨full, numerator, _⟩ := physical_unit_radius
  obtain ⟨radius, _, subtracted⟩ := spec_imp_exists (subtract_exact full oneLatticeUnit (by
    simp only [oneLatticeUnit, small_value, show (1#u64).val = 1 from rfl, numerator]
    exact Nat.pow_le_pow_right (by decide) (by decide : 0 ≤ 4297)))
  simp only [oneLatticeUnit, small_value, show (1#u64).val = 1 from rfl, numerator] at subtracted
  refine ⟨radius, subtracted, ?_⟩
  have smaller : denote radius < 2 ^ 4297 := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) subtracted
  have real_smaller : (denote radius : ℝ) < (2 : ℝ) ^ 4297 := by exact_mod_cast smaller
  have radius_smaller : radiusValue radius < 1 := by
    rw [radiusValue, div_lt_iff₀ (by positivity)]
    simpa only [one_mul] using real_smaller
  apply (endpoints_true_iff _ _ _ _ (decoded_magnitude_valid _ (by decide))
    (decoded_magnitude_valid _ (by decide)) (decoded_magnitude_valid _ (by decide))).mpr
  rw [zero_value, unit_value, two_value]
  norm_num only [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  linarith

theorem signed_zeros_subnormal_gap :
    binary64.Finite.from_bits 9223372036854775808#u64 = ok (some (decoded 9223372036854775808#u64)) ∧
      endpoints_below (decoded 9223372036854775808#u64) (decoded 0#u64) oneLatticeUnit (decoded 1#u64) =
        ok (.Ok true) := by
  refine ⟨(decoded_spec _ (by decide)).1, ?_⟩
  apply (endpoints_true_iff _ _ _ _ (decoded_magnitude_valid _ (by decide))
    (decoded_magnitude_valid _ (by decide)) (decoded_magnitude_valid _ (by decide))).mpr
  rw [negative_zero_value, zero_value, lattice_unit_value, subnormal_value]
  simp only [max_self, zero_add]
  apply one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2 ^ 1074)
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide : 1074 < 4297)

theorem largest_finite_contact :
    endpoints_below (decoded 9218868437227405311#u64) (decoded 9218868437227405311#u64) zeroRadius
      (decoded 9218868437227405311#u64) = ok (.Ok false) := by
  apply equality_false _ _ _ _ (decoded_magnitude_valid _ (by decide))
    (decoded_magnitude_valid _ (by decide)) (decoded_magnitude_valid _ (by decide))
  simp only [max_self, zero_radius_value, add_zero]

end Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.first_passes_last_touches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.first_passes_last_touches

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.common_radius_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.common_radius_contact

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.one_lattice_unit_below_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.one_lattice_unit_below_contact

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.signed_zeros_subnormal_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.signed_zeros_subnormal_gap

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.largest_finite_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonEndpointGuardRegressions.largest_finite_contact
