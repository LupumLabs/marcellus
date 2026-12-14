import Navier.Arithmetic.TentCoefficient
import Navier.Arithmetic.UpperBoundIntegers

/-! Actual tent coefficients and the separately rounded discrepancy charge. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundSearch
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Arithmetic.UpperBoundIntegers
open Navier.SourceProofs.Arithmetic.TentCoefficient
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.TentCoefficientValue

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

private theorem divide_below (self denominator : reference.observation.upper.UpperBound)
    (cap : Std.U64) (self_finite : FiniteWord self.bits)
    (denominator_finite : FiniteWord denominator.bits) (cap_finite : FiniteWord cap)
    (nonzero : denominator.bits ≠ 0#u64)
    (fits : productUnits self.bits ≤ Word.magnitude cap * Word.magnitude denominator.bits) :
    ∃ bound, reference.observation.upper.UpperBound.divide self denominator = ok (.Ok bound) ∧
      LeastAt (fun word => Word.magnitude word * Word.magnitude denominator.bits)
        (productUnits self.bits) bound.bits ∧ bound.bits.val ≤ cap.val := by
  have cap_order : cap.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
    rw [reference.observation.upper.MAX_FINITE_BITS]
    unfold FiniteWord at cap_finite
    scalar_tac
  have maximum := Nat.mul_le_mul_right (Word.magnitude denominator.bits)
    (magnitude_mono cap reference.observation.upper.MAX_FINITE_BITS cap_finite maximum_finite cap_order)
  obtain ⟨returned, called, contract⟩ := spec_imp_exists (divide_spec self denominator self_finite denominator_finite)
  cases returned with
  | Err error =>
    rcases contract with ⟨_, zero⟩ | ⟨_, _, overflow⟩
    · exact False.elim (nonzero zero)
    · exact False.elim (Nat.not_lt_of_ge (fits.trans maximum) overflow)
  | Ok bound =>
    refine ⟨bound, called, contract.2, ?_⟩
    by_contra after
    have fails := contract.2.2.2 cap cap_finite (by omega)
    exact Nat.not_lt_of_ge fits fails

private theorem units_below (number : reference.Register 66#usize) (cap : Std.U64)
    (cap_finite : FiniteWord cap) (fits : denote number ≤ productUnits cap) :
    ∃ bound, reference.observation.upper.UpperBound.from_product_units number = ok (.Ok bound) ∧
      LeastUpper (denote number) bound.bits ∧ bound.bits.val ≤ cap.val := by
  have cap_order : cap.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
    rw [reference.observation.upper.MAX_FINITE_BITS]
    unfold FiniteWord at cap_finite
    scalar_tac
  have maximum := Nat.mul_le_mul_right (2 ^ 1074)
    (magnitude_mono cap reference.observation.upper.MAX_FINITE_BITS cap_finite maximum_finite cap_order)
  obtain ⟨returned, called, contract⟩ := from_product_units_spec number
  cases returned with
  | Err error =>
    exact False.elim (Nat.not_lt_of_ge (fits.trans maximum) contract.2)
  | Ok bound =>
    refine ⟨bound, called, contract, ?_⟩
    by_contra after
    have fails := contract.2.2 cap cap_finite (by omega)
    exact Nat.not_lt_of_ge fits fails

private theorem decode_finite (word : Std.U64) (finite : FiniteWord word) :
    ∃ decoded, binary64.Nonnegative.from_bits word = ok (.Ok decoded) ∧
      MagnitudeValid decoded ∧ scaledMagnitude decoded = Word.magnitude word := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← decoder_shared] at called
  cases returned with
  | Ok decoded => exact ⟨decoded, called, contract.2.2, contract.2.1⟩
  | Err error =>
    have admitted := finite_admitted word finite
    cases error with
    | Nonfinite =>
      have exponent := admitted.1
      omega
    | Negative =>
      have sign : word.val / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by unfold FiniteWord at finite; omega)
      exact False.elim (contract.2.1 sign)

private theorem one_word : Word.magnitude 0x3ff0000000000000#u64 = 2 ^ 1074 := by
  norm_num [Word.magnitude, Word.exponent, Word.fraction]

/-- The charge encloses the discrepancy; intermediate rounding need not be minimal. -/
theorem coefficient_from_ratio (cells cell : Std.Usize) (p q : Std.U64)
    (ratio : reference.observation.probe.coefficient_ratio cells cell = ok (some (p, q)))
    (ordered : p.val ≤ q.val) (positive : 0 < q.val) (small : q.val ≤ 512) :
    ∃ weight radius, reference.observation.probe.coefficient cells cell = ok (.Ok (weight, radius)) ∧
      FiniteWord weight.bits ∧ FiniteWord radius.bits ∧
      Word.magnitude weight.bits ≤ 2 ^ 1074 ∧
      p.val * 2 ^ 1074 ≤ q.val * Word.magnitude weight.bits ∧
      q.val * Word.magnitude weight.bits ≤ p.val * 2 ^ 1074 + q.val * Word.magnitude radius.bits := by
  obtain ⟨n, n_call, n_finite, n_value⟩ := from_u64_exact p (ordered.trans small)
  obtain ⟨d, d_call, d_finite, d_value⟩ := from_u64_exact q small
  have nonzero : d.bits ≠ 0#u64 := by
    intro zero
    have magnitude_positive := Nat.mul_pos positive (Nat.two_pow_pos 1074)
    rw [← d_value, zero] at magnitude_positive
    norm_num [Word.magnitude, Word.exponent, Word.fraction] at magnitude_positive
  have one_finite : FiniteWord 0x3ff0000000000000#u64 := by unfold FiniteWord; decide
  have fits : productUnits n.bits ≤ Word.magnitude 0x3ff0000000000000#u64 * Word.magnitude d.bits := by
    unfold productUnits
    rw [n_value, d_value, one_word]
    nlinarith only [ordered]
  obtain ⟨weight, weight_call, weight_least, weight_order⟩ :=
    divide_below n d _ n_finite d_finite one_finite nonzero fits
  have weight_bound : Word.magnitude weight.bits ≤ 2 ^ 1074 := by
    rw [← one_word]
    exact magnitude_mono _ _ weight_least.1 one_finite weight_order
  obtain ⟨w_decoded, w_call, w_valid, w_value⟩ := decode_finite weight.bits weight_least.1
  obtain ⟨d_decoded, d_decode, d_valid, d_decoded_value⟩ := decode_finite d.bits d_finite
  obtain ⟨n_decoded, n_decode, n_valid, n_decoded_value⟩ := decode_finite n.bits n_finite
  obtain ⟨product, product_call, product_value⟩ := spec_imp_exists (product_spec w_decoded d_decoded w_valid d_valid)
  obtain ⟨exact_numerator, exact_call, exact_value⟩ := spec_imp_exists (product_spec n_decoded one n_valid one_valid)
  have product_number : denote product = Word.magnitude weight.bits * (q.val * 2 ^ 1074) := by
    rw [product_value, w_value, d_decoded_value, d_value]
  have exact_number : denote exact_numerator = (p.val * 2 ^ 1074) * 2 ^ 1074 := by
    rw [exact_value, n_decoded_value, n_value, one_magnitude]
  have enclosed := weight_least.2.1
  change Word.magnitude n.bits * 2 ^ 1074 ≤ Word.magnitude weight.bits * Word.magnitude d.bits at enclosed
  rw [n_value, d_value] at enclosed
  obtain ⟨excess, excess_call, excess_value⟩ := spec_imp_exists
    (subtract_exact product exact_numerator (by rw [product_number, exact_number]; exact enclosed))
  have excess_bound : denote excess ≤ productUnits d.bits := by
    unfold productUnits
    rw [product_number, exact_number] at excess_value
    rw [d_value]
    nlinarith
  obtain ⟨charged, charged_call, charged_least, charged_order⟩ := units_below excess d.bits d_finite excess_bound
  have charged_bound := magnitude_mono _ _ charged_least.1 d_finite charged_order
  have charge_fits : productUnits charged.bits ≤ Word.magnitude 0x3ff0000000000000#u64 * Word.magnitude d.bits := by
    unfold productUnits
    rw [one_word]
    nlinarith only [charged_bound]
  obtain ⟨radius, radius_call, radius_least, _⟩ :=
    divide_below charged d _ charged_least.1 d_finite one_finite nonzero charge_fits
  refine ⟨weight, radius, ?_, weight_least.1, radius_least.1, weight_bound, ?_, ?_⟩
  · simp! only [reference.observation.probe.coefficient, ratio, bind_tc_ok,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      n_call, d_call, weight_call, reference.observation.upper.UpperBound.impl.bits,
      w_call, d_decode, n_decode, core.result.Result.map_err, product_call, one_call,
      exact_call, excess_call, charged_call, radius_call, Bool.false_eq_true, ↓reduceIte]
  · have cancel : p.val * 2 ^ 1074 * 2 ^ 1074 ≤
        (q.val * Word.magnitude weight.bits) * 2 ^ 1074 := by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using enclosed
    exact Nat.le_of_mul_le_mul_right cancel (Nat.two_pow_pos 1074)
  · have first := charged_least.2.1
    have second := radius_least.2.1
    change denote excess ≤ Word.magnitude charged.bits * 2 ^ 1074 at first
    change Word.magnitude charged.bits * 2 ^ 1074 ≤
      Word.magnitude radius.bits * Word.magnitude d.bits at second
    rw [d_value] at second
    rw [product_number, exact_number] at excess_value
    have scaled : (q.val * Word.magnitude weight.bits) * 2 ^ 1074 ≤
        (p.val * 2 ^ 1074 + q.val * Word.magnitude radius.bits) * 2 ^ 1074 := by
      have combined := Nat.add_le_add_right (first.trans second) (denote exact_numerator)
      rw [exact_number, excess_value] at combined
      simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm] using combined
    exact Nat.le_of_mul_le_mul_right scaled (Nat.two_pow_pos 1074)

theorem coefficient_admitted (cells cell : Std.Usize) (admitted : Admitted cells.val cell.val) :
    ∃ weight radius, reference.observation.probe.coefficient cells cell = ok (.Ok (weight, radius)) ∧
      FiniteWord weight.bits ∧ FiniteWord radius.bits ∧ Word.magnitude weight.bits ≤ 2 ^ 1074 ∧
      numerator cells.val (min cell.val (cells.val - cell.val)) * 2 ^ 1074 ≤
        (8 * cells.val) * Word.magnitude weight.bits ∧
      (8 * cells.val) * Word.magnitude weight.bits ≤
        numerator cells.val (min cell.val (cells.val - cell.val)) * 2 ^ 1074 +
          (8 * cells.val) * Word.magnitude radius.bits := by
  obtain ⟨p, q, called, p_value, q_value, _, q_lower, q_upper, ordered⟩ :=
    coefficient_ratio_admitted cells cell admitted
  simpa only [p_value, q_value] using coefficient_from_ratio cells cell p q called ordered (by omega) q_upper

theorem coefficient_refused (cells cell : Std.Usize) (invalid : ¬Admitted cells.val cell.val) :
    reference.observation.probe.coefficient cells cell = ok (.Err .InvalidWord) := by
  simp! only [reference.observation.probe.coefficient, coefficient_ratio_refused cells cell invalid,
    bind_tc_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, Bool.false_eq_true, ↓reduceIte]

end Navier.SourceProofs.Arithmetic.TentCoefficientValue

/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficientValue.coefficient_from_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficientValue.coefficient_from_ratio
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficientValue.coefficient_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficientValue.coefficient_admitted
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficientValue.coefficient_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficientValue.coefficient_refused
