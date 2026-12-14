import Navier.Arithmetic.PolygonSlabUpdate
import Mathlib.Tactic.IntervalCases

/-! Exact source calls at quantity-specific capacity boundaries. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.PolygonCharge
open Navier.SourceProofs.Arithmetic.PolygonTraversal
open Navier.SourceProofs.Arithmetic.PolygonSlabUpdate
open reference.operations reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions

set_option exponentiation.threshold 16384
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

local instance : Inhabited FiniteBinary64 := ⟨FiniteBinary64.ZERO⟩

private theorem width132 : (132#usize).val = 132 := rfl
private theorem zero_limb : (0#u64).val = 0 := rfl
private theorem one_limb : (1#u64).val = 1 := rfl
private theorem seven_limb : (7#u64).val = 7 := rfl
private theorem eleven_limb : (11#u64).val = 11 := rfl

private def node (word : Std.U64) : FiniteBinary64 :=
  match FiniteBinary64.from_bits word with
  | ok (some value) => value
  | _ => FiniteBinary64.ZERO

private theorem node_bits (word : Std.U64) (finite : Word.exponent word < 2047) :
    (node word).bits = word := by
  obtain ⟨value, called, retained, _⟩ := FiniteOperand.admitted word finite
  simpa only [node, called] using retained

@[simp] private theorem node_zero : (node 0#u64).bits = 0#u64 := node_bits _ (by decide)
@[simp] private theorem node_one : (node oneWord).bits = oneWord := node_bits _ (by decide)
@[simp] private theorem node_one_literal :
    (node 4607182418800017408#u64).bits = 4607182418800017408#u64 := node_bits _ (by decide)

private def storedDuration (word : Std.U64) : reference.duration.Duration :=
  match reference.duration.Duration.from_bits word with
  | ok (.Ok duration) => duration
  | _ => ⟨0#u64, ⟨0#u64, 0#usize⟩⟩

private theorem duration_valid (word : Std.U64) (domain : Word.Admitted word) :
    (storedDuration word).bits = word ∧ Duration.Valid (storedDuration word) := by
  obtain ⟨duration, called, retained, valid⟩ := Duration.admitted word domain
  simpa only [storedDuration, called] using And.intro retained valid

private def zeros : Slice FiniteBinary64 :=
  ⟨[node 0#u64, node 0#u64, node 0#u64], by scalar_tac⟩

private def jump : Slice FiniteBinary64 :=
  ⟨[node oneWord, node 0#u64, node 0#u64], by scalar_tac⟩

private def zeroRates : Array Std.U64 2#usize := Array.make 2#usize [0#u64, 0#u64]

private theorem minimum_duration : (storedDuration 1#u64).bits = 1#u64 ∧
    Duration.Valid (storedDuration 1#u64) :=
  duration_valid _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])

private theorem jump_admitted : Admitted zeros jump zeroRates (storedDuration 1#u64) := by
  refine ⟨rfl, by decide, by decide, ?_, ?_, ?_, minimum_duration.2⟩
  · intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [zeros, Word.exponent]
  · intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [jump, Word.exponent, oneWord]
  · intro index
    fin_cases index <;> decide

private theorem rational_zero : rationalWord 0#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem rational_negative_zero : rationalWord 9223372036854775808#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem jump_norm (endpoint : PolygonEndpoint) :
    partialNorm zeros jump zeroRates 1#u64 endpoint 3 = 1 := by
  cases endpoint <;> norm_num [partialNorm, Finset.sum_range_succ, cellWords, endpointNodes,
    previousCell, nextCell, zeros, jump, zeroRates, rationalResidual, rateWord, atWord, arrayWord,
    Array.make, rational_zero, one_rational]

private theorem jump_charge_numerator :
    chargeNumerator zeros jump zeroRates (storedDuration 1#u64).bits = 2 ^ 4297 := by
  obtain ⟨charge, _, arithmetic, lattice⟩ :=
    slab_charge_success zeros jump zeroRates (storedDuration 1#u64) 3#usize jump_admitted
  change denote charge = chargeNumerator zeros jump zeroRates (storedDuration 1#u64).bits at arithmetic
  rw [minimum_duration.1] at lattice
  change radiusValue charge = (partialNorm zeros jump zeroRates 1#u64 .Start 3 +
    partialNorm zeros jump zeroRates 1#u64 .Finish 3) / 2 at lattice
  rw [jump_norm .Start, jump_norm .Finish] at lattice
  norm_num at lattice
  have exact_value : (denote charge : ℚ) = 2 ^ 4297 := by
    apply (div_eq_one_iff_eq (by positivity : (2 : ℚ) ^ 4297 ≠ 0)).mp
    exact lattice
  have numeral : denote charge = 2 ^ 4297 := by exact_mod_cast exact_value
  exact arithmetic.symm.trans numeral

private def small (N : Std.Usize) (positive : 0 < N.val) (word : Std.U64) : reference.Register N :=
  ⟨⟨word :: List.replicate (N.val - 1) 0#u64, by
    simp only [List.length_cons, List.length_replicate]
    omega⟩⟩

private def full (N : Std.Usize) : reference.Register N :=
  ⟨⟨List.replicate N.val 18446744073709551615#u64, by simp⟩⟩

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

private theorem maximum_prefix_value (words : List Std.U64) (count : Nat) :
    (∀ index < count, words[index]!.val + 1 = radix) →
      value words count + 1 = radix ^ count := by
  induction count with
  | zero => intro _; simp only [value_zero, pow_zero, Nat.zero_add]
  | succ count ih =>
    intro digits
    have before := ih (fun index inside => digits index (by omega))
    have last := digits count (Nat.lt_succ_self count)
    rw [value_succ]
    calc
      value words count + words[count]!.val * radix ^ count + 1 =
          (value words count + 1) + words[count]!.val * radix ^ count := by omega
      _ = radix ^ count + words[count]!.val * radix ^ count := by rw [before]
      _ = (words[count]!.val + 1) * radix ^ count := by rw [Nat.add_mul, one_mul, Nat.add_comm]
      _ = radix * radix ^ count := by rw [last]
      _ = radix ^ count * radix := Nat.mul_comm _ _
      _ = radix ^ (count + 1) := (pow_succ radix count).symm

private theorem full_value (N : Std.Usize) : denote (full N) + 1 = radix ^ N.val := by
  apply maximum_prefix_value
  intro index inside
  change (List.replicate N.val 18446744073709551615#u64)[index]!.val + 1 = radix
  rw [getElem!_pos _ _ (by simpa using inside)]
  simp only [List.getElem_replicate]
  rfl

private theorem at_capacity_witness (N : Std.Usize) (positive : 0 < N.val)
    (charge : reference.Register N) (nonzero : 1 ≤ denote charge) :
    ∃ old : reference.Register N, denote old + denote charge = radix ^ N.val := by
  obtain ⟨lower, _, before⟩ := WP.spec_imp_exists
    (subtract_exact charge (small N positive 1#u64) (by
      simpa only [small_value, one_limb] using nonzero))
  simp only [small_value, one_limb] at before
  have boundary := full_value N
  have charge_bound := denote_bound charge
  have ordered : denote lower ≤ denote (full N) := by omega
  obtain ⟨old, _, after⟩ := WP.spec_imp_exists (subtract_exact (full N) lower ordered)
  exact ⟨old, by omega⟩

private theorem below_capacity_witness (N : Std.Usize) (charge : reference.Register N) :
    ∃ old : reference.Register N, denote old + denote charge + 1 = radix ^ N.val := by
  have boundary := full_value N
  have charge_bound := denote_bound charge
  have ordered : denote charge ≤ denote (full N) := by omega
  obtain ⟨old, _, arithmetic⟩ := WP.spec_imp_exists (subtract_exact (full N) charge ordered)
  exact ⟨old, by omega⟩

private theorem source_charge :
    ∃ charge, slab_charge zeros jump zeroRates (storedDuration 1#u64) 3#usize = ok (.Ok charge) ∧
      denote charge = 2 ^ 4297 := by
  obtain ⟨charge, called, arithmetic, _⟩ :=
    slab_charge_success zeros jump zeroRates (storedDuration 1#u64) 3#usize jump_admitted
  change denote charge = chargeNumerator zeros jump zeroRates (storedDuration 1#u64).bits at arithmetic
  exact ⟨charge, called, arithmetic.trans jump_charge_numerator⟩

private theorem minimum_elapsed : Word.magnitude (storedDuration 1#u64).bits = 1 := by
  rw [minimum_duration.1]
  rfl

private theorem charge_fits : 2 ^ 4297 < radix ^ 132 := by
  obtain ⟨charge, _, arithmetic⟩ := source_charge
  simpa only [arithmetic, width132] using denote_bound charge

private theorem seven_plus_charge_fits : 7 + 2 ^ 4297 < radix ^ 132 := by
  calc
    7 + 2 ^ 4297 < 2 ^ 4297 + 2 ^ 4297 := Nat.add_lt_add_right (by norm_num) _
    _ = 2 ^ 4298 := by rw [show 4298 = 4297 + 1 from rfl, pow_succ]; omega
    _ < radix ^ 132 := by
      change 2 ^ 4298 < (2 ^ 64) ^ 132
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem nonzero_prefixes_retained :
    ∃ update, advance_slab zeros jump zeroRates (storedDuration 1#u64) 3#usize
        (small 132#usize (by decide) 7#u64) (small 34#usize (by decide) 11#u64) = ok (.Ok update) ∧
      denote update.charge = 2 ^ 4297 ∧ denote update.radius = 7 + 2 ^ 4297 ∧
      denote update.elapsed = 12 := by
  obtain ⟨update, called, arithmetic⟩ := advance_slab_success zeros jump zeroRates
    (storedDuration 1#u64) 3#usize (small 132#usize (by decide) 7#u64)
    (small 34#usize (by decide) 11#u64) jump_admitted (by
      simpa only [small_value, seven_limb, jump_charge_numerator] using seven_plus_charge_fits) (by
      simp only [small_value, eleven_limb, minimum_elapsed]
      norm_num [radix])
  refine ⟨update, called, ?_, ?_, ?_⟩
  · simpa only [jump_charge_numerator] using arithmetic.1
  · simpa only [small_value, seven_limb, jump_charge_numerator] using arithmetic.2.1
  · simpa only [small_value, eleven_limb, minimum_elapsed] using arithmetic.2.2.1

theorem exact_amount_capacity_refusal :
    ∃ radius : reference.history.AmountRadius,
      denote radius + chargeNumerator zeros jump zeroRates (storedDuration 1#u64).bits = radix ^ 132 ∧
      advance_slab zeros jump zeroRates (storedDuration 1#u64) 3#usize radius
        (small 34#usize (by decide) 0#u64) = ok (.Err (.History 3#usize (.Capacity .FieldAmount))) := by
  obtain ⟨charge, _, arithmetic⟩ := source_charge
  obtain ⟨radius, boundary⟩ := at_capacity_witness 132#usize (by decide) charge (by
    rw [arithmetic]
    exact Nat.pow_le_pow_right (by decide) (by decide : 0 ≤ 4297))
  rw [arithmetic, width132] at boundary
  refine ⟨radius, by simpa only [jump_charge_numerator] using boundary, ?_⟩
  apply amount_refusal _ _ _ _ _ _ _ jump_admitted
  simpa only [jump_charge_numerator] using boundary.ge

theorem exact_elapsed_capacity_after_amount_fit :
    denote (full 34#usize) + Word.magnitude (storedDuration 1#u64).bits = radix ^ 34 ∧
      advance_slab zeros jump zeroRates (storedDuration 1#u64) 3#usize
        (small 132#usize (by decide) 0#u64) (full 34#usize) =
        ok (.Err (.History 3#usize (.Capacity .ElapsedTime))) := by
  have boundary := full_value 34#usize
  change denote (full 34#usize) + 1 = radix ^ 34 at boundary
  refine ⟨by simpa only [minimum_elapsed] using boundary, ?_⟩
  apply elapsed_refusal _ _ _ _ _ _ _ jump_admitted
  · simpa only [small_value, zero_limb, jump_charge_numerator, Nat.zero_add] using charge_fits
  · simpa only [minimum_elapsed] using boundary.ge

theorem simultaneous_capacity_amount_first :
    ∃ radius : reference.history.AmountRadius,
      denote radius + chargeNumerator zeros jump zeroRates (storedDuration 1#u64).bits = radix ^ 132 ∧
      denote (full 34#usize) + Word.magnitude (storedDuration 1#u64).bits = radix ^ 34 ∧
      advance_slab zeros jump zeroRates (storedDuration 1#u64) 3#usize radius (full 34#usize) =
        ok (.Err (.History 3#usize (.Capacity .FieldAmount))) := by
  obtain ⟨charge, _, arithmetic⟩ := source_charge
  obtain ⟨radius, boundary⟩ := at_capacity_witness 132#usize (by decide) charge (by
    rw [arithmetic]
    exact Nat.pow_le_pow_right (by decide) (by decide : 0 ≤ 4297))
  rw [arithmetic, width132] at boundary
  have time_boundary := full_value 34#usize
  change denote (full 34#usize) + 1 = radix ^ 34 at time_boundary
  refine ⟨radius, by simpa only [jump_charge_numerator] using boundary,
    by simpa only [minimum_elapsed] using time_boundary, ?_⟩
  apply amount_refusal _ _ _ _ _ _ _ jump_admitted
  simpa only [jump_charge_numerator] using boundary.ge

theorem immediately_below_amount_capacity_succeeds :
    ∃ radius : reference.history.AmountRadius, ∃ update,
      advance_slab zeros jump zeroRates (storedDuration 1#u64) 3#usize radius
        (small 34#usize (by decide) 0#u64) = ok (.Ok update) ∧
      denote update.radius + 1 = radix ^ 132 ∧ denote update.elapsed = 1 := by
  obtain ⟨charge, _, charge_arithmetic⟩ := source_charge
  obtain ⟨radius, boundary⟩ := below_capacity_witness 132#usize charge
  rw [charge_arithmetic, width132] at boundary
  obtain ⟨update, called, arithmetic⟩ := advance_slab_success zeros jump zeroRates
    (storedDuration 1#u64) 3#usize radius (small 34#usize (by decide) 0#u64)
    jump_admitted (by
      rw [jump_charge_numerator]
      exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) boundary) (by
      simp only [small_value, zero_limb, minimum_elapsed]
      norm_num [radix])
  refine ⟨radius, update, called, ?_, ?_⟩
  · rw [arithmetic.2.1, jump_charge_numerator]
    exact boundary
  · simpa only [small_value, zero_limb, minimum_elapsed, Nat.zero_add] using arithmetic.2.2.1

private def signedRates : Array Std.U64 2#usize :=
  Array.make 2#usize [13830554455654793216#u64, 4611686018427387904#u64]

private theorem signed_zero_duration : (storedDuration 9223372036854775808#u64).bits =
    9223372036854775808#u64 ∧ Duration.Valid (storedDuration 9223372036854775808#u64) :=
  duration_valid _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])

private theorem signed_zero_admitted :
    Admitted zeros zeros signedRates (storedDuration 9223372036854775808#u64) := by
  have finite : FiniteNodes zeros := by
    intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [zeros, Word.exponent]
  refine ⟨rfl, by decide, by decide, finite, finite, ?_, signed_zero_duration.2⟩
  intro index
  fin_cases index <;> decide

private theorem signed_zero_charge_numerator :
    chargeNumerator zeros zeros signedRates (storedDuration 9223372036854775808#u64).bits = 0 := by
  obtain ⟨charge, _, arithmetic, lattice⟩ := slab_charge_success zeros zeros signedRates
    (storedDuration 9223372036854775808#u64) 4#usize signed_zero_admitted
  change denote charge = chargeNumerator zeros zeros signedRates
    (storedDuration 9223372036854775808#u64).bits at arithmetic
  have norm (endpoint : PolygonEndpoint) :
      partialNorm zeros zeros signedRates 9223372036854775808#u64 endpoint 3 = 0 := by
    cases endpoint <;> norm_num [partialNorm, Finset.sum_range_succ, cellWords, endpointNodes,
      zeros, rationalResidual, rational_zero, rational_negative_zero]
  rw [signed_zero_duration.1] at lattice
  change radiusValue charge = (partialNorm zeros zeros signedRates 9223372036854775808#u64 .Start 3 +
    partialNorm zeros zeros signedRates 9223372036854775808#u64 .Finish 3) / 2 at lattice
  rw [norm .Start, norm .Finish] at lattice
  have exact_value : (denote charge : ℚ) = 0 := by
    have divisor : (2 : ℚ) ^ 4297 ≠ 0 := by positivity
    simpa only [radiusValue, zero_add, zero_div, div_eq_zero_iff, divisor, or_false] using lattice
  have numeral : denote charge = 0 := by exact_mod_cast exact_value
  exact arithmetic.symm.trans numeral

theorem signed_rates_negative_zero_keep_prefixes :
    (storedDuration 9223372036854775808#u64).bits = 9223372036854775808#u64 ∧
      ∃ update, advance_slab zeros zeros signedRates (storedDuration 9223372036854775808#u64) 4#usize
          (small 132#usize (by decide) 7#u64) (small 34#usize (by decide) 11#u64) = ok (.Ok update) ∧
        denote update.charge = 0 ∧ denote update.radius = 7 ∧ denote update.elapsed = 11 := by
  have time : Word.magnitude (storedDuration 9223372036854775808#u64).bits = 0 := by
    rw [signed_zero_duration.1]
    exact Word.signed_zeros_admitted.2.2.2
  refine ⟨signed_zero_duration.1, ?_⟩
  obtain ⟨update, called, arithmetic⟩ := advance_slab_success zeros zeros signedRates
    (storedDuration 9223372036854775808#u64) 4#usize (small 132#usize (by decide) 7#u64)
    (small 34#usize (by decide) 11#u64) signed_zero_admitted (by
      simp only [small_value, seven_limb, signed_zero_charge_numerator, Nat.add_zero]
      norm_num [radix]) (by
      simp only [small_value, eleven_limb, time, Nat.add_zero]
      norm_num [radix])
  refine ⟨update, called, ?_, ?_, ?_⟩
  · simpa only [signed_zero_charge_numerator] using arithmetic.1
  · simpa only [small_value, seven_limb, signed_zero_charge_numerator, Nat.add_zero] using arithmetic.2.1
  · simpa only [small_value, eleven_limb, time, Nat.add_zero] using arithmetic.2.2.1

end Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.nonzero_prefixes_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.nonzero_prefixes_retained

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.exact_amount_capacity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.exact_amount_capacity_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.exact_elapsed_capacity_after_amount_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.exact_elapsed_capacity_after_amount_fit

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.simultaneous_capacity_amount_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.simultaneous_capacity_amount_first

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.immediately_below_amount_capacity_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.immediately_below_amount_capacity_succeeds

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.signed_rates_negative_zero_keep_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdateRegressions.signed_rates_negative_zero_keep_prefixes
