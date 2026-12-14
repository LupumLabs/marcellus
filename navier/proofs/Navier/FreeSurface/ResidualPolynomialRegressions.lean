import Navier.FreeSurface.ResidualPolynomial

/-! Source equations and finite coefficient controls for residual helpers. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic
open Navier.FreeSurface.ResidualPolynomial

namespace Navier.FreeSurface.ResidualPolynomialRegressions

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

attribute [local irreducible] natValue signedValue stored coefficient

def zeroWords : Array Std.I64 8#usize := Array.repeat 8#usize 0#i64

def minWords : Array Std.I64 8#usize :=
  Array.make 8#usize [(-9223372036854775808)#i64, 0#i64, 0#i64, 0#i64,
    0#i64, 0#i64, 0#i64, 0#i64] (by decide)

def unitDenominator : Denominator := ⟨1, by decide⟩

theorem unit_denominator_rat : (unitDenominator.val : ℚ) = 1 := by
  change ((1 : Nat) : ℚ) = 1
  exact Nat.cast_one

def degreeSevenWords : Array Std.I64 8#usize :=
  Array.make 8#usize [0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 1#i64] (by decide)

def fourthDenominator : Denominator :=
  denominatorPrimitive (denominatorPrimitive (denominatorPrimitive (denominatorPrimitive auxiliaryDenominator)))

def highNatural : Natural :=
  ⟨(Array.repeat 64#usize 0#u64).set 63#usize 9223372036854775808#u64⟩

def highSigned : Signed := ⟨false, highNatural⟩

def negativeZero : Signed := ⟨true, free_surface.residual.arithmetic.Signed.ZERO.magnitude⟩

theorem negative_zero_value : signedValue negativeZero = 0 :=
  signed_value_zero negativeZero zero_magnitude

theorem negative_zero_noncanonical : ¬Canonical negativeZero := by
  intro canonical
  have impossible : true = false := canonical zero_magnitude
  contradiction

theorem high_natural_value : natValue highNatural = 2 ^ 63 * Navier.SourceProofs.Inventory.radix ^ 63 := by
  let empty := Array.repeat 64#usize 0#u64
  have weighted := Navier.SourceProofs.Accumulation.value_set_weight empty 63#usize
    9223372036854775808#u64 64 (by decide) (by decide)
  have empty_value : Navier.SourceProofs.Inventory.value empty.val 64 = 0 :=
    Navier.SourceProofs.Tolerance.value_repeat_zero 64 (by decide)
  have empty_word : empty.val[63]!.val = 0 := by simp [empty, Array.repeat]
  simp only [show (63#usize : Std.Usize).val = 63 from rfl, empty_word, zero_mul,
    Nat.add_zero, empty_value, Nat.zero_add,
    show (9223372036854775808#u64 : Std.U64).val = 2 ^ 63 from rfl] at weighted
  simpa only [natValue, highNatural, Navier.SourceProofs.Arithmetic.denote,
    show (64#usize : Std.Usize).val = 64 from rfl, empty] using weighted

theorem high_signed_value : signedValue highSigned = (2 ^ 63 * Navier.SourceProofs.Inventory.radix ^ 63 : Nat) := by
  simp only [highSigned, signedValue, Bool.false_eq_true, ↓reduceIte, high_natural_value]

theorem high_double_capacity :
    ((signedValue highSigned) * 2).natAbs = capacity := by
  rw [high_signed_value]
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  change (2 ^ 63 * Navier.SourceProofs.Inventory.radix ^ 63) * 2 = Navier.SourceProofs.Inventory.radix ^ 64
  change (2 ^ 63 * (2 ^ 64) ^ 63) * 2 ^ 1 = (2 ^ 64) ^ 64
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]

private theorem positive_unit : ∃ x : Signed, Canonical x ∧ signedValue x = 1 := by
  obtain ⟨magnitude, _, value⟩ := spec_imp_exists (natural_spec 1#u64)
  obtain ⟨x, _, canonical, exact_value⟩ := spec_imp_exists (positive_spec magnitude)
  refine ⟨x, canonical, ?_⟩
  simpa only [value, show (1#u64 : Std.U64).val = 1 from rfl, Nat.cast_one] using exact_value

private theorem single_polynomial (index : Std.Usize) (inside : index.val < 12) :
    ∃ input, MagnitudeBound input 1 ∧
      ∀ i, coefficient input i = if index.val = i then 1 else 0 := by
  obtain ⟨one, _, one_value⟩ := positive_unit
  refine ⟨replace zero index one,
    magnitude_replace zero index one 1 (zero_magnitude_bound 1) (by rw [one_value]; decide), ?_⟩
  intro i
  rw [coefficient_replace_formula]
  by_cases same : index.val = i
  · simp only [if_pos same, if_pos (by omega : i < 12), one_value]
  · simp only [if_neg same, zero_coefficient]

private theorem linear_polynomial : ∃ input, MagnitudeBound input 1 ∧
    ∀ i, coefficient input i = if i < 2 then 1 else 0 := by
  obtain ⟨one, _, one_value⟩ := positive_unit
  refine ⟨replace (replace zero 0#usize one) 1#usize one,
    magnitude_replace _ 1#usize one 1
      (magnitude_replace zero 0#usize one 1 (zero_magnitude_bound 1) (by rw [one_value]; decide))
      (by rw [one_value]; decide), ?_⟩
  intro i
  by_cases at_zero : i = 0
  · subst i
    norm_num [coefficient_replace_formula, one_value]
  · by_cases at_one : i = 1
    · subst i
      norm_num [coefficient_replace_formula, one_value]
    · simp only [coefficient_replace_formula, show (0#usize : Std.Usize).val = 0 from rfl,
        show (1#usize : Std.Usize).val = 1 from rfl, if_neg (Ne.symm at_zero),
        if_neg (Ne.symm at_one), if_neg (by omega : ¬i < 2), zero_coefficient]

set_option exponentiation.threshold 8192 in
private theorem unit_primitive_fits : 11 * 1 * primitiveLcm < capacity := by
  norm_num [primitiveLcm, capacity, Navier.SourceProofs.Inventory.radix]

set_option exponentiation.threshold 8192 in
private theorem three_below_capacity : 3 < capacity := by
  norm_num [capacity, Navier.SourceProofs.Inventory.radix]

theorem i64_min_cast : wordValue (IScalar.hcast .U64 ((-9223372036854775808)#i64)) = -(2 ^ 63) := by
  rw [show wordValue (IScalar.hcast .U64 ((-9223372036854775808)#i64)) =
      ((-9223372036854775808)#i64).val from signed_word_cast _]
  norm_num

theorem exact_lcm_factors :
    List.map (fun i => primitiveLcm / (i + 1)) (List.range 11) =
      [27720, 13860, 9240, 6930, 5544, 4620, 3960, 3465, 3080, 2772, 2520] := by
  norm_num [primitiveLcm, List.range_succ]

theorem exact_lcm_source_factors (i : Nat) (small : i < 11) :
    ∃ (index next : Std.Usize) (divisor factor : Std.U64),
      index.val = i ∧ index + 1#usize = ok next ∧
      UScalar.cast .U64 index + 1#u64 = ok divisor ∧
      free_surface.residual.PRIMITIVE_LCM / divisor = ok factor ∧
      factor.val * (i + 1) = primitiveLcm := by
  let index := Std.Usize.ofNat i (by scalar_tac)
  have index_value : index.val = i := by simp [index]
  obtain ⟨next, divisor, factor, advanced, _, divisor_call, _, factor_call, factor_value⟩ :=
    primitive_index index (by omega)
  refine ⟨index, next, divisor, factor, index_value, advanced, divisor_call, factor_call, ?_⟩
  rw [factor_value, index_value]
  exact primitive_lcm_divisible i small

theorem zero_source : ∃ out,
    free_surface.residual.Polynomial.zero = ok out ∧ AllCanonical out ∧
      rational out auxiliaryDenominator = 0 :=
  ⟨zero, zero_equation, zero_canonical, zero_rational auxiliaryDenominator⟩

theorem all_zero_auxiliary_source : ∃ out,
    free_surface.residual.Polynomial.auxiliary zeroWords = ok out ∧ AllCanonical out ∧
      rational out auxiliaryDenominator = 0 := by
  obtain ⟨out, called, canonical, values⟩ := spec_imp_exists (auxiliary_spec zeroWords)
  refine ⟨out, called, canonical, ?_⟩
  apply Polynomial.ext
  intro i
  rw [rational_coefficient, values]
  have word_zero : wordsCoefficient zeroWords i = 0 := by
    unfold wordsCoefficient
    split
    · simp only [zeroWords, arrayEntry, Array.repeat, List.getElem_replicate]
      norm_num
    · rfl
  simp only [word_zero, Int.cast_zero, zero_div, Polynomial.coeff_zero]

theorem i64_min_auxiliary_source : ∃ out,
    free_surface.residual.Polynomial.auxiliary minWords = ok out ∧ AllCanonical out ∧
      coefficient out 0 = -(2 ^ 63) ∧
      (rational out auxiliaryDenominator).natDegree ≤ 7 := by
  obtain ⟨out, called, canonical, values⟩ := spec_imp_exists (auxiliary_spec minWords)
  refine ⟨out, called, canonical, ?_, auxiliary_rational_degree minWords out values auxiliaryDenominator⟩
  rw [values]
  norm_num [wordsCoefficient, minWords, arrayEntry, Array.make]

theorem degree_ten_to_eleven_source : ∃ input out,
    free_surface.residual.Polynomial.primitive input false = ok (.Ok out) ∧
      coefficient input 10 = 1 ∧ coefficient out 11 = 2520 ∧
      (rational out (denominatorPrimitive unitDenominator)).natDegree = 11 := by
  obtain ⟨input, input_bound, values⟩ := single_polynomial 10#usize (by decide)
  have input_top : coefficient input 11 = 0 := by
    norm_num [values]
  have input_ten : coefficient input 10 = 1 := by
    norm_num [values]
  obtain ⟨out, called, exact_output, _⟩ :=
    primitive_success_of_magnitude input false 1 input_top input_bound unit_primitive_fits
  have out_top : coefficient out 11 = 2520 := by
    have top := exact_output.2.2 10 (by decide)
    norm_num [primitiveTerm, input_ten, primitiveLcm] at top
    exact top
  refine ⟨input, out, called, input_ten, out_top, ?_⟩
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (rational_degree _ _)
  rw [rational_coefficient, out_top]
  exact div_ne_zero (by norm_num)
    (by exact_mod_cast Nat.ne_of_gt (denominatorPrimitive unitDenominator).property)

theorem omitted_top_degree_source_refusal : ∃ input,
    coefficient input 11 = 1 ∧
      free_surface.residual.Polynomial.primitive input false = ok (.Err (.ArithmeticCapacity .Primitive)) ∧
      free_surface.residual.Polynomial.primitive input true = ok (.Err (.ArithmeticCapacity .Primitive)) := by
  obtain ⟨one, _, one_value⟩ := positive_unit
  let input := replace zero 11#usize one
  have input_top : coefficient input 11 = 1 := by
    norm_num [input, coefficient_replace_formula, one_value]
  have nonzero : natValue (stored input ⟨11, by decide⟩).magnitude ≠ 0 := by
    intro magnitude_zero
    have empty : coefficient input 11 = 0 := by
      rw [coefficient_inside _ _ (by decide)]
      exact signed_value_zero _ magnitude_zero
    omega
  exact ⟨input, input_top, primitive_top_refusal input false nonzero,
    primitive_top_refusal input true nonzero⟩

theorem nonconstant_forward_backward_source : ∃ input forward backward,
    free_surface.residual.Polynomial.primitive input false = ok (.Ok forward) ∧
      free_surface.residual.Polynomial.primitive input true = ok (.Ok backward) ∧
      rational input unitDenominator = Polynomial.C 1 + Polynomial.monomial 1 1 ∧
      rational forward (denominatorPrimitive unitDenominator) =
        Polynomial.monomial 1 1 + Polynomial.monomial 2 (1 / 2) ∧
      rational backward (denominatorPrimitive unitDenominator) =
        Polynomial.C (3 / 2) - Polynomial.monomial 1 1 - Polynomial.monomial 2 (1 / 2) := by
  obtain ⟨input, input_bound, values⟩ := linear_polynomial
  have input_top : coefficient input 11 = 0 := by
    norm_num [values]
  have input_poly : rational input unitDenominator = Polynomial.C 1 + Polynomial.monomial 1 1 := by
    simp only [rational, rationalNumerator, unit_denominator_rat, div_one]
    norm_num [Finset.sum_range_succ, values]
  obtain ⟨forward, forward_call, _, _⟩ :=
    primitive_success_of_magnitude input false 1 input_top input_bound unit_primitive_fits
  obtain ⟨backward, backward_call, _, _⟩ :=
    primitive_success_of_magnitude input true 1 input_top input_bound unit_primitive_fits
  refine ⟨input, forward, backward, forward_call, backward_call, input_poly, ?_, ?_⟩
  · rw [primitive_forward_success input forward unitDenominator forward_call, input_poly]
    norm_num [Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_add,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_C,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_one,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_monomial]
  · rw [primitive_backward_success input backward unitDenominator backward_call, input_poly]
    norm_num [Navier.Semantics.FreeSurfacePolynomialDenotation.backwardRat,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_add,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_C,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_one,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_monomial]
    ring

theorem degree_seven_to_eleven_after_four_source : ∃ p0 p1 p2 p3 p4,
    free_surface.residual.Polynomial.auxiliary degreeSevenWords = ok p0 ∧
      free_surface.residual.Polynomial.primitive p0 false = ok (.Ok p1) ∧
      free_surface.residual.Polynomial.primitive p1 false = ok (.Ok p2) ∧
      free_surface.residual.Polynomial.primitive p2 true = ok (.Ok p3) ∧
      free_surface.residual.Polynomial.primitive p3 true = ok (.Ok p4) ∧
      coefficient p0 7 = 1 ∧ coefficient p4 11 = 74550012768000 ∧
      (rational p4 fourthDenominator).natDegree = 11 := by
  obtain ⟨p0, auxiliary_call, _, values⟩ := spec_imp_exists (auxiliary_spec degreeSevenWords)
  have bound0 : MagnitudeBound p0 (iterationBound 0) := by
    simpa only [iterationBound, pow_zero, one_mul] using auxiliary_magnitude degreeSevenWords p0 values
  have degree0 : ∀ i, 7 < i → coefficient p0 i = 0 := by
    intro i after
    rw [values, words_coefficient_outside _ _ (by omega)]
  obtain ⟨p1, call1, exact1, bound1⟩ := primitive_success_of_magnitude p0 false (iterationBound 0)
    (degree0 11 (by decide)) bound0 (iteration_bound_fits 0 (by decide))
  rw [iteration_bound_step] at bound1
  have degree1 := primitive_coefficient_degree p0 p1 false 7 degree0 exact1
  obtain ⟨p2, call2, exact2, bound2⟩ := primitive_success_of_magnitude p1 false (iterationBound 1)
    (degree1 11 (by decide)) bound1 (iteration_bound_fits 1 (by decide))
  rw [iteration_bound_step] at bound2
  have degree2 := primitive_coefficient_degree p1 p2 false 8 degree1 exact2
  obtain ⟨p3, call3, exact3, bound3⟩ := primitive_success_of_magnitude p2 true (iterationBound 2)
    (degree2 11 (by decide)) bound2 (iteration_bound_fits 2 (by decide))
  rw [iteration_bound_step] at bound3
  have degree3 := primitive_coefficient_degree p2 p3 true 9 degree2 exact3
  obtain ⟨p4, call4, exact4, _⟩ := primitive_success_of_magnitude p3 true (iterationBound 3)
    (degree3 11 (by decide)) bound3 (iteration_bound_fits 3 (by decide))
  have leading0 : coefficient p0 7 = 1 := by
    rw [values]
    norm_num [wordsCoefficient, degreeSevenWords, arrayEntry, Array.make]
  have leading1 : coefficient p1 8 = 3465 := by
    have last := exact1.2.2 7 (by decide)
    norm_num [primitiveTerm, primitiveLcm, leading0] at last
    exact last
  have leading2 : coefficient p2 9 = 10672200 := by
    have last := exact2.2.2 8 (by decide)
    norm_num [primitiveTerm, primitiveLcm, leading1] at last
    exact last
  have leading3 : coefficient p3 10 = -29583338400 := by
    have last := exact3.2.2 9 (by decide)
    norm_num [primitiveTerm, primitiveLcm, leading2] at last
    exact last
  have leading4 : coefficient p4 11 = 74550012768000 := by
    have last := exact4.2.2 10 (by decide)
    norm_num [primitiveTerm, primitiveLcm, leading3] at last
    exact last
  refine ⟨p0, p1, p2, p3, p4, auxiliary_call, call1, call2, call3, call4, leading0, leading4, ?_⟩
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (rational_degree _ _)
  rw [rational_coefficient, leading4]
  exact div_ne_zero (by norm_num) (by exact_mod_cast Nat.ne_of_gt fourthDenominator.property)

theorem add_scaled_success (stage : Stage) : ∃ input factor out,
    natValue factor = 2 ∧ coefficient input 0 = 1 ∧
      free_surface.residual.Polynomial.add_scaled input input factor false stage = ok (.Ok (), out) ∧
      AllCanonical out ∧ ∀ i, coefficient out i = 3 * coefficient input i := by
  obtain ⟨input, input_bound, values⟩ := single_polynomial 0#usize (by decide)
  obtain ⟨factor, _, factor_value⟩ := spec_imp_exists (natural_spec 2#u64)
  have factor_two : natValue factor = 2 := by simpa using factor_value
  have input_zero : coefficient input 0 = 1 := by
    norm_num [values]
  have term_bound (i : Nat) : (scaledTerm input factor i).natAbs ≤ 2 := by
    simp only [scaledTerm, Int.natAbs_mul, Int.natAbs_natCast, factor_two]
    have bounded := input_bound i
    omega
  have sum_bound (i : Nat) : (scaledCoefficient input input factor false i).natAbs ≤ 3 := by
    change (coefficient input i + scaledTerm input factor i).natAbs ≤ 3
    have triangle := Int.natAbs_add_le (coefficient input i) (scaledTerm input factor i)
    have bounded := input_bound i
    have term_bounded := term_bound i
    omega
  obtain ⟨⟨reply, out⟩, called, meaning⟩ := spec_imp_exists (add_scaled_spec input input factor false stage)
  cases reply with
  | Err error =>
    obtain ⟨_, i, _, _, failed⟩ := meaning
    have term_bounded := term_bound i
    have sum_bounded := sum_bound i
    have large := three_below_capacity
    rcases failed with failed | failed <;> omega
  | Ok payload =>
    cases payload
    obtain ⟨canonical, values⟩ := prefix_complete input input factor false out meaning
    refine ⟨input, factor, out, factor_two, input_zero, called, canonical, fun i => ?_⟩
    rw [values]
    simp only [scaledCoefficient, Bool.false_eq_true, ↓reduceIte, scaledTerm, factor_two]
    ring

theorem signed_cancellation_source (stage : Stage) : ∃ input out,
    coefficient input 0 = 1 ∧
      free_surface.residual.Polynomial.subtract input input stage = ok (.Ok out) ∧
      AllCanonical out ∧ rational out unitDenominator = 0 := by
  obtain ⟨input, _, values⟩ := single_polynomial 0#usize (by decide)
  have input_zero : coefficient input 0 = 1 := by
    norm_num [values]
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualPolynomial.subtract_spec input input stage)
  cases reply with
  | Err error =>
    obtain ⟨_, i, _, failed⟩ := meaning
    simp only [sub_self, Int.natAbs_zero] at failed
    have positive := capacity_positive
    omega
  | Ok out =>
    refine ⟨input, out, input_zero, called, meaning.1, ?_⟩
    apply Polynomial.ext
    intro i
    rw [rational_coefficient, meaning.2 i]
    simp

theorem add_scaled_nonempty_prefix_refusal (stage : Stage) : ∃ initial other factor out,
    natValue factor = 2 ∧ coefficient initial 0 = 1 ∧ coefficient out 0 = 3 ∧
      free_surface.residual.Polynomial.add_scaled initial other factor false stage =
        ok (.Err (.ArithmeticCapacity stage), out) ∧
      CompletedPrefix initial other factor false 1 out ∧
      (∀ j : Fin 12, 1 ≤ j.val → stored out j = stored initial j) ∧
      stored out ⟨2, by decide⟩ = negativeZero ∧ ¬Canonical (stored out ⟨2, by decide⟩) := by
  obtain ⟨one, _, one_value⟩ := positive_unit
  obtain ⟨factor, _, factor_value⟩ := spec_imp_exists (natural_spec 2#u64)
  have factor_two : natValue factor = 2 := by simpa using factor_value
  let initial := replace (replace zero 0#usize one) 2#usize negativeZero
  let other := replace (replace zero 0#usize one) 1#usize highSigned
  have initial_zero : coefficient initial 0 = 1 := by
    norm_num [initial, coefficient_replace_formula, zero_coefficient, one_value]
  have wanted_zero : scaledCoefficient initial other factor false 0 = 3 := by
    norm_num [scaledCoefficient, scaledTerm, initial, other, coefficient_replace_formula,
      zero_coefficient, one_value, factor_two]
  have wanted_one : (scaledCoefficient initial other factor false 1).natAbs = capacity := by
    simpa only [scaledCoefficient, Bool.false_eq_true, ↓reduceIte, scaledTerm, initial, other,
      coefficient_replace_formula, show (0#usize : Std.Usize).val = 0 from rfl,
      show (1#usize : Std.Usize).val = 1 from rfl,
      show (2#usize : Std.Usize).val = 2 from rfl, zero_coefficient, factor_two,
      if_pos (by decide : (1 : Nat) < 12), if_pos rfl, if_neg (by decide : (0 : Nat) ≠ 1),
      if_neg (by decide : (2 : Nat) ≠ 1), zero_add,
      show ((2 : Nat) : Int) = 2 from rfl] using high_double_capacity
  have safe (i : Nat) (small : i < 12) (different : i ≠ 1) :
      (scaledTerm other factor i).natAbs < capacity ∧
      (scaledCoefficient initial other factor false i).natAbs < capacity := by
    have capacity_large := three_below_capacity
    interval_cases i <;> norm_num [scaledTerm, scaledCoefficient, initial, other,
      coefficient_replace_formula, zero_coefficient, one_value, negative_zero_value, factor_two] <;>
      omega
  obtain ⟨⟨reply, out⟩, called, meaning⟩ := spec_imp_exists
    (add_scaled_spec initial other factor false stage)
  cases reply with
  | Ok payload =>
    have exact_value := (prefix_complete initial other factor false out meaning).2 1
    have bounded := coefficient_bound out 1
    rw [exact_value, wanted_one] at bounded
    omega
  | Err error =>
    obtain ⟨same_stage, count, small, completed, failed⟩ := meaning
    have at_one : count = 1 := by
      by_contra different
      obtain ⟨term_small, sum_small⟩ := safe count small different
      rcases failed with failed | failed <;> omega
    subst count
    have output_zero : coefficient out 0 = 3 := by
      have first := completed ⟨0, by decide⟩
      simp only [if_pos (by decide : (0 : Nat) < 1)] at first
      exact first.2.trans wanted_zero
    have untouched (j : Fin 12) (after : 1 ≤ j.val) : stored out j = stored initial j := by
      simpa only [if_neg (by omega : ¬j.val < 1)] using completed j
    have initial_two : stored initial ⟨2, by decide⟩ = negativeZero := by
      simpa only [initial, show (2#usize : Std.Usize).val = 2 from rfl] using
        stored_replace_same (replace zero 0#usize one) 2#usize negativeZero (by decide)
    have output_two : stored out ⟨2, by decide⟩ = negativeZero :=
      (untouched ⟨2, by decide⟩ (by decide)).trans initial_two
    rw [same_stage] at called
    refine ⟨initial, other, factor, out, factor_two, initial_zero, output_zero, called,
      completed, untouched, output_two, ?_⟩
    rw [output_two]
    exact negative_zero_noncanonical

end
end Navier.FreeSurface.ResidualPolynomialRegressions
