import Navier.FreeSurface.ResidualMomentIntegral
import Navier.FreeSurface.ResidualPolynomialRegressions

/-! Source-call controls for full spatial moments and both affine-time phases. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualMoment Navier.FreeSurface.ResidualMomentIntegral
open Navier.FreeSurface.ResidualPolynomialRegressions

namespace Navier.FreeSurface.ResidualMomentRegressions

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

attribute [local irreducible] natValue signedValue coefficient

private theorem signed_literal (word : Std.I64) : ∃ x : Signed, Canonical x ∧ signedValue x = word.val := by
  obtain ⟨x, _, canonical, value⟩ := spec_imp_exists (from_word_spec (IScalar.hcast .U64 word))
  exact ⟨x, canonical, value.trans (signed_word_cast word)⟩

private theorem single_polynomial (index : Std.Usize) (inside : index.val < 12) (x : Signed) :
    ∃ input, MagnitudeBound input (signedValue x).natAbs ∧
      (∀ i, coefficient input i = if index.val = i then signedValue x else 0) ∧
      stored input ⟨index.val, inside⟩ = x := by
  refine ⟨replace zero index x, magnitude_replace zero index x _ (zero_magnitude_bound _) (by rfl), ?_,
    stored_replace_same zero index x inside⟩
  intro i
  rw [coefficient_replace_formula]
  by_cases same : index.val = i
  · simp only [if_pos same, if_pos (by omega : i < 12)]
  · simp only [if_neg same, zero_coefficient]

private theorem linear_polynomial (x y : Signed) (valueX valueY : Int) (bound : Nat)
    (exactX : signedValue x = valueX) (exactY : signedValue y = valueY)
    (boundX : valueX.natAbs ≤ bound) (boundY : valueY.natAbs ≤ bound) :
    ∃ a, MagnitudeBound a bound ∧ ∀ i,
      coefficient a i = if i = 0 then valueX else if i = 1 then valueY else 0 := by
  obtain ⟨base, base_bound, base_values, _⟩ := single_polynomial 0#usize (by decide) x
  have bounded : MagnitudeBound base bound := by
    intro i
    exact (base_bound i).trans (by rw [exactX]; exact boundX)
  refine ⟨replace base 1#usize y,
    magnitude_replace _ _ _ bound bounded (by rw [exactY]; exact boundY), ?_⟩
  intro i
  by_cases at_zero : i = 0
  · subst i
    rw [coefficient_replace_ne base 1#usize y 0 (by decide), base_values]
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, exactX, ↓reduceIte]
  · by_cases at_one : i = 1
    · subst i
      have replaced := coefficient_replace_same base 1#usize y (by decide)
      simpa only [show (1#usize : Std.Usize).val = 1 from rfl, exactY,
        if_neg (by decide : (1 : Nat) ≠ 0), ↓reduceIte] using replaced
    · rw [coefficient_replace_ne base 1#usize y i (by simpa using Ne.symm at_one), base_values]
      simp only [show (0#usize : Std.Usize).val = 0 from rfl,
        if_neg at_zero, if_neg at_one, if_neg (Ne.symm at_zero)]

private theorem four_literals : ∃ pairs : PairArray,
    ∀ slot : Fin 4, signedValue (arrayEntry pairs slot) = slot.val + 1 := by
  obtain ⟨one, _, v1⟩ := signed_literal 1#i64
  obtain ⟨two, _, v2⟩ := signed_literal 2#i64
  obtain ⟨three, _, v3⟩ := signed_literal 3#i64
  obtain ⟨four, _, v4⟩ := signed_literal 4#i64
  change signedValue one = 1 at v1
  change signedValue two = 2 at v2
  change signedValue three = 3 at v3
  change signedValue four = 4 at v4
  refine ⟨Array.make 4#usize [one, two, three, four] (by rfl), ?_⟩
  intro slot
  fin_cases slot <;> norm_num [arrayEntry, Array.make, v1, v2, v3, v4]

set_option exponentiation.threshold 8192 in
private theorem finite_capacity : 1000000 * momentLcm < capacity := by
  norm_num [momentLcm, capacity, Navier.SourceProofs.Inventory.radix]

theorem denominator_twenty_three_source : ∃ a b out,
    coefficient a 11 = 1 ∧ coefficient b 11 = 1 ∧
      free_surface.residual.moment_pair a b = ok (.Ok out) ∧ Canonical out ∧
      signedValue out = 232792560 ∧
      (signedValue out : ℚ) / (momentDenominator unitDenominator unitDenominator).val = 1 / 23 := by
  obtain ⟨one, _, one_value⟩ := signed_literal 1#i64
  change signedValue one = 1 at one_value
  obtain ⟨a, a_bound, a_values, _⟩ := single_polynomial 11#usize (by decide) one
  obtain ⟨b, b_bound, b_values, _⟩ := single_polynomial 11#usize (by decide) one
  have boundA : MagnitudeBound a 1 := by simpa [one_value] using a_bound
  have boundB : MagnitudeBound b 1 := by simpa [one_value] using b_bound
  have fits : 144 * (1 * 1 * momentLcm) < capacity := by have large := finite_capacity; omega
  obtain ⟨out, called, canonical, value⟩ := moment_pair_success_of_bound a b 1 1 boundA boundB fits
  have exact_value : momentNumerator a b = 232792560 := by
    norm_num [momentNumerator, momentRow, momentTerm, a_values, b_values, one_value,
      Finset.sum_range_succ, momentLcm]
  rw [exact_value] at value
  refine ⟨a, b, out, by norm_num [a_values, one_value], by norm_num [b_values, one_value],
    called, canonical, value, ?_⟩
  rw [value]
  simp only [momentDenominator, Nat.cast_mul, unit_denominator_rat]
  norm_num [momentLcm]

theorem exact_moment_divisors :
    List.map (fun n => momentLcm / (n + 1) * (n + 1)) (List.range 23) =
      List.replicate 23 momentLcm := by
  norm_num [momentLcm, List.range_succ, List.replicate_succ]

theorem signed_cancellation_source : ∃ a b out,
    coefficient a 0 = 1 ∧ coefficient a 1 = -2 ∧ coefficient b 0 = 1 ∧
      free_surface.residual.moment_pair a b = ok (.Ok out) ∧ Canonical out ∧ signedValue out = 0 := by
  obtain ⟨one, _, one_value⟩ := signed_literal 1#i64
  obtain ⟨negative, _, negative_value⟩ := signed_literal (-2)#i64
  change signedValue one = 1 at one_value
  change signedValue negative = -2 at negative_value
  obtain ⟨a, a_bound, a_values⟩ := linear_polynomial one negative 1 (-2) 2 one_value negative_value
    (by decide) (by decide)
  obtain ⟨b, b_bound, b_values, _⟩ := single_polynomial 0#usize (by decide) one
  have boundB : MagnitudeBound b 1 := by simpa [one_value] using b_bound
  have fits : 144 * (2 * 1 * momentLcm) < capacity := by have large := finite_capacity; omega
  obtain ⟨out, called, canonical, value⟩ := moment_pair_success_of_bound a b 2 1 a_bound boundB fits
  have exact_value : momentNumerator a b = 0 := by
    norm_num [momentNumerator, momentRow, momentTerm, a_values, b_values, one_value,
      Finset.sum_range_succ, momentLcm]
  exact ⟨a, b, out, by norm_num [a_values], by norm_num [a_values], by norm_num [b_values, one_value],
    called, canonical, value.trans exact_value⟩

theorem all_four_weights_source : ∃ (pairs : PairArray) (out : Signed),
    (∀ slot : Fin 4, signedValue (arrayEntry pairs slot) = slot.val + 1) ∧
      free_surface.residual.accumulate_time_pairs pairs free_surface.residual.arithmetic.Signed.ZERO =
        ok (.Ok out) ∧ Canonical out ∧ signedValue out = 29 := by
  obtain ⟨pairs, values⟩ := four_literals
  have pairs_bound (slot : Fin 4) : (signedValue (arrayEntry pairs slot)).natAbs ≤ 4 := by
    rw [values]
    have small := slot.isLt
    omega
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (accumulate_time_pairs_spec pairs free_surface.residual.arithmetic.Signed.ZERO)
  cases reply with
  | Err error =>
    obtain ⟨_, index, failed⟩ := meaning
    have impossible := weighted_failure_capacity pairs timeWeights _ 4 6 0 pairs_bound
      time_weights_bound (by rw [signed_zero_value]; decide) index failed
    have large := finite_capacity
    norm_num [momentLcm] at large
    omega
  | Ok out =>
    have result := accumulate_time_pairs_success pairs _ out called
    refine ⟨pairs, out, values, called, result.1, ?_⟩
    simpa [signed_zero_value, values] using result.2

private theorem loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (state : α) (out : β)
    (finished : body state = ok (.done out)) : loop body state = ok out := by
  rw [loop.eq_def]
  simp only [finished]

theorem terminal_noncanonical_source (first : Std.Usize) (x : Signed) (a b : Stored)
    (pairs : PairArray) (weights : WeightArray) (a0 a1 b0 b1 : PhaseArray) :
    free_surface.residual.moment_row_loop first x b negativeZero 12#usize = ok (.Ok negativeZero) ∧
      free_surface.residual.moment_pair_loop a b negativeZero 12#usize = ok (.Ok negativeZero) ∧
      free_surface.residual.accumulate_time_pairs_loop pairs negativeZero weights 4#usize = ok (.Ok negativeZero) ∧
      free_surface.residual.time_pair_loop a0 a1 b0 b1 negativeZero 2#usize = ok (.Ok negativeZero) ∧
      ¬Canonical negativeZero := by
  have spatial : ¬(12#usize : Std.Usize) < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL] using lt_irrefl (12#usize : Std.Usize)
  refine ⟨?_, ?_, ?_, ?_, negative_zero_noncanonical⟩
  · unfold free_surface.residual.moment_row_loop
    apply loop_done
    simp only [free_surface.residual.moment_row_loop.body, if_neg spatial]
  · unfold free_surface.residual.moment_pair_loop
    apply loop_done
    simp only [free_surface.residual.moment_pair_loop.body, if_neg spatial]
  · unfold free_surface.residual.accumulate_time_pairs_loop
    apply loop_done
    simp only [free_surface.residual.accumulate_time_pairs_loop.body,
      if_neg (lt_irrefl (4#usize : Std.Usize))]
  · unfold free_surface.residual.time_pair_loop
    apply loop_done
    simp only [free_surface.residual.time_pair_loop.body,
      if_neg (lt_irrefl (2#usize : Std.Usize))]

def fullNatural : Natural := ⟨Array.repeat 64#usize 18446744073709551615#u64⟩

def nearlyFull : Signed := ⟨false, fullNatural⟩

private theorem maximum_prefix (words : List Std.U64) (count : Nat)
    (digits : ∀ index < count, words[index]!.val + 1 = Navier.SourceProofs.Inventory.radix) :
    Navier.SourceProofs.Inventory.value words count + 1 = Navier.SourceProofs.Inventory.radix ^ count := by
  induction count with
  | zero => simp only [Navier.SourceProofs.Inventory.value_zero, pow_zero, Nat.zero_add]
  | succ count induction =>
    have before := induction (fun index inside => digits index (by omega))
    have last := digits count (Nat.lt_succ_self count)
    rw [Navier.SourceProofs.Inventory.value_succ]
    calc
      _ = (Navier.SourceProofs.Inventory.value words count + 1) +
          words[count]!.val * Navier.SourceProofs.Inventory.radix ^ count := by omega
      _ = Navier.SourceProofs.Inventory.radix ^ count +
          words[count]!.val * Navier.SourceProofs.Inventory.radix ^ count := by rw [before]
      _ = (words[count]!.val + 1) * Navier.SourceProofs.Inventory.radix ^ count := by ring
      _ = Navier.SourceProofs.Inventory.radix ^ (count + 1) := by rw [last, pow_succ]; ring

theorem nearly_full_value : signedValue nearlyFull = (capacity : Int) - 1 := by
  have full : natValue fullNatural + 1 = capacity := by
    unfold natValue fullNatural Navier.SourceProofs.Arithmetic.denote capacity
    apply maximum_prefix
    intro index inside
    change (List.replicate 64 18446744073709551615#u64)[index]!.val + 1 = _
    rw [getElem!_pos _ _ (by simpa using inside)]
    simp only [List.getElem_replicate]
    rfl
  have value : natValue fullNatural = capacity - 1 := by omega
  have capacity_one : 1 ≤ capacity := capacity_positive
  simp only [nearlyFull, signedValue, Bool.false_eq_true, ↓reduceIte, value]
  rw [Nat.cast_sub capacity_one, Nat.cast_one]

private theorem signed_bound (x : Signed) : (signedValue x).natAbs < capacity := by
  rw [signed_value_natAbs]
  simpa only [natValue, capacity, show (64#usize : Std.Usize).val = 64 from rfl] using
    Navier.SourceProofs.Arithmetic.denote_bound x.magnitude

private theorem overflow_nearly_full (term : Int) (positive : 1 ≤ term) :
    capacity ≤ (((capacity : Int) - 1) + term).natAbs := by
  have nonnegative : 0 ≤ ((capacity : Int) - 1) + term := by omega
  apply Int.ofNat_le.mp
  rw [Int.ofNat_natAbs_of_nonneg nonnegative]
  omega

private theorem multiply_value (x y out : Signed)
    (actual : free_surface.residual.arithmetic.Signed.multiply x y = ok (.Ok out)) :
    signedValue out = signedValue x * signedValue y := by
  have correct := signed_multiply_spec x y
  rw [actual] at correct
  exact correct.2

private theorem scale_value (x out : Signed) (word : Std.U64)
    (actual : free_surface.residual.arithmetic.Signed.scale_word x word = ok (.Ok out)) :
    signedValue out = signedValue x * (word.val : Int) := by
  have correct := signed_scale_word_spec x word
  rw [actual] at correct
  exact correct.2

section



private theorem row_product_refusal (x : Signed) (b : Stored) (initial : Signed)
    (failed : free_surface.residual.arithmetic.Signed.multiply x (stored b ⟨0, by decide⟩) = ok (.Err ())) :
    free_surface.residual.moment_row 0#usize x b initial = ok (.Err (.ArithmeticCapacity .Moment)) := by
  have active : (0#usize : Std.Usize) < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL] using (show (0#usize : Std.Usize) < 12#usize by decide)
  have read : Array.index_usize b.coefficients 0#usize = ok (stored b ⟨0, by decide⟩) := by
    simpa only [stored, arrayEntry, show (0#usize : Std.Usize).val = 0 from rfl] using
      array_read b.coefficients 0#usize (by decide)
  have body : free_surface.residual.moment_row_loop.body 0#usize x b initial 0#usize =
      ok (.done (.Err (.ArithmeticCapacity .Moment))) := by
    simp only [free_surface.residual.moment_row_loop.body, if_pos active, read, bind_tc_ok,
      failed, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.moment_row free_surface.residual.moment_row_loop
  exact loop_done _ _ _ body

private theorem row_scale_refusal (x product : Signed) (b : Stored) (initial : Signed)
    (multiplied : free_surface.residual.arithmetic.Signed.multiply x (stored b ⟨0, by decide⟩) = ok (.Ok product))
    (failed : free_surface.residual.arithmetic.Signed.scale_word product free_surface.residual.MOMENT_LCM =
      ok (.Err ())) :
    free_surface.residual.moment_row 0#usize x b initial = ok (.Err (.ArithmeticCapacity .Moment)) := by
  have active : (0#usize : Std.Usize) < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL] using (show (0#usize : Std.Usize) < 12#usize by decide)
  have read : Array.index_usize b.coefficients 0#usize = ok (stored b ⟨0, by decide⟩) := by
    simpa only [stored, arrayEntry, show (0#usize : Std.Usize).val = 0 from rfl] using
      array_read b.coefficients 0#usize (by decide)
  obtain ⟨sum, divisor, factor, _, sum_call, divisor_call, _, factor_call, factor_value, _, _⟩ :=
    moment_index 0#usize 0#usize (by decide) (by decide)
  have factor_same : factor = free_surface.residual.MOMENT_LCM := by
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add, Nat.div_one] at factor_value
    unfold momentLcm at factor_value
    unfold free_surface.residual.MOMENT_LCM
    scalar_tac
  rw [factor_same] at factor_call
  have body : free_surface.residual.moment_row_loop.body 0#usize x b initial 0#usize =
      ok (.done (.Err (.ArithmeticCapacity .Moment))) := by
    simp only [free_surface.residual.moment_row_loop.body, if_pos active, read, bind_tc_ok,
      multiplied, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch,
      Std.lift, sum_call, divisor_call, factor_call, failed,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.moment_row free_surface.residual.moment_row_loop
  exact loop_done _ _ _ body

private theorem row_add_refusal (x product term : Signed) (b : Stored) (initial : Signed)
    (multiplied : free_surface.residual.arithmetic.Signed.multiply x (stored b ⟨0, by decide⟩) = ok (.Ok product))
    (scaled : free_surface.residual.arithmetic.Signed.scale_word product free_surface.residual.MOMENT_LCM = ok (.Ok term))
    (failed : free_surface.residual.arithmetic.Signed.add initial term = ok (.Err ())) :
    free_surface.residual.moment_row 0#usize x b initial = ok (.Err (.ArithmeticCapacity .Moment)) := by
  have active : (0#usize : Std.Usize) < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL] using (show (0#usize : Std.Usize) < 12#usize by decide)
  have read : Array.index_usize b.coefficients 0#usize = ok (stored b ⟨0, by decide⟩) := by
    simpa only [stored, arrayEntry, show (0#usize : Std.Usize).val = 0 from rfl] using
      array_read b.coefficients 0#usize (by decide)
  obtain ⟨sum, divisor, factor, _, sum_call, divisor_call, _, factor_call, factor_value, _, _⟩ :=
    moment_index 0#usize 0#usize (by decide) (by decide)
  have factor_same : factor = free_surface.residual.MOMENT_LCM := by
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add, Nat.div_one] at factor_value
    unfold momentLcm at factor_value
    unfold free_surface.residual.MOMENT_LCM
    scalar_tac
  rw [factor_same] at factor_call
  have body : free_surface.residual.moment_row_loop.body 0#usize x b initial 0#usize =
      ok (.done (.Err (.ArithmeticCapacity .Moment))) := by
    simp only [free_surface.residual.moment_row_loop.body, if_pos active, read, bind_tc_ok,
      multiplied, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch,
      Std.lift, sum_call, divisor_call, factor_call, scaled, failed,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.moment_row free_surface.residual.moment_row_loop
  exact loop_done _ _ _ body

private theorem weighted_scale_refusal (pairs : PairArray) (initial : Signed)
    (failed : free_surface.residual.arithmetic.Signed.scale_word (arrayEntry pairs ⟨0, by decide⟩) 6#u64 =
      ok (.Err ())) :
    free_surface.residual.accumulate_time_pairs pairs initial = ok (.Err (.ArithmeticCapacity .TimeIntegral)) := by
  have active : (0#usize : Std.Usize) < 4#usize := by decide
  have read : Array.index_usize pairs 0#usize = ok (arrayEntry pairs ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read pairs 0#usize (by decide)
  have weight : Array.index_usize timeWeights 0#usize = ok 6#u64 := by
    simpa [timeWeights, arrayEntry, Array.make] using array_read timeWeights 0#usize (by decide)
  have body : free_surface.residual.accumulate_time_pairs_loop.body pairs timeWeights initial 0#usize =
      ok (.done (.Err (.ArithmeticCapacity .TimeIntegral))) := by
    simp only [free_surface.residual.accumulate_time_pairs_loop.body, if_pos active, read, weight,
      bind_tc_ok, failed, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.accumulate_time_pairs free_surface.residual.accumulate_time_pairs_loop
  exact loop_done _ _ _ body

private theorem weighted_add_refusal (pairs : PairArray) (initial term : Signed)
    (scaled : free_surface.residual.arithmetic.Signed.scale_word (arrayEntry pairs ⟨0, by decide⟩) 6#u64 = ok (.Ok term))
    (failed : free_surface.residual.arithmetic.Signed.add initial term = ok (.Err ())) :
    free_surface.residual.accumulate_time_pairs pairs initial = ok (.Err (.ArithmeticCapacity .TimeIntegral)) := by
  have active : (0#usize : Std.Usize) < 4#usize := by decide
  have read : Array.index_usize pairs 0#usize = ok (arrayEntry pairs ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read pairs 0#usize (by decide)
  have weight : Array.index_usize timeWeights 0#usize = ok 6#u64 := by
    simpa [timeWeights, arrayEntry, Array.make] using array_read timeWeights 0#usize (by decide)
  have body : free_surface.residual.accumulate_time_pairs_loop.body pairs timeWeights initial 0#usize =
      ok (.done (.Err (.ArithmeticCapacity .TimeIntegral))) := by
    simp only [free_surface.residual.accumulate_time_pairs_loop.body, if_pos active, read, weight,
      bind_tc_ok, scaled, failed, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.accumulate_time_pairs free_surface.residual.accumulate_time_pairs_loop
  exact loop_done _ _ _ body

private theorem pair_row_refusal (a b : Stored)
    (failed : free_surface.residual.moment_row 0#usize (stored a ⟨0, by decide⟩) b
      free_surface.residual.arithmetic.Signed.ZERO = ok (.Err (.ArithmeticCapacity .Moment))) :
    free_surface.residual.moment_pair a b = ok (.Err (.ArithmeticCapacity .Moment)) := by
  have active : (0#usize : Std.Usize) < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL] using (show (0#usize : Std.Usize) < 12#usize by decide)
  have read : Array.index_usize a.coefficients 0#usize = ok (stored a ⟨0, by decide⟩) := by
    simpa only [stored, arrayEntry, show (0#usize : Std.Usize).val = 0 from rfl] using
      array_read a.coefficients 0#usize (by decide)
  have body : free_surface.residual.moment_pair_loop.body a b free_surface.residual.arithmetic.Signed.ZERO 0#usize =
      ok (.done (.Err (.ArithmeticCapacity .Moment))) := by
    simp only [free_surface.residual.moment_pair_loop.body, if_pos active, read, bind_tc_ok,
      failed, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.moment_pair free_surface.residual.moment_pair_loop
  exact loop_done _ _ _ body

private theorem time_moment_refusal (a0 a1 b0 b1 : PhaseArray)
    (failed : free_surface.residual.moment_pair (arrayEntry a0 ⟨0, by decide⟩)
      (arrayEntry b0 ⟨0, by decide⟩) = ok (.Err (.ArithmeticCapacity .Moment))) :
    free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Err (.ArithmeticCapacity .Moment)) := by
  have a_read : Array.index_usize a0 0#usize = ok (arrayEntry a0 ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read a0 0#usize (by decide)
  have b_read : Array.index_usize b0 0#usize = ok (arrayEntry b0 ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read b0 0#usize (by decide)
  have body : free_surface.residual.time_pair_loop.body a0 a1 b0 b1
      free_surface.residual.arithmetic.Signed.ZERO 0#usize = ok (.done (.Err (.ArithmeticCapacity .Moment))) := by
    simp only [free_surface.residual.time_pair_loop.body,
      if_pos (show (0#usize : Std.Usize) < 2#usize by decide), a_read, b_read, bind_tc_ok,
      failed, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.time_pair free_surface.residual.time_pair_loop
  exact loop_done _ _ _ body

end

private theorem moment_word_value : free_surface.residual.MOMENT_LCM.val = momentLcm := by
  unfold free_surface.residual.MOMENT_LCM momentLcm
  rfl

private theorem repeated_pairs (x : Signed) : ∃ pairs : PairArray, ∀ slot, arrayEntry pairs slot = x := by
  exact ⟨Array.repeat 4#usize x, fun _ => by simp only [arrayEntry, Array.repeat, List.getElem_replicate]⟩

private theorem cancelling_pairs : ∃ pairs : PairArray,
    arrayEntry pairs ⟨0, by decide⟩ = highSigned ∧
      (∑ i ∈ Finset.range 4, weightedTerm pairs timeWeights i) = 0 := by
  obtain ⟨negative, _, _, value⟩ := spec_imp_exists (negate_spec highSigned)
  refine ⟨Array.make 4#usize [highSigned, negative, negative, free_surface.residual.arithmetic.Signed.ZERO]
    (by rfl), ?_, ?_⟩
  · simp only [arrayEntry, Array.make, List.getElem_cons_zero]
  · rw [weighted_sum]
    simp only [arrayEntry, Array.make, List.getElem_cons_zero, List.getElem_cons_succ, value, signed_zero_value]
    ring

theorem product_refusal_and_propagation_source : ∃ x a b,
    signedValue x = 2 ∧ stored a ⟨0, by decide⟩ = x ∧ stored b ⟨0, by decide⟩ = highSigned ∧
      free_surface.residual.arithmetic.Signed.multiply x (stored b ⟨0, by decide⟩) = ok (.Err ()) ∧
      free_surface.residual.moment_row 0#usize x b free_surface.residual.arithmetic.Signed.ZERO =
        ok (.Err (.ArithmeticCapacity .Moment)) ∧
      free_surface.residual.moment_pair a b = ok (.Err (.ArithmeticCapacity .Moment)) ∧
      free_surface.residual.time_pair (Array.repeat 2#usize a) (Array.repeat 2#usize zero)
        (Array.repeat 2#usize b) (Array.repeat 2#usize zero) = ok (.Err (.ArithmeticCapacity .Moment)) := by
  obtain ⟨two, _, two_value⟩ := signed_literal 2#i64
  change signedValue two = 2 at two_value
  obtain ⟨a, _, _, a_zero⟩ := single_polynomial 0#usize (by decide) two
  simp only [show (0#usize : Std.Usize).val = 0 from rfl] at a_zero
  obtain ⟨b, _, _, b_zero⟩ := single_polynomial 0#usize (by decide) highSigned
  simp only [show (0#usize : Std.Usize).val = 0 from rfl] at b_zero
  have failed : free_surface.residual.arithmetic.Signed.multiply two (stored b ⟨0, by decide⟩) = ok (.Err ()) := by
    apply (signed_multiply_refusal_iff _ _).mpr
    rw [b_zero, two_value, mul_comm, high_double_capacity]
  have row := row_product_refusal two b free_surface.residual.arithmetic.Signed.ZERO failed
  have paired : free_surface.residual.moment_pair a b = ok (.Err (.ArithmeticCapacity .Moment)) := by
    apply pair_row_refusal
    simpa only [a_zero] using row
  refine ⟨two, a, b, two_value, a_zero, b_zero, failed, row, paired, ?_⟩
  apply time_moment_refusal
  simpa only [arrayEntry, Array.repeat, List.getElem_replicate] using paired

theorem scale_refusal_source : ∃ b product,
    coefficient b 0 = 1 ∧
      free_surface.residual.arithmetic.Signed.multiply highSigned (stored b ⟨0, by decide⟩) = ok (.Ok product) ∧
      free_surface.residual.arithmetic.Signed.scale_word product free_surface.residual.MOMENT_LCM = ok (.Err ()) ∧
      free_surface.residual.moment_row 0#usize highSigned b free_surface.residual.arithmetic.Signed.ZERO =
        ok (.Err (.ArithmeticCapacity .Moment)) := by
  obtain ⟨one, _, one_value⟩ := signed_literal 1#i64
  change signedValue one = 1 at one_value
  obtain ⟨b, _, b_values, b_zero⟩ := single_polynomial 0#usize (by decide) one
  simp only [show (0#usize : Std.Usize).val = 0 from rfl] at b_zero
  obtain ⟨product, multiplied⟩ := (signed_multiply_success_iff highSigned (stored b ⟨0, by decide⟩)).mpr
    (by simpa only [b_zero, one_value, mul_one] using signed_bound highSigned)
  have product_value : signedValue product = signedValue highSigned := by
    simpa only [b_zero, one_value, mul_one] using multiply_value _ _ product multiplied
  have doubled : (signedValue highSigned).natAbs * 2 = capacity := by
    simpa only [Int.natAbs_mul, show (2 : Int).natAbs = 2 from rfl] using high_double_capacity
  have failed : free_surface.residual.arithmetic.Signed.scale_word product free_surface.residual.MOMENT_LCM =
      ok (.Err ()) := by
    apply (signed_scale_word_refusal_iff _ _).mpr
    rw [product_value, Int.natAbs_mul, Int.natAbs_natCast, moment_word_value]
    have factor_large : 2 ≤ momentLcm := by decide
    nlinarith only [doubled, Nat.mul_le_mul_left (signedValue highSigned).natAbs factor_large]
  exact ⟨b, product, by norm_num [b_values, one_value], multiplied, failed,
    row_scale_refusal highSigned product b _ multiplied failed⟩

theorem accumulator_refusal_source : ∃ one b product term,
    signedValue one = 1 ∧ coefficient b 0 = 1 ∧
      free_surface.residual.arithmetic.Signed.multiply one (stored b ⟨0, by decide⟩) = ok (.Ok product) ∧
      free_surface.residual.arithmetic.Signed.scale_word product free_surface.residual.MOMENT_LCM = ok (.Ok term) ∧
      free_surface.residual.arithmetic.Signed.add nearlyFull term = ok (.Err ()) ∧
      free_surface.residual.moment_row 0#usize one b nearlyFull = ok (.Err (.ArithmeticCapacity .Moment)) := by
  obtain ⟨one, _, one_value⟩ := signed_literal 1#i64
  change signedValue one = 1 at one_value
  obtain ⟨b, _, b_values, b_zero⟩ := single_polynomial 0#usize (by decide) one
  simp only [show (0#usize : Std.Usize).val = 0 from rfl] at b_zero
  obtain ⟨product, multiplied⟩ := (signed_multiply_success_iff one (stored b ⟨0, by decide⟩)).mpr
    (by simpa only [b_zero, one_value, mul_one] using signed_bound one)
  have product_value : signedValue product = 1 := by
    simpa only [b_zero, one_value, mul_one] using multiply_value _ _ product multiplied
  obtain ⟨term, scaled⟩ := (signed_scale_word_success_iff product free_surface.residual.MOMENT_LCM).mpr (by
    simp only [product_value, one_mul, Int.natAbs_natCast, moment_word_value]
    have large := finite_capacity
    omega)
  have term_value : signedValue term = (momentLcm : Int) := by
    simpa only [product_value, one_mul, moment_word_value] using scale_value product term _ scaled
  have failed : free_surface.residual.arithmetic.Signed.add nearlyFull term = ok (.Err ()) := by
    apply (signed_add_refusal_iff _ _).mpr
    rw [nearly_full_value, term_value]
    exact overflow_nearly_full _ (by norm_num [momentLcm])
  exact ⟨one, b, product, term, one_value, by norm_num [b_values, one_value], multiplied, scaled, failed,
    row_add_refusal one product term b nearlyFull multiplied scaled failed⟩

theorem weighted_scale_refusal_source : ∃ pairs : PairArray,
    arrayEntry pairs ⟨0, by decide⟩ = highSigned ∧
      (∑ i ∈ Finset.range 4, weightedTerm pairs timeWeights i) = 0 ∧
      free_surface.residual.arithmetic.Signed.scale_word (arrayEntry pairs ⟨0, by decide⟩) 6#u64 = ok (.Err ()) ∧
      free_surface.residual.accumulate_time_pairs pairs free_surface.residual.arithmetic.Signed.ZERO =
        ok (.Err (.ArithmeticCapacity .TimeIntegral)) := by
  obtain ⟨pairs, first, cancelled⟩ := cancelling_pairs
  have doubled : (signedValue highSigned).natAbs * 2 = capacity := by
    simpa only [Int.natAbs_mul, show (2 : Int).natAbs = 2 from rfl] using high_double_capacity
  have failed : free_surface.residual.arithmetic.Signed.scale_word (arrayEntry pairs ⟨0, by decide⟩) 6#u64 =
      ok (.Err ()) := by
    apply (signed_scale_word_refusal_iff _ _).mpr
    rw [first, Int.natAbs_mul, Int.natAbs_natCast]
    change capacity ≤ (signedValue highSigned).natAbs * 6
    omega
  exact ⟨pairs, first, cancelled, failed, weighted_scale_refusal pairs _ failed⟩

theorem weighted_accumulator_refusal_source : ∃ (pairs : PairArray) (term : Signed),
    signedValue (arrayEntry pairs ⟨0, by decide⟩) = 1 ∧
      free_surface.residual.arithmetic.Signed.scale_word (arrayEntry pairs ⟨0, by decide⟩) 6#u64 = ok (.Ok term) ∧
      free_surface.residual.arithmetic.Signed.add nearlyFull term = ok (.Err ()) ∧
      free_surface.residual.accumulate_time_pairs pairs nearlyFull = ok (.Err (.ArithmeticCapacity .TimeIntegral)) := by
  obtain ⟨one, _, one_value⟩ := signed_literal 1#i64
  change signedValue one = 1 at one_value
  obtain ⟨pairs, values⟩ := repeated_pairs one
  obtain ⟨term, scaled⟩ := (signed_scale_word_success_iff (arrayEntry pairs ⟨0, by decide⟩) 6#u64).mpr (by
    rw [values, one_value, one_mul]
    change 6 < capacity
    have large := finite_capacity
    norm_num [momentLcm] at large
    omega)
  have term_value : signedValue term = 6 := by
    simpa only [values, one_value, one_mul, show (6#u64 : Std.U64).val = 6 from rfl,
      show ((6 : Nat) : Int) = 6 from rfl] using scale_value _ term _ scaled
  have failed : free_surface.residual.arithmetic.Signed.add nearlyFull term = ok (.Err ()) := by
    apply (signed_add_refusal_iff _ _).mpr
    rw [nearly_full_value, term_value]
    exact overflow_nearly_full _ (by decide)
  exact ⟨pairs, term, (congrArg signedValue (values _)).trans one_value, scaled, failed,
    weighted_add_refusal pairs nearlyFull term scaled failed⟩

private theorem constant_word (word : Std.I64) : ∃ input,
    MagnitudeBound input word.val.natAbs ∧
      ∀ i, coefficient input i = if (0 : Nat) = i then word.val else 0 := by
  obtain ⟨x, _, value⟩ := signed_literal word
  obtain ⟨input, bounded, values, _⟩ := single_polynomial 0#usize (by decide) x
  refine ⟨input, ?_, ?_⟩
  · simpa only [value] using bounded
  · simpa only [value, show (0#usize : Std.Usize).val = 0 from rfl] using values

private def phasePairNumber (slot : Fin 4) : Int :=
  if slot.val = 0 then 3 * momentLcm else if slot.val = 1 then 4 * momentLcm
  else if slot.val = 2 then 6 * momentLcm else 8 * momentLcm

private theorem phase_data : ∃ a0 a1 b0 b1 : PhaseArray,
    (∀ phase slot, MagnitudeBound (phaseLeft a0 a1 phase slot) 2) ∧
    (∀ phase slot, MagnitudeBound (phaseRight b0 b1 phase slot) 4) ∧
    (∀ phase slot, phasePair a0 a1 b0 b1 phase slot = phasePairNumber slot) ∧
    (∀ phase, phaseTerm a0 a1 b0 b1 phase = if phase < 2 then 64 * momentLcm else 0) := by
  obtain ⟨p1, bound1, values1⟩ := constant_word 1#i64
  obtain ⟨p2, bound2, values2⟩ := constant_word 2#i64
  obtain ⟨p3, bound3, values3⟩ := constant_word 3#i64
  obtain ⟨p4, bound4, values4⟩ := constant_word 4#i64
  norm_num at bound1 bound2 bound3 bound4 values1 values2 values3 values4
  let a0 := Array.repeat 2#usize p1
  let a1 := Array.repeat 2#usize p2
  let b0 := Array.repeat 2#usize p3
  let b1 := Array.repeat 2#usize p4
  have pair_values (phase : Fin 2) (slot : Fin 4) :
      phasePair a0 a1 b0 b1 phase slot = phasePairNumber slot := by
    fin_cases slot <;> norm_num [phasePair, phaseLeft, phaseRight, a0, a1, b0, b1,
      arrayEntry, Array.repeat, phasePairNumber, momentNumerator, momentRow, momentTerm,
      values1, values2, values3, values4, Finset.sum_range_succ, momentLcm]
  refine ⟨a0, a1, b0, b1, ?_, ?_, pair_values, ?_⟩
  · intro phase slot
    unfold phaseLeft
    split
    · simpa only [a0, arrayEntry, Array.repeat, List.getElem_replicate] using
        (show MagnitudeBound p1 2 from fun i => (bound1 i).trans (by decide))
    · simpa only [a1, arrayEntry, Array.repeat, List.getElem_replicate] using bound2
  · intro phase slot
    unfold phaseRight
    split
    · simpa only [b0, arrayEntry, Array.repeat, List.getElem_replicate] using
        (show MagnitudeBound p3 4 from fun i => (bound3 i).trans (by decide))
    · simpa only [b1, arrayEntry, Array.repeat, List.getElem_replicate] using bound4
  · intro phase
    unfold phaseTerm
    split
    · norm_num [pair_values, phasePairNumber, momentLcm]
    · rfl

theorem both_phases_affine_source : ∃ a0 a1 b0 b1 out,
    phaseTerm a0 a1 b0 b1 0 = 64 * momentLcm ∧
      phaseTerm a0 a1 b0 b1 1 = 64 * momentLcm ∧
      free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Ok out) ∧ Canonical out ∧
      signedValue out = 128 * momentLcm ∧
      (signedValue out : ℚ) / (timeDenominator unitDenominator unitDenominator).val = 64 / 3 := by
  obtain ⟨a0, a1, b0, b1, left_bounds, right_bounds, pair_values, terms⟩ := phase_data
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (time_pair_spec a0 a1 b0 b1)
  cases reply with
  | Err error =>
    obtain ⟨phase, current, _, completed, failed⟩ := meaning
    cases failed with
    | moment slot failed =>
      have impossible := pair_failure_capacity _ _ 2 4 (left_bounds phase slot) (right_bounds phase slot) failed
      have large := finite_capacity
      omega
    | weighted pairs values index failed =>
      have pairs_bound (slot : Fin 4) : (signedValue (arrayEntry pairs slot)).natAbs ≤ 8 * momentLcm := by
        rw [values, pair_values]
        fin_cases slot <;> norm_num [phasePairNumber, momentLcm]
      have current_bound : (signedValue current).natAbs ≤ 64 * momentLcm := by
        rw [completed.1, partial_zero, signed_zero_value, zero_add]
        have small := phase.isLt
        have choices : phase.val = 0 ∨ phase.val = 1 := by omega
        rcases choices with at_zero | at_one
        · rw [at_zero]
          norm_num [Finset.sum_range_succ, terms, momentLcm]
        · rw [at_one]
          norm_num [Finset.sum_range_succ, terms, momentLcm]
      have impossible := weighted_failure_capacity pairs timeWeights current (8 * momentLcm) 6
        (64 * momentLcm) pairs_bound time_weights_bound current_bound index failed
      have large := finite_capacity
      omega
  | Ok out =>
    have result := time_pair_success a0 a1 b0 b1 out called
    have exact_value : signedValue out = 128 * momentLcm := by
      rw [result.2]
      norm_num [timeNumerator, Finset.sum_range_succ, terms, momentLcm]
    refine ⟨a0, a1, b0, b1, out, by norm_num [terms], by norm_num [terms], called,
      result.1, exact_value, ?_⟩
    rw [exact_value]
    simp only [timeDenominator, momentDenominator, Nat.cast_mul, unit_denominator_rat]
    norm_num [momentLcm]

private theorem time_weighted_refusal (a0 a1 b0 b1 : PhaseArray) (initial p00 p01 p10 p11 : Signed)
    (c00 : free_surface.residual.moment_pair (arrayEntry a0 ⟨0, by decide⟩)
      (arrayEntry b0 ⟨0, by decide⟩) = ok (.Ok p00))
    (c01 : free_surface.residual.moment_pair (arrayEntry a0 ⟨0, by decide⟩)
      (arrayEntry b1 ⟨0, by decide⟩) = ok (.Ok p01))
    (c10 : free_surface.residual.moment_pair (arrayEntry a1 ⟨0, by decide⟩)
      (arrayEntry b0 ⟨0, by decide⟩) = ok (.Ok p10))
    (c11 : free_surface.residual.moment_pair (arrayEntry a1 ⟨0, by decide⟩)
      (arrayEntry b1 ⟨0, by decide⟩) = ok (.Ok p11))
    (failed : free_surface.residual.accumulate_time_pairs
      (Array.make 4#usize [p00, p01, p10, p11] (by rfl)) initial =
        ok (.Err (.ArithmeticCapacity .TimeIntegral))) :
    free_surface.residual.time_pair_loop a0 a1 b0 b1 initial 0#usize =
      ok (.Err (.ArithmeticCapacity .TimeIntegral)) := by
  have a0_read : Array.index_usize a0 0#usize = ok (arrayEntry a0 ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read a0 0#usize (by decide)
  have a1_read : Array.index_usize a1 0#usize = ok (arrayEntry a1 ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read a1 0#usize (by decide)
  have b0_read : Array.index_usize b0 0#usize = ok (arrayEntry b0 ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read b0 0#usize (by decide)
  have b1_read : Array.index_usize b1 0#usize = ok (arrayEntry b1 ⟨0, by decide⟩) := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl] using array_read b1 0#usize (by decide)
  have body : free_surface.residual.time_pair_loop.body a0 a1 b0 b1 initial 0#usize =
      ok (.done (.Err (.ArithmeticCapacity .TimeIntegral))) := by
    simp only [free_surface.residual.time_pair_loop.body,
      if_pos (show (0#usize : Std.Usize) < 2#usize by decide), a0_read, a1_read, b0_read, b1_read,
      bind_tc_ok, c00, c01, c10, c11, failed, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  unfold free_surface.residual.time_pair_loop
  exact loop_done _ _ _ body

theorem time_integral_stage_propagation_source : ∃ a0 a1 b0 b1,
    free_surface.residual.time_pair_loop a0 a1 b0 b1 nearlyFull 0#usize =
      ok (.Err (.ArithmeticCapacity .TimeIntegral)) := by
  obtain ⟨a0, a1, b0, b1, left_bounds, right_bounds, pair_values, _⟩ := phase_data
  have a0_bound : MagnitudeBound (arrayEntry a0 ⟨0, by decide⟩) 2 := by
    simpa [phaseLeft, arrayEntry] using left_bounds ⟨0, by decide⟩ ⟨0, by decide⟩
  have a1_bound : MagnitudeBound (arrayEntry a1 ⟨0, by decide⟩) 2 := by
    simpa [phaseLeft, arrayEntry] using left_bounds ⟨0, by decide⟩ ⟨2, by decide⟩
  have b0_bound : MagnitudeBound (arrayEntry b0 ⟨0, by decide⟩) 4 := by
    simpa [phaseRight, arrayEntry] using right_bounds ⟨0, by decide⟩ ⟨0, by decide⟩
  have b1_bound : MagnitudeBound (arrayEntry b1 ⟨0, by decide⟩) 4 := by
    simpa [phaseRight, arrayEntry] using right_bounds ⟨0, by decide⟩ ⟨1, by decide⟩
  have fits : 144 * (2 * 4 * momentLcm) < capacity := by have large := finite_capacity; omega
  obtain ⟨p00, c00, _, v00⟩ := moment_pair_success_of_bound _ _ 2 4 a0_bound b0_bound fits
  obtain ⟨p01, c01, _, _⟩ := moment_pair_success_of_bound _ _ 2 4 a0_bound b1_bound fits
  obtain ⟨p10, c10, _, _⟩ := moment_pair_success_of_bound _ _ 2 4 a1_bound b0_bound fits
  obtain ⟨p11, c11, _, _⟩ := moment_pair_success_of_bound _ _ 2 4 a1_bound b1_bound fits
  have value00 : signedValue p00 = 3 * momentLcm := by
    rw [v00]
    simpa [phasePair, phaseLeft, phaseRight, phasePairNumber, arrayEntry] using
      pair_values ⟨0, by decide⟩ ⟨0, by decide⟩
  let pairs : PairArray := Array.make 4#usize [p00, p01, p10, p11] (by rfl)
  have first_value : signedValue (arrayEntry pairs ⟨0, by decide⟩) = 3 * momentLcm := by
    simpa only [pairs, arrayEntry, Array.make, List.getElem_cons_zero] using value00
  have small : (signedValue (arrayEntry pairs ⟨0, by decide⟩) * ((6#u64 : Std.U64).val : Int)).natAbs < capacity := by
    rw [first_value]
    have large := finite_capacity
    norm_num [momentLcm] at large ⊢
    omega
  obtain ⟨term, scaled⟩ := (signed_scale_word_success_iff (arrayEntry pairs ⟨0, by decide⟩) 6#u64).mpr small
  have term_value : signedValue term = 18 * momentLcm := by
    rw [scale_value _ term _ scaled, first_value]
    norm_num
    ring
  have failed : free_surface.residual.arithmetic.Signed.add nearlyFull term = ok (.Err ()) := by
    apply (signed_add_refusal_iff _ _).mpr
    rw [nearly_full_value, term_value]
    exact overflow_nearly_full _ (by norm_num [momentLcm])
  have weighted := weighted_add_refusal pairs nearlyFull term scaled failed
  exact ⟨a0, a1, b0, b1, time_weighted_refusal a0 a1 b0 b1 nearlyFull p00 p01 p10 p11
    c00 c01 c10 c11 weighted⟩

end
end Navier.FreeSurface.ResidualMomentRegressions
