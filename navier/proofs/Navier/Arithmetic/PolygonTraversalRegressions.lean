import Navier.Arithmetic.PolygonTraversal
import Mathlib.Tactic.IntervalCases

/-! Exact source calls on asymmetric, final-cell and signed-word fixtures. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.PolygonCharge
open Navier.SourceProofs.Arithmetic.PolygonTraversal
open reference.operations reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions

set_option exponentiation.threshold 16384
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

local instance : Inhabited FiniteBinary64 := ⟨FiniteBinary64.ZERO⟩

private def node (word : Std.U64) : FiniteBinary64 :=
  match FiniteBinary64.from_bits word with
  | ok (some value) => value
  | _ => FiniteBinary64.ZERO

private theorem node_bits (word : Std.U64) (finite : Word.exponent word < 2047) :
    (node word).bits = word := by
  obtain ⟨value, called, retained, _⟩ := FiniteOperand.admitted word finite
  simpa only [node, called] using retained

private def storedDuration (word : Std.U64) : reference.duration.Duration :=
  match reference.duration.Duration.from_bits word with
  | ok (.Ok duration) => duration
  | _ => ⟨0#u64, ⟨0#u64, 0#usize⟩⟩

private theorem duration_valid (word : Std.U64) (domain : Word.Admitted word) :
    (storedDuration word).bits = word ∧ Duration.Valid (storedDuration word) := by
  obtain ⟨duration, called, retained, valid⟩ := Duration.admitted word domain
  simpa only [storedDuration, called] using And.intro retained valid

@[simp] private theorem node_zero : (node 0#u64).bits = 0#u64 := node_bits _ (by decide)
@[simp] private theorem node_one : (node oneWord).bits = oneWord := node_bits _ (by decide)
@[simp] private theorem node_one_literal : (node 4607182418800017408#u64).bits = 4607182418800017408#u64 := node_bits _ (by decide)
@[simp] private theorem node_two : (node 4611686018427387904#u64).bits = 4611686018427387904#u64 := node_bits _ (by decide)
@[simp] private theorem node_three : (node 4613937818241073152#u64).bits = 4613937818241073152#u64 := node_bits _ (by decide)
@[simp] private theorem node_four : (node 4616189618054758400#u64).bits = 4616189618054758400#u64 := node_bits _ (by decide)
@[simp] private theorem node_negative_zero : (node 9223372036854775808#u64).bits = 9223372036854775808#u64 := node_bits _ (by decide)
@[simp] private theorem node_subnormal : (node 1#u64).bits = 1#u64 := node_bits _ (by decide)

private theorem rational_zero : rationalWord 0#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem rational_two : rationalWord 4611686018427387904#u64 = 2 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem rational_three : rationalWord 4613937818241073152#u64 = 3 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem rational_four : rationalWord 4616189618054758400#u64 = 4 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private def firstThree : Slice FiniteBinary64 :=
  ⟨[node 0#u64, node oneWord, node 4613937818241073152#u64], by scalar_tac⟩

private def lastThree : Slice FiniteBinary64 :=
  ⟨[node 4611686018427387904#u64, node 0#u64, node 4616189618054758400#u64], by scalar_tac⟩

private def asymmetricRates : Array Std.U64 2#usize :=
  Array.make 2#usize [oneWord, 4611686018427387904#u64]

private theorem asymmetric_admitted :
    Admitted firstThree lastThree asymmetricRates (storedDuration oneWord) := by
  refine ⟨rfl, by decide, by decide, ?_, ?_, ?_, (duration_valid oneWord (by norm_num [Word.Admitted, Word.exponent, Word.fraction, oneWord])).2⟩
  · intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [firstThree, Word.exponent, oneWord]
  · intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [lastThree, Word.exponent]
  · intro index
    fin_cases index <;> decide

private theorem asymmetric_norms :
    partialNorm firstThree lastThree asymmetricRates oneWord .Start 3 = 16 ∧
      partialNorm firstThree lastThree asymmetricRates oneWord .Finish 3 = 24 := by
  norm_num [partialNorm, Finset.sum_range_succ, cellWords, endpointNodes, previousCell, nextCell,
    firstThree, lastThree, asymmetricRates, rationalResidual, rateWord, atWord, arrayWord, Array.make,
    rational_zero, one_rational, rational_two, rational_three, rational_four]

theorem asymmetric_three_cells :
    ∃ charge, slab_charge firstThree lastThree asymmetricRates (storedDuration oneWord) 0#usize =
        ok (.Ok charge) ∧ radiusValue charge = 20 := by
  obtain ⟨charge, called, _, lattice⟩ := slab_charge_success firstThree lastThree asymmetricRates
    (storedDuration oneWord) 0#usize asymmetric_admitted
  refine ⟨charge, called, ?_⟩
  rw [(duration_valid oneWord (by norm_num [Word.Admitted, Word.exponent, Word.fraction, oneWord])).1] at lattice
  change radiusValue charge = (partialNorm firstThree lastThree asymmetricRates oneWord .Start 3 +
    partialNorm firstThree lastThree asymmetricRates oneWord .Finish 3) / 2 at lattice
  rw [asymmetric_norms.1, asymmetric_norms.2] at lattice
  norm_num at lattice ⊢
  exact lattice

theorem finish_retains_start_sum :
    ∃ middle final,
      accumulate_endpoint firstThree lastThree asymmetricRates (storedDuration oneWord) 0#usize .Start
        (reference.Register.ZERO 99#usize) = ok (.Ok (), middle) ∧
      accumulate_endpoint firstThree lastThree asymmetricRates (storedDuration oneWord) 0#usize .Finish
        middle = ok (.Ok (), final) ∧
      (denote middle : ℚ) / 2 ^ 3222 = 16 ∧ (denote final : ℚ) / 2 ^ 3222 = 40 := by
  have zero : denote (reference.Register.ZERO 99#usize) = 0 := by
    unfold reference.Register.ZERO
    change Navier.SourceProofs.Inventory.value (Array.repeat 99#usize 0#u64).val 99 = 0
    exact Navier.SourceProofs.Tolerance.value_repeat_zero (N := 99#usize) 99 (by decide)
  obtain ⟨middle, start, middle_value, middle_bound⟩ := accumulate_endpoint_success firstThree lastThree
    asymmetricRates (storedDuration oneWord) 0#usize .Start (reference.Register.ZERO 99#usize) 0
    asymmetric_admitted (by simp only [zero, Nat.zero_mul, Nat.le_refl]) (by decide)
  obtain ⟨final, finish, final_value, _⟩ := accumulate_endpoint_success firstThree lastThree
    asymmetricRates (storedDuration oneWord) 0#usize .Finish middle 3 asymmetric_admitted
    (by simpa only [firstThree, List.length_cons, List.length_nil, Nat.zero_add] using middle_bound) (by decide)
  refine ⟨middle, final, start, finish, ?_, ?_⟩
  · rw [middle_value, zero, Nat.zero_add, (duration_valid oneWord (by norm_num [Word.Admitted, Word.exponent, Word.fraction, oneWord])).1]
    exact (partial_lattice firstThree lastThree asymmetricRates oneWord .Start 3).trans asymmetric_norms.1
  · rw [final_value, middle_value, zero, Nat.zero_add, (duration_valid oneWord (by norm_num [Word.Admitted, Word.exponent, Word.fraction, oneWord])).1,
      Nat.cast_add, add_div, partial_lattice, partial_lattice]
    change partialNorm firstThree lastThree asymmetricRates oneWord .Start 3 +
      partialNorm firstThree lastThree asymmetricRates oneWord .Finish 3 = 40
    rw [asymmetric_norms.1, asymmetric_norms.2]
    norm_num

private def zeroRates : Array Std.U64 2#usize := Array.make 2#usize [0#u64, 0#u64]

private def first64 : Slice FiniteBinary64 := ⟨List.replicate 64 (node 0#u64), by scalar_tac⟩

private def last64 : Slice FiniteBinary64 :=
  ⟨List.replicate 63 (node 0#u64) ++ [node oneWord], by scalar_tac⟩

private theorem first64_bits (cell : Nat) (inside : cell < 64) : first64.val[cell]!.bits = 0#u64 := by
  simp only [first64, List.getElem!_replicate _ inside, node_zero]

private theorem last64_bits (cell : Nat) (inside : cell < 64) :
    last64.val[cell]!.bits = if cell = 63 then oneWord else 0#u64 := by
  by_cases final : cell = 63
  · subst cell
    norm_num [last64]
  · have before : cell < 63 := by omega
    simp only [if_neg final]
    change ((List.replicate 63 (node 0#u64) ++ [node oneWord])[cell]!).bits = 0#u64
    rw [getElem!_pos _ _ (by simp only [List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]; omega), List.getElem_append_left (by simpa only [List.length_replicate] using before)]
    simp only [List.getElem_replicate, node_zero]

private theorem last_cell_admitted : Admitted first64 last64 zeroRates (storedDuration oneWord) := by
  refine ⟨by simp [first64, last64], by decide, by decide, ?_, ?_, ?_, (duration_valid oneWord (by norm_num [Word.Admitted, Word.exponent, Word.fraction, oneWord])).2⟩
  · intro cell inside
    rw [first64_bits cell inside]
    decide
  · intro cell inside
    have bound : cell < 64 := by simpa only [last64, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] using inside
    rw [last64_bits cell bound]
    split_ifs <;> decide
  · intro index
    fin_cases index <;> decide

private theorem last_cell_norm (endpoint : PolygonEndpoint) (count : Nat) (within : count ≤ 64) :
    partialNorm first64 last64 zeroRates oneWord endpoint count = if 63 < count then 1 else 0 := by
  have term : ∀ cell ∈ Finset.range count,
      |rationalResidual (cellWords first64 last64 endpoint cell) zeroRates oneWord| =
        if cell = 63 then 1 else 0 := by
    intro cell member
    have inside : cell < 64 := lt_of_lt_of_le (Finset.mem_range.mp member) within
    have right : rateWord zeroRates 0 = 0#u64 := rfl
    have left : rateWord zeroRates 1 = 0#u64 := rfl
    simp only [rationalResidual, right, left, rational_zero, mul_zero,
      zero_mul, sub_zero, cellWords, first64_bits cell inside, last64_bits cell inside]
    split_ifs <;> simp only [one_rational, rational_zero, abs_one, abs_zero]
  unfold partialNorm
  rw [Finset.sum_congr rfl term]
  simp

theorem last_cell_of_64_is_charged :
    ∃ charge, slab_charge first64 last64 zeroRates (storedDuration oneWord) 0#usize = ok (.Ok charge) ∧
      radiusValue charge = 1 ∧
      partialNorm first64 last64 zeroRates oneWord .Finish 63 = 0 := by
  obtain ⟨charge, called, _, lattice⟩ := slab_charge_success first64 last64 zeroRates
    (storedDuration oneWord) 0#usize last_cell_admitted
  refine ⟨charge, called, ?_, ?_⟩
  · rw [(duration_valid oneWord (by norm_num [Word.Admitted, Word.exponent, Word.fraction, oneWord])).1] at lattice
    change radiusValue charge = (partialNorm first64 last64 zeroRates oneWord .Start 64 +
      partialNorm first64 last64 zeroRates oneWord .Finish 64) / 2 at lattice
    rw [last_cell_norm .Start 64 (by decide), last_cell_norm .Finish 64 (by decide)] at lattice
    norm_num at lattice ⊢
    exact lattice
  · simpa using last_cell_norm .Finish 63 (by decide)

private def signedZeros : Slice FiniteBinary64 :=
  ⟨[node 0#u64, node 9223372036854775808#u64, node 0#u64], by scalar_tac⟩

private def signedJump : Slice FiniteBinary64 :=
  ⟨[node 9223372036854775808#u64, node 0#u64, node oneWord], by scalar_tac⟩

private def signedRates : Array Std.U64 2#usize :=
  Array.make 2#usize [13830554455654793216#u64, 4611686018427387904#u64]

private theorem signed_admitted :
    Admitted signedZeros signedJump signedRates (storedDuration 9223372036854775808#u64) := by
  refine ⟨rfl, by decide, by decide, ?_, ?_, ?_, (duration_valid _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])).2⟩
  · intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [signedZeros, Word.exponent]
  · intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [signedJump, Word.exponent, oneWord]
  · intro index
    fin_cases index <;> decide

private theorem rational_negative_zero : rationalWord 9223372036854775808#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem signed_norm (endpoint : PolygonEndpoint) :
    partialNorm signedZeros signedJump signedRates 9223372036854775808#u64 endpoint 3 = 1 := by
  cases endpoint <;> norm_num [partialNorm, Finset.sum_range_succ, cellWords, endpointNodes,
    signedZeros, signedJump, rationalResidual, rational_negative_zero, rational_zero,
    one_rational]

theorem signed_rates_negative_zero_duration :
    (storedDuration 9223372036854775808#u64).bits = 9223372036854775808#u64 ∧
      ∃ charge, slab_charge signedZeros signedJump signedRates
          (storedDuration 9223372036854775808#u64) 0#usize = ok (.Ok charge) ∧ radiusValue charge = 1 := by
  refine ⟨(duration_valid _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])).1, ?_⟩
  obtain ⟨charge, called, _, lattice⟩ := slab_charge_success signedZeros signedJump signedRates
    (storedDuration 9223372036854775808#u64) 0#usize signed_admitted
  refine ⟨charge, called, ?_⟩
  rw [(duration_valid _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])).1] at lattice
  change radiusValue charge = (partialNorm signedZeros signedJump signedRates 9223372036854775808#u64 .Start 3 +
    partialNorm signedZeros signedJump signedRates 9223372036854775808#u64 .Finish 3) / 2 at lattice
  rw [signed_norm .Start, signed_norm .Finish] at lattice
  norm_num at lattice ⊢
  exact lattice

private def subnormalNodes : Slice FiniteBinary64 :=
  ⟨[node 0#u64, node 1#u64, node 0#u64], by scalar_tac⟩

private def subnormalRates : Array Std.U64 2#usize := Array.make 2#usize [1#u64, 0#u64]

private theorem subnormal_admitted :
    Admitted subnormalNodes subnormalNodes subnormalRates (storedDuration 1#u64) := by
  have finite : FiniteNodes subnormalNodes := by
    intro cell inside
    change cell < 3 at inside
    interval_cases cell <;> simp [subnormalNodes, Word.exponent]
  refine ⟨rfl, by decide, by decide, finite, finite, ?_, (duration_valid _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])).2⟩
  intro index
  fin_cases index <;> decide

private theorem rational_subnormal : rationalWord 1#u64 = 1 / 2 ^ 1074 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem subnormal_norm (endpoint : PolygonEndpoint) :
    partialNorm subnormalNodes subnormalNodes subnormalRates 1#u64 endpoint 3 = 2 / 2 ^ 3222 := by
  cases endpoint <;> norm_num [partialNorm, Finset.sum_range_succ, cellWords, endpointNodes,
    previousCell, nextCell, subnormalNodes, subnormalRates, rationalResidual, rateWord,
    atWord, arrayWord, Array.make, rational_zero, rational_subnormal]

theorem subnormal_degree_three_exact :
    ∃ charge, slab_charge subnormalNodes subnormalNodes subnormalRates (storedDuration 1#u64) 0#usize =
      ok (.Ok charge) ∧ radiusValue charge = 2 / 2 ^ 3222 := by
  obtain ⟨charge, called, _, lattice⟩ := slab_charge_success subnormalNodes subnormalNodes subnormalRates
    (storedDuration 1#u64) 0#usize subnormal_admitted
  refine ⟨charge, called, ?_⟩
  rw [(duration_valid _ (by norm_num [Word.Admitted, Word.exponent, Word.fraction])).1] at lattice
  change radiusValue charge = (partialNorm subnormalNodes subnormalNodes subnormalRates 1#u64 .Start 3 +
    partialNorm subnormalNodes subnormalNodes subnormalRates 1#u64 .Finish 3) / 2 at lattice
  rw [subnormal_norm .Start, subnormal_norm .Finish] at lattice
  linarith

end Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.asymmetric_three_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.asymmetric_three_cells

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.finish_retains_start_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.finish_retains_start_sum

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.last_cell_of_64_is_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.last_cell_of_64_is_charged

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.signed_rates_negative_zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.signed_rates_negative_zero_duration

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.subnormal_degree_three_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversalRegressions.subnormal_degree_three_exact
