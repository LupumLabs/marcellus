import Navier.Arithmetic.PolygonMeaning
import Mathlib.Tactic.IntervalCases

/-! Source-derived nonzero radius, nonzero charges, and three exact subnormal cuts. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.PolygonCharge Navier.SourceProofs.Arithmetic.PolygonTraversal
open Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission
open Navier.SourceProofs.Arithmetic.PolygonConstruction
open Navier.SourceProofs.Arithmetic.PolygonMeaning
open reference.operations reference.transport.periodic.audit.polygon
open scoped NNReal

namespace Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : Inhabited FiniteBinary64 := ⟨FiniteBinary64.ZERO⟩

private def storedOne : FiniteBinary64 :=
  match FiniteBinary64.from_bits oneWord with
  | ok (some value) => value
  | _ => FiniteBinary64.ZERO

private theorem one_coherent : storedOne.bits = oneWord ∧ FiniteOperand.Valid storedOne := by
  obtain ⟨value, called, retained, coherent⟩ := FiniteOperand.admitted oneWord (by decide)
  simpa only [storedOne, called] using And.intro retained coherent

private def storedDuration (word : Std.U64) : reference.duration.Duration :=
  match reference.duration.Duration.from_bits word with
  | ok (.Ok duration) => duration
  | _ => ⟨0#u64, ⟨0#u64, 0#usize⟩⟩

private theorem duration_coherent (word : Std.U64) (admitted : Word.Admitted word) :
    (storedDuration word).bits = word ∧ Duration.Valid (storedDuration word) := by
  obtain ⟨duration, called, retained, coherent⟩ := Duration.admitted word admitted
  simpa only [storedDuration, called] using And.intro retained coherent

private theorem time_one : (storedDuration 1#u64).bits = 1#u64 ∧ Duration.Valid (storedDuration 1#u64) :=
  duration_coherent 1#u64 (by norm_num [Word.Admitted, Word.exponent, Word.fraction])
private theorem time_two : (storedDuration 2#u64).bits = 2#u64 ∧ Duration.Valid (storedDuration 2#u64) :=
  duration_coherent 2#u64 (by norm_num [Word.Admitted, Word.exponent, Word.fraction])
private theorem time_four : (storedDuration 4#u64).bits = 4#u64 ∧ Duration.Valid (storedDuration 4#u64) :=
  duration_coherent 4#u64 (by norm_num [Word.Admitted, Word.exponent, Word.fraction])

private theorem duration_nonzero (word : Std.U64) (admitted : Word.Admitted word)
    (positive : 0 < Word.magnitude word) : (storedDuration word).decoded.significand ≠ 0#u64 := by
  obtain ⟨bits, valid⟩ := duration_coherent word admitted
  intro zero
  have magnitude := valid.2.1
  rw [bits, zero] at magnitude
  change 0 * _ = Word.magnitude word at magnitude
  omega

private def zeros : Slice FiniteBinary64 :=
  ⟨[FiniteBinary64.ZERO, FiniteBinary64.ZERO, FiniteBinary64.ZERO], by scalar_tac⟩

private def ones : Slice FiniteBinary64 := ⟨[storedOne, storedOne, storedOne], by scalar_tac⟩

private def model : reference.transport.periodic.Periodic := ⟨zeros, FiniteBinary64.ZERO, FiniteBinary64.ZERO⟩

private def incoming : reference.history.AmountRadius :=
  ⟨⟨7#u64 :: List.replicate 131 0#u64, by simp⟩⟩

private def slabs : Slice PolygonSlab :=
  ⟨[⟨storedDuration 1#u64, ones⟩, ⟨storedDuration 2#u64, ones⟩,
    ⟨storedDuration 4#u64, zeros⟩], by scalar_tac⟩

private def input : PolygonInput := originalInput model slabs incoming

private theorem zeros_valid : PeriodicReference.ValidValues zeros.val := by
  intro cell inside
  change cell < 3 at inside
  interval_cases cell <;> exact PeriodicReference.zero_valid.1

private theorem ones_valid : PeriodicReference.ValidValues ones.val := by
  intro cell inside
  change cell < 3 at inside
  interval_cases cell <;> exact one_coherent.2

private theorem model_valid : PeriodicAdmission.ValidInput model := by
  refine ⟨by decide, by decide, zeros_valid, PeriodicReference.zero_valid.1,
    PeriodicReference.zero_valid.1, ?_, ?_⟩ <;>
    norm_num [model, FiniteBinary64.ZERO, Word.Admitted, Word.exponent, Word.fraction]

private theorem incoming_value : denote incoming = 7 := by
  have zero : ∀ index, 0 < index →
      (7#u64 :: List.replicate 131 0#u64)[index]!.val = 0 := by
    intro index positive
    cases index with
    | zero => omega
    | succ index =>
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl
  have head_value : ∀ count, value (7#u64 :: List.replicate 131 0#u64) (count + 1) = 7 := by
    intro count
    induction count with
    | zero => simp [value_succ, value_zero]
    | succ count ih => rw [value_succ, zero (count + 1) (by omega), zero_mul, Nat.add_zero, ih]
  exact head_value 131

private theorem shape : PolygonConstructionAdmission.Admitted input := by
  refine ⟨by decide, by decide, ?_⟩
  intro index _ inside
  change index < 3 at inside
  interval_cases index
  · exact ⟨rfl, duration_nonzero 1#u64 (by norm_num [Word.Admitted, Word.exponent, Word.fraction]) (by decide)⟩
  · exact ⟨rfl, duration_nonzero 2#u64 (by norm_num [Word.Admitted, Word.exponent, Word.fraction]) (by decide)⟩
  · exact ⟨rfl, duration_nonzero 4#u64 (by norm_num [Word.Admitted, Word.exponent, Word.fraction]) (by decide)⟩

private theorem coherent : CoherentSlabs input := by
  intro index inside
  change index < 3 at inside
  interval_cases index
  · exact ⟨ones_valid, time_one.2⟩
  · exact ⟨ones_valid, time_two.2⟩
  · exact ⟨zeros_valid, time_four.2⟩

private theorem rational_zero : rationalWord 0#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem source_norms (index : Nat) (inside : index < 3) (endpoint : PolygonEndpoint) :
    partialNorm (firstAt input index) (slabAt input index).endpoint input.rates
      (slabAt input index).duration.bits endpoint 3 = if index = 1 then 0 else 3 := by
  interval_cases index <;> cases endpoint <;>
    norm_num [partialNorm, Finset.sum_range_succ, cellWords, endpointNodes, previousCell, nextCell,
      input, originalInput, model, slabs, zeros, ones, firstAt, slabAt, rationalResidual,
      rateWord, atWord, arrayWord, Array.make, one_coherent.1, FiniteBinary64.ZERO,
      rational_zero, one_rational]

private theorem source_numerator (index : Nat) (inside : index < 3) :
    slabNumerator input index = (if index = 1 then 0 else 3) * 2 ^ 4297 := by
  have admitted := original_slab_admissions model slabs incoming model_valid shape coherent index inside
  obtain ⟨charge, _, numerator, lattice⟩ := slab_charge_success (firstAt input index)
    (slabAt input index).endpoint input.rates (slabAt input index).duration 0#usize admitted
  have first_length := node_shape input shape index inside.le
  change (firstAt input index).val.length = 3 at first_length
  change denote charge = slabNumerator input index at numerator
  rw [first_length, source_norms index inside .Start, source_norms index inside .Finish] at lattice
  have exact_value : (denote charge : ℚ) = (if index = 1 then 0 else 3) * 2 ^ 4297 := by
    unfold PolygonCharge.radiusValue at lattice
    have reduced : (denote charge : ℚ) / 2 ^ 4297 = (if index = 1 then 0 else 3) := by
      split_ifs at lattice ⊢ <;> linarith
    exact (div_eq_iff (by positivity : (2 : ℚ) ^ 4297 ≠ 0)).mp reduced
  rw [← numerator]
  exact_mod_cast exact_value

private theorem source_time (index : Nat) (inside : index < 3) :
    Word.magnitude (slabAt input index).duration.bits = if index = 0 then 1 else if index = 1 then 2 else 4 := by
  interval_cases index <;>
    norm_num [input, originalInput, slabs, slabAt, time_one.1, time_two.1, time_four.1,
      Word.magnitude, Word.exponent, Word.fraction]

theorem source_numerators_and_continuous_charges :
    slabNumerator input 0 = 3 * 2 ^ 4297 ∧ slabNumerator input 1 = 0 ∧
      slabNumerator input 2 = 3 * 2 ^ 4297 ∧
      (inputRing model model_valid).polygonCharge
        (node input (inputRing model model_valid) 0) (node input (inputRing model model_valid) 1)
        (exactDuration (slabAt input 0).duration) = 3 ∧
      (inputRing model model_valid).polygonCharge
        (node input (inputRing model model_valid) 1) (node input (inputRing model model_valid) 2)
        (exactDuration (slabAt input 1).duration) = 0 ∧
      (inputRing model model_valid).polygonCharge
        (node input (inputRing model model_valid) 2) (node input (inputRing model model_valid) 3)
        (exactDuration (slabAt input 2).duration) = 3 := by
  refine ⟨by simpa using source_numerator 0 (by decide), by simpa using source_numerator 1 (by decide),
    by simpa using source_numerator 2 (by decide), ?_, ?_, ?_⟩
  all_goals
    unfold input
    rw [← slabNumerator_denotes model model_valid slabs incoming shape coherent (inside := by decide)]
    change (slabNumerator input _ : ℝ) / 2 ^ 4297 = _
    rw [source_numerator _ (by decide)]
    norm_num

private theorem charge_prefixes :
    chargePrefix input 0 = 0 ∧ chargePrefix input 1 = 3 * 2 ^ 4297 ∧
      chargePrefix input 2 = 3 * 2 ^ 4297 ∧ chargePrefix input 3 = 6 * 2 ^ 4297 := by
  norm_num [chargePrefix, Finset.sum_range_succ, source_numerator 0 (by decide),
    source_numerator 1 (by decide), source_numerator 2 (by decide)]

private theorem time_prefixes :
    timePrefix input 0 = 0 ∧ timePrefix input 1 = 1 ∧ timePrefix input 2 = 3 ∧ timePrefix input 3 = 7 := by
  norm_num [timePrefix, Finset.sum_range_succ, source_time 0 (by decide),
    source_time 1 (by decide), source_time 2 (by decide)]

theorem nonzero_incoming_radius_and_three_exact_cuts :
    0 < (amountRadius incoming : ℝ) ∧
      ((decodedChain model model_valid slabs incoming shape coherent 1 (by decide)).elapsed : ℝ) = 1 / 2 ^ 1074 ∧
      ((decodedChain model model_valid slabs incoming shape coherent 2 (by decide)).elapsed : ℝ) = 3 / 2 ^ 1074 ∧
      ((decodedChain model model_valid slabs incoming shape coherent 3 (by decide)).elapsed : ℝ) = 7 / 2 ^ 1074 ∧
      ((decodedChain model model_valid slabs incoming shape coherent 1 (by decide)).charge : ℝ) = 3 ∧
      ((decodedChain model model_valid slabs incoming shape coherent 2 (by decide)).charge : ℝ) = 3 ∧
      ((decodedChain model model_valid slabs incoming shape coherent 3 (by decide)).charge : ℝ) = 6 ∧
      (prefixRadius input 3 : ℝ) = 7 / 2 ^ 4297 + 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < (denote incoming : ℝ) / 2 ^ 4297
    rw [incoming_value]
    positivity
  · rw [decodedChain_elapsed]
    change (timePrefix input 1 : ℝ) / 2 ^ 1074 = _
    rw [time_prefixes.2.1, Nat.cast_one]
  · rw [decodedChain_elapsed]
    change (timePrefix input 2 : ℝ) / 2 ^ 1074 = _
    rw [time_prefixes.2.2.1]
    rfl
  · rw [decodedChain_elapsed]
    change (timePrefix input 3 : ℝ) / 2 ^ 1074 = _
    rw [time_prefixes.2.2.2]
    rfl
  · rw [decodedChain_charge]
    change (chargePrefix input 1 : ℝ) / 2 ^ 4297 = _
    rw [charge_prefixes.2.1]
    norm_num
  · rw [decodedChain_charge]
    change (chargePrefix input 2 : ℝ) / 2 ^ 4297 = _
    rw [charge_prefixes.2.2.1]
    norm_num
  · rw [decodedChain_charge]
    change (chargePrefix input 3 : ℝ) / 2 ^ 4297 = _
    rw [charge_prefixes.2.2.2]
    norm_num
  · change ((denote incoming + chargePrefix input 3 : Nat) : ℝ) / 2 ^ 4297 = _
    rw [incoming_value, charge_prefixes.2.2.2, Nat.cast_add, add_div]
    norm_num

private theorem amount_capacity : 7 + 6 * 2 ^ 4297 < radix ^ 132 := by
  calc
    _ < 2 ^ 4297 + 6 * 2 ^ 4297 := Nat.add_lt_add_right (by norm_num) _
    _ < 8 * 2 ^ 4297 := by omega
    _ = 2 ^ 4300 := by change 2 ^ 3 * 2 ^ 4297 = _; rw [← pow_add]
    _ < radix ^ 132 := by
      change 2 ^ 4300 < (2 ^ 64) ^ 132
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

private theorem amount_fits (index : Nat) (inside : index < 3) :
    denote incoming + chargePrefix input index + slabNumerator input index < radix ^ 132 := by
  interval_cases index
  · rw [incoming_value, charge_prefixes.1, Nat.add_zero, source_numerator 0 (by decide), if_neg (by decide)]
    exact lt_of_le_of_lt (by omega : 7 + 3 * 2 ^ 4297 ≤ 7 + 6 * 2 ^ 4297) amount_capacity
  · rw [incoming_value, charge_prefixes.2.1, source_numerator 1 (by decide), if_pos rfl,
      Nat.zero_mul, Nat.add_zero]
    exact lt_of_le_of_lt (by omega : 7 + 3 * 2 ^ 4297 ≤ 7 + 6 * 2 ^ 4297) amount_capacity
  · rw [incoming_value, charge_prefixes.2.2.1, source_numerator 2 (by decide), if_neg (by decide)]
    have total : 7 + 3 * 2 ^ 4297 + 3 * 2 ^ 4297 = 7 + 6 * 2 ^ 4297 := by ring
    rw [total]
    exact amount_capacity

private theorem time_fits (index : Nat) (inside : index < 3) :
    timePrefix input index + Word.magnitude (slabAt input index).duration.bits < radix ^ 34 := by
  interval_cases index <;>
    norm_num [time_prefixes.1, time_prefixes.2.1, time_prefixes.2.2.1,
      source_time 0 (by decide), source_time 1 (by decide), source_time 2 (by decide), radix]

/-- Success is derived from actual source construction; it is not a supplied semantic chain. -/
private theorem actual_constructed : ∃ bound updated,
    Periodic.polygon model slabs incoming ⟨1#usize⟩ = ok (.Ok bound, updated) ∧
      Constructed input bound ∧ Paid ⟨1#usize⟩ updated := by
  have admissions := original_slab_admissions model slabs incoming model_valid shape coherent
  obtain ⟨returned, history, frames, called, chain, bounded⟩ :=
    construct_from_spec input 0#usize (initialHistory incoming) shape.bounded admissions
  have meaning := chain_meaning input 0#usize input.source (initialHistory incoming)
    returned history frames admissions chain rfl (by decide) (initial_stored_prefix input)
  cases returned with
  | Ok value =>
    cases value
    obtain ⟨updated, called, paid⟩ := evaluate_chain model slabs incoming ⟨1#usize⟩ (.Ok ()) history frames
      (by decide) shape chain
    refine ⟨boundOf input history, updated, called, ?_, paid⟩
    exact ⟨history, frames, rfl, chain, meaning.1, by simpa using meaning.2⟩
  | Err error =>
    obtain ⟨failed, _, inside, stored, refused, _⟩ := meaning
    have amount_ok := amount_fits failed.val inside
    have time_ok := time_fits failed.val inside
    unfold NumericalRefusalAt PolygonSlabUpdate.Outcome at refused
    rcases refused with ⟨_, overflow⟩ | ⟨_, _, overflow⟩
    · rw [stored.radius] at overflow
      change radix ^ 132 ≤ denote incoming + chargePrefix input failed.val + slabNumerator input failed.val at overflow
      exact False.elim (Nat.not_le_of_lt amount_ok overflow)
    ·
      rw [stored.elapsed] at overflow
      exact False.elim (Nat.not_le_of_lt time_ok overflow)

theorem actual_paid_slots_have_nonzero_inherited_radius : ∃ bound updated,
    Periodic.polygon model slabs incoming ⟨1#usize⟩ = ok (.Ok bound, updated) ∧
      Paid ⟨1#usize⟩ updated ∧
      denote (slot bound.radii 0) = 7 + 3 * 2 ^ 4297 ∧
      denote (slot bound.radii 1) = 7 + 3 * 2 ^ 4297 ∧
      denote (slot bound.radii 2) = 7 + 6 * 2 ^ 4297 ∧
      denote (slot bound.cuts 0) = 1 ∧ denote (slot bound.cuts 1) = 3 ∧ denote (slot bound.cuts 2) = 7 := by
  obtain ⟨bound, updated, called, constructed, paid⟩ := actual_constructed
  obtain ⟨history, frames, same, chain, stored, counted⟩ := constructed
  refine ⟨bound, updated, called, paid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [same]
  · exact (stored.radii 0 (by decide)).trans (by
      change denote incoming + chargePrefix input 1 = _
      rw [incoming_value, charge_prefixes.2.1])
  · exact (stored.radii 1 (by decide)).trans (by
      change denote incoming + chargePrefix input 2 = _
      rw [incoming_value, charge_prefixes.2.2.1])
  · exact (stored.radii 2 (by decide)).trans (by
      change denote incoming + chargePrefix input 3 = _
      rw [incoming_value, charge_prefixes.2.2.2])
  · exact (stored.cuts 0 (by decide)).trans time_prefixes.2.1
  · exact (stored.cuts 1 (by decide)).trans time_prefixes.2.2.1
  · exact (stored.cuts 2 (by decide)).trans time_prefixes.2.2.2

private theorem source_node (index : Nat) (within : index ≤ 3) (cell : Fin 3) :
    node input (inputRing model model_valid) index cell = if index = 1 ∨ index = 2 then 1 else 0 := by
  interval_cases index <;> fin_cases cell <;>
    norm_num [node, storedState, firstAt, input, originalInput, model, slabs, slabAt, zeros, ones,
      one_coherent.1, FiniteBinary64.ZERO, PolygonCellGuard.wordValue, signedWord,
      Word.magnitude, Word.exponent, Word.fraction, oneWord]

theorem actual_source_scalar_prefixes_construct_guarded_chain (cell : Fin 3) :
    (decodedChain model model_valid slabs incoming shape coherent 3 (by decide)).CellGuarded
      cell (amountRadius incoming) 8 := by
  apply decodedChain_cellGuarded model model_valid slabs incoming shape coherent 3 (by decide) cell 8
  intro index inside
  change index < 3 at inside
  change max (node input (inputRing model model_valid) index cell)
    (node input (inputRing model model_valid) (index + 1) cell) +
    ((denote incoming + chargePrefix input (index + 1) : Nat) : ℝ) / 2 ^ 4297 < 8
  interval_cases index
  · rw [source_node 0 (by decide), source_node 1 (by decide), incoming_value, charge_prefixes.2.1]
    norm_num
  · rw [source_node 1 (by decide), source_node 2 (by decide), incoming_value, charge_prefixes.2.2.1]
    norm_num
  · rw [source_node 2 (by decide), source_node 3 (by decide), incoming_value, charge_prefixes.2.2.2]
    norm_num

end Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions

/-! Exact standard-three axiom guards for the source-derived regressions. -/

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.source_numerators_and_continuous_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.source_numerators_and_continuous_charges

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.nonzero_incoming_radius_and_three_exact_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.nonzero_incoming_radius_and_three_exact_cuts

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.actual_paid_slots_have_nonzero_inherited_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.actual_paid_slots_have_nonzero_inherited_radius

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.actual_source_scalar_prefixes_construct_guarded_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaningRegressions.actual_source_scalar_prefixes_construct_guarded_chain
