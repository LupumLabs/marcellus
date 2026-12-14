import Navier.Arithmetic.PolygonCharge
import Navier.Arithmetic.FiniteOperand
import Navier.Arithmetic.Duration

/-! Complete stored-word endpoint traversals and their exact half-norm charge. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.PolygonCharge
open reference.operations reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonTraversal

set_option exponentiation.threshold 16384
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

local instance : Inhabited FiniteBinary64 := ⟨FiniteBinary64.ZERO⟩

def endpointNodes (first last : Slice FiniteBinary64) (endpoint : PolygonEndpoint) :
    Slice FiniteBinary64 :=
  match endpoint with
  | .Start => first
  | .Finish => last

def previousCell (cells cell : Nat) : Nat := if cell = 0 then cells - 1 else cell - 1

def nextCell (cells cell : Nat) : Nat := if cell + 1 = cells then 0 else cell + 1

def cellWords (first last : Slice FiniteBinary64) (endpoint : PolygonEndpoint) (cell : Nat) : CellWords :=
  let selected := endpointNodes first last endpoint
  { first := first.val[cell]!.bits, last := last.val[cell]!.bits,
    «at» := Array.make 3#usize [selected.val[previousCell first.val.length cell]!.bits,
      selected.val[cell]!.bits, selected.val[nextCell first.val.length cell]!.bits] }

def cellNumerator (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : Std.U64) (endpoint : PolygonEndpoint) (cell : Nat) : Nat :=
  (wordValue (termSlice (cellWords first last endpoint cell) rates duration)).natAbs

def partialNumerator (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : Std.U64) (endpoint : PolygonEndpoint) (count : Nat) : Nat :=
  ∑ cell ∈ Finset.range count, cellNumerator first last rates duration endpoint cell

def partialNorm (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : Std.U64) (endpoint : PolygonEndpoint) (count : Nat) : ℚ :=
  ∑ cell ∈ Finset.range count, |rationalResidual (cellWords first last endpoint cell) rates duration|

def FiniteNodes (nodes : Slice FiniteBinary64) : Prop :=
  ∀ cell < nodes.val.length, Word.exponent nodes.val[cell]!.bits < 2047

structure Admitted (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) : Prop where
  shape : last.val.length = first.val.length
  nonempty : 0 < first.val.length
  bounded : first.val.length ≤ 64
  first_finite : FiniteNodes first
  last_finite : FiniteNodes last
  rates_finite : ∀ index : Fin 2, Word.exponent (rateWord rates index) < 2047
  duration_valid : Duration.Valid duration

private theorem neighbor_bounds (cells cell : Nat) (inside : cell < cells) :
    previousCell cells cell < cells ∧ nextCell cells cell < cells := by
  constructor
  · unfold previousCell; split_ifs <;> omega
  · unfold nextCell; split_ifs <;> omega

private theorem endpoint_shape (first last : Slice FiniteBinary64) (endpoint : PolygonEndpoint)
    (shape : last.val.length = first.val.length) :
    (endpointNodes first last endpoint).val.length = first.val.length := by
  cases endpoint <;> simp only [endpointNodes, shape]

private theorem cell_finite (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (valid : Admitted first last rates duration)
    (endpoint : PolygonEndpoint) (cell : Nat) (inside : cell < first.val.length) :
    WordsFinite (cellWords first last endpoint cell) rates duration.bits := by
  have neighbors := neighbor_bounds first.val.length cell inside
  have last_shape := valid.shape
  have shape := endpoint_shape first last endpoint valid.shape
  have at_finite : FiniteNodes (endpointNodes first last endpoint) := by
    cases endpoint with
    | Start => exact valid.first_finite
    | Finish => exact valid.last_finite
  refine ⟨valid.first_finite cell inside, valid.last_finite cell (by omega),
    valid.duration_valid.1.1, valid.rates_finite, ?_⟩
  intro index
  fin_cases index <;>
    simp only [atWord, arrayWord, cellWords, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ] <;>
    apply at_finite <;> omega

private theorem read_node (nodes : Slice FiniteBinary64) (cell : Std.Usize)
    (inside : cell.val < nodes.val.length) :
    Slice.index_usize nodes cell = ok nodes.val[cell.val]! := by
  obtain ⟨node, called, same⟩ := spec_imp_exists
    (Slice.index_usize_spec nodes cell (by simpa using inside))
  have retained : node = nodes.val[cell.val]! := by
    simp only [getElem!_pos nodes.val cell.val inside, same]
  simpa only [retained] using called

private theorem previous_call (cells cell : Std.Usize) (inside : cell.val < cells.val) :
    ∃ previous, (if cell = 0#usize then cells - 1#usize else cell - 1#usize) = ok previous ∧
      previous.val = previousCell cells.val cell.val := by
  by_cases zero : cell = 0#usize
  · obtain ⟨previous, called, arithmetic⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := cells) (y := 1#usize) (by scalar_tac))
    refine ⟨previous, by simpa only [if_pos zero] using called, ?_⟩
    have cell_zero : cell.val = 0 := by rw [zero]; rfl
    simp only [previousCell, cell_zero, ↓reduceIte]
    scalar_tac
  · have nonzero : cell.val ≠ 0 := by scalar_tac
    obtain ⟨previous, called, arithmetic⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := cell) (y := 1#usize) (by scalar_tac))
    refine ⟨previous, by simpa only [if_neg zero] using called, ?_⟩
    simp only [previousCell, if_neg nonzero]
    scalar_tac

private theorem partial_succ (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : Std.U64) (endpoint : PolygonEndpoint) (count : Nat) :
    partialNumerator first last rates duration endpoint (count + 1) =
      partialNumerator first last rates duration endpoint count +
        cellNumerator first last rates duration endpoint count := by
  exact Finset.sum_range_succ _ count

private theorem endpoint_step (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize) (endpoint : PolygonEndpoint)
    (sum : reference.Register 99#usize) (cell : Std.Usize) (priorRows : Nat)
    (valid : Admitted first last rates duration) (inside : cell.val < first.val.length)
    (bound : denote sum ≤ (priorRows + cell.val) * 2 ^ 6299)
    (within : priorRows + first.val.length ≤ 128) :
    ∃ updated advanced,
      accumulate_endpoint_loop.body first last rates duration slab endpoint (Slice.len first)
        (endpointNodes first last endpoint) sum cell = ok (ControlFlow.cont (updated, advanced)) ∧
      advanced.val = cell.val + 1 ∧
      denote updated = denote sum + cellNumerator first last rates duration.bits endpoint cell.val ∧
      denote updated ≤ (priorRows + advanced.val) * 2 ^ 6299 := by
  have active : cell < Slice.len first := by simpa using inside
  obtain ⟨previous, previous_called, previous_value⟩ := previous_call (Slice.len first) cell inside
  have cells_value : (Slice.len first).val = first.val.length := rfl
  rw [cells_value] at previous_value
  obtain ⟨advanced, advanced_called, advanced_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
  have advanced_count : advanced.val = cell.val + 1 := by scalar_tac
  let next : Std.Usize := if advanced = Slice.len first then 0#usize else advanced
  have next_value : next.val = nextCell first.val.length cell.val := by
    by_cases equal : advanced = Slice.len first
    · have same : cell.val + 1 = first.val.length := by scalar_tac
      simp only [next, if_pos equal, nextCell, if_pos same]
      rfl
    · have different : cell.val + 1 ≠ first.val.length := by scalar_tac
      simp only [next, if_neg equal, nextCell, if_neg different]
      exact advanced_count
  have next_called : (if advanced = Slice.len first then ok 0#usize else ok advanced) = ok next := by
    dsimp only [next]
    split_ifs <;> rfl
  have neighbors := neighbor_bounds first.val.length cell.val inside
  have shape := endpoint_shape first last endpoint valid.shape
  have last_shape := valid.shape
  have first_read := read_node first cell inside
  have last_read := read_node last cell (by omega)
  have previous_read := read_node (endpointNodes first last endpoint) previous (by simpa only [previous_value] using (by omega : previousCell first.val.length cell.val < (endpointNodes first last endpoint).val.length))
  have current_read := read_node (endpointNodes first last endpoint) cell (by omega)
  have next_read := read_node (endpointNodes first last endpoint) next (by omega)
  let words := cellWords first last endpoint cell.val
  have words_read :
      { first := first.val[cell.val]!.bits, last := last.val[cell.val]!.bits,
        «at» := Array.make 3#usize [(endpointNodes first last endpoint).val[previous.val]!.bits,
          (endpointNodes first last endpoint).val[cell.val]!.bits,
          (endpointNodes first last endpoint).val[next.val]!.bits] : CellWords } = words := by
    simp only [words, cellWords, previous_value, next_value]
  obtain ⟨row, evaluated, retained, magnitude, signed, small⟩ :=
    PolygonCharge.evaluate_admitted words rates duration.bits (cell_finite first last rates duration valid endpoint cell.val inside)
  simp only [termSlice] at evaluated
  obtain ⟨updated, added, updated_value, updated_bound, _⟩ :=
    add_row_prefix sum row (priorRows + cell.val) bound small (by omega)
  refine ⟨updated, advanced, ?_, advanced_count, ?_, ?_⟩
  · simp! only [accumulate_endpoint_loop.body, if_pos active, previous_called, advanced_called,
      next_called, first_read, last_read, previous_read, current_read, next_read,
      FiniteBinary64.to_bits, reference.duration.Duration.to_bits, words_read,
      residual_terms_source, lift, evaluated, added, bind_tc_ok, spec_ok]
  · exact updated_value.trans (congrArg (fun amount => denote sum + amount) magnitude)
  · rw [advanced_count]
    simpa only [Nat.add_assoc] using updated_bound.le

private theorem prefix_loop {Sum Status : Type}
    (value : Sum → Nat)
    (body : Sum × Std.Usize → Result (ControlFlow (Sum × Std.Usize) (Status × Sum)))
    (success : Status) (initial : Sum) (cells priorRows limit : Nat)
    (cumulative item : Nat → Nat) (empty : cumulative 0 = 0)
    (succ : ∀ count, cumulative (count + 1) = cumulative count + item count)
    (prior : value initial ≤ priorRows * limit)
    (step : ∀ sum cell, cell.val < cells → value sum ≤ (priorRows + cell.val) * limit →
      ∃ updated advanced, body (sum, cell) = ok (ControlFlow.cont (updated, advanced)) ∧
        advanced.val = cell.val + 1 ∧ value updated = value sum + item cell.val ∧
        value updated ≤ (priorRows + advanced.val) * limit)
    (terminal : ∀ sum cell, ¬cell.val < cells → body (sum, cell) = ok (ControlFlow.done (success, sum))) :
    loop body (initial, 0#usize) ⦃ returned => returned.1 = success ∧
      value returned.2 = value initial + cumulative cells ∧
      value returned.2 ≤ (priorRows + cells) * limit ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (_, cell) => cells - cell.val)
    (inv := fun (sum, cell) => cell.val ≤ cells ∧
      value sum = value initial + cumulative cell.val ∧
      value sum ≤ (priorRows + cell.val) * limit)
    (post := fun returned => returned.1 = success ∧
      value returned.2 = value initial + cumulative cells ∧
      value returned.2 ≤ (priorRows + cells) * limit)
    (body := body) (x := (initial, 0#usize))
  · rintro ⟨sum, cell⟩ ⟨count, arithmetic, bound⟩
    dsimp only
    by_cases inside : cell.val < cells
    · obtain ⟨updated, advanced, called, advanced_count, updated_value, updated_bound⟩ :=
        step sum cell inside bound
      rw [called]
      simp only [spec_ok]
      refine ⟨⟨?_, ?_, updated_bound⟩, ?_⟩
      · exact advanced_count ▸ Nat.succ_le_of_lt inside
      · rw [updated_value, arithmetic, advanced_count, succ, Nat.add_assoc]
      · rw [advanced_count]
        exact by omega
    · have final_count : cell.val = cells := le_antisymm count (Nat.le_of_not_gt inside)
      rw [terminal sum cell inside]
      simp only [spec_ok]
      exact ⟨trivial, final_count ▸ arithmetic, final_count ▸ bound⟩
  · change 0 ≤ cells ∧ value initial = value initial + cumulative 0 ∧
      value initial ≤ (priorRows + 0) * limit
    exact ⟨Nat.zero_le _, by simp only [empty, Nat.add_zero],
      by simpa only [Nat.add_zero] using prior⟩

theorem accumulate_loop_spec (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize) (endpoint : PolygonEndpoint)
    (initial : reference.Register 99#usize) (priorRows : Nat)
    (valid : Admitted first last rates duration)
    (prior : denote initial ≤ priorRows * 2 ^ 6299) (within : priorRows + first.val.length ≤ 128) :
    accumulate_endpoint_loop first last rates duration slab endpoint initial (Slice.len first)
      (endpointNodes first last endpoint) 0#usize ⦃ returned =>
        returned.1 = .Ok () ∧
        denote returned.2 = denote initial + partialNumerator first last rates duration.bits endpoint first.val.length ∧
        denote returned.2 ≤ (priorRows + first.val.length) * 2 ^ 6299 ⦄ := by
  unfold accumulate_endpoint_loop
  apply prefix_loop denote
    (fun (sum, cell) => accumulate_endpoint_loop.body first last rates duration slab endpoint
      (Slice.len first) (endpointNodes first last endpoint) sum cell)
    (.Ok ()) initial first.val.length priorRows (2 ^ 6299)
    (partialNumerator first last rates duration.bits endpoint)
    (cellNumerator first last rates duration.bits endpoint)
    (by simp only [partialNumerator, Finset.range_zero, Finset.sum_empty])
    (partial_succ first last rates duration.bits endpoint) prior
  · intro sum cell inside bound
    exact endpoint_step first last rates duration slab endpoint sum cell priorRows valid inside bound within
  · intro sum cell finished
    have inactive : ¬cell < Slice.len first := by simpa using finished
    simp only [accumulate_endpoint_loop.body, if_neg inactive]

theorem accumulate_endpoint_success (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize) (endpoint : PolygonEndpoint)
    (initial : reference.Register 99#usize) (priorRows : Nat)
    (valid : Admitted first last rates duration)
    (prior : denote initial ≤ priorRows * 2 ^ 6299) (within : priorRows + first.val.length ≤ 128) :
    ∃ final, accumulate_endpoint first last rates duration slab endpoint initial = ok (.Ok (), final) ∧
      denote final = denote initial + partialNumerator first last rates duration.bits endpoint first.val.length ∧
      denote final ≤ (priorRows + first.val.length) * 2 ^ 6299 := by
  obtain ⟨⟨status, final⟩, called, success, arithmetic⟩ := spec_imp_exists
    (accumulate_loop_spec first last rates duration slab endpoint initial priorRows valid prior within)
  dsimp only at success arithmetic
  subst status
  refine ⟨final, ?_, arithmetic⟩
  cases endpoint <;> simpa only [accumulate_endpoint, endpointNodes, bind_tc_ok] using called

theorem partial_lattice (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : Std.U64) (endpoint : PolygonEndpoint) (count : Nat) :
    (partialNumerator first last rates duration endpoint count : ℚ) / 2 ^ 3222 =
      partialNorm first last rates duration endpoint count := by
  have individual : ∀ cell,
      (cellNumerator first last rates duration endpoint cell : ℚ) / 2 ^ 3222 =
        |rationalResidual (cellWords first last endpoint cell) rates duration| := by
    intro cell
    unfold cellNumerator
    have cast := congrArg (fun number : Int => (number : ℚ))
      (Int.natCast_natAbs (wordValue (termSlice (cellWords first last endpoint cell) rates duration)))
    rw [← value_rational, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 3222)]
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun number : ℚ => number / 2 ^ 3222) cast
  induction count with
  | zero => simp only [partialNumerator, partialNorm, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div]
  | succ count ih =>
    simpa only [partialNumerator, partialNorm, Finset.sum_range_succ, Nat.cast_add, add_div, individual] using
      congrArg (fun value : ℚ => value + |rationalResidual (cellWords first last endpoint count) rates duration|) ih

theorem slab_charge_success (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize) (valid : Admitted first last rates duration) :
    ∃ charge, slab_charge first last rates duration slab = ok (.Ok charge) ∧
      denote charge = (partialNumerator first last rates duration.bits .Start first.val.length +
        partialNumerator first last rates duration.bits .Finish first.val.length) * 2 ^ 1074 ∧
      radiusValue charge = (partialNorm first last rates duration.bits .Start first.val.length +
        partialNorm first last rates duration.bits .Finish first.val.length) / 2 := by
  have zero : denote (reference.Register.ZERO 99#usize) = 0 := by
    unfold reference.Register.ZERO
    change value (Array.repeat 99#usize 0#u64).val 99 = 0
    exact Tolerance.value_repeat_zero (N := 99#usize) 99 (by decide)
  have bounded := valid.bounded
  obtain ⟨middle, start, start_value, start_bound⟩ := accumulate_endpoint_success first last rates duration slab
    .Start (reference.Register.ZERO 99#usize) 0 valid (by simp only [zero, Nat.zero_mul, Nat.le_refl]) (by omega)
  obtain ⟨final, finish, finish_value, _⟩ := accumulate_endpoint_success first last rates duration slab
    .Finish middle first.val.length valid (by simpa only [Nat.zero_add] using start_bound) (by omega)
  obtain ⟨charge, aligned, value, _⟩ := align_charge_exact final
  have total : denote final = partialNumerator first last rates duration.bits .Start first.val.length +
      partialNumerator first last rates duration.bits .Finish first.val.length := by
    simp only [finish_value, start_value, zero, Nat.zero_add]
  refine ⟨charge, ?_, by simpa only [total] using value, ?_⟩
  · simp! only [slab_charge, start, finish, aligned, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  · rw [(align_charge_lattice final charge aligned).2, total, Nat.cast_add, add_div,
      partial_lattice, partial_lattice]

end Navier.SourceProofs.Arithmetic.PolygonTraversal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.endpointNodes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.endpointNodes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.previousCell' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.previousCell

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.nextCell' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.nextCell

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.cellWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.cellWords

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.cellNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.cellNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.partialNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.partialNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.partialNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.partialNorm

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.FiniteNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.FiniteNodes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.Admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.Admitted

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.accumulate_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.accumulate_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.accumulate_endpoint_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.accumulate_endpoint_success

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.partial_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.partial_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonTraversal.slab_charge_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonTraversal.slab_charge_success
