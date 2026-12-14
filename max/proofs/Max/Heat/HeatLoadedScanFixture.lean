import Max.Heat.Rescan
import Mathlib.Tactic.FinCases

/-! A five-cell star with one electrode. Original face order visits the
two positive leaf currents, the two negative leaf currents, and the anchor.
The center's prescribed inflow is one ampere. -/

namespace Max.HeatLoadedScanFixture

open Aeneas Aeneas.Std Result ControlFlow WP Max.CompactBinary64
open MaxRescanSource MaxRescanSource.heat.forest Max.Rescan
open scoped max.binary64

set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- Evaluate a terminating prefix of a captured loop. The fuel is used only
to establish the defining equations for the concrete fixture. -/
def runFor {S T : Type} (body : S → Result (ControlFlow S T)) : Nat → S → Option T
  | 0, _ => none
  | fuel + 1, state =>
    match body state with
    | ok (.cont next) => runFor body fuel next
    | ok (.done answer) => some answer
    | _ => none

theorem runFor_sound {S T : Type} {body : S → Result (ControlFlow S T)} {state : S}
    {fuel : Nat} {answer : T} (ran : runFor body fuel state = some answer) :
    loop body state = ok answer := by
  induction fuel generalizing state with
  | zero => simp [runFor] at ran
  | succ fuel ih =>
    rw [loop.eq_1]
    cases step : body state with
    | fail | div => simp [runFor, step] at ran
    | ok flow =>
      cases flow with
      | done value => simpa [runFor, step] using ran
      | cont next => simpa [step] using ih (by simpa [runFor, step] using ran)

def one : U64 := 0x3ff0000000000000#u64
private def a : U64 := 0x3af0000000000000#u64
private def b : U64 := 0x35f0000000000000#u64
private def negativeOne : U64 := 0xbff0000000000000#u64
private def negativeA : U64 := 0xbaf0000000000000#u64
private def negativeB : U64 := 0xb5f0000000000000#u64

def five {α : Type} (first second third fourth fifth : α) : Slice α :=
  ⟨[first, second, third, fourth, fifth], by scalar_tac⟩

private def face (tail head : circuit.Node) : circuit.Face :=
  ⟨tail, head, .X, one, one, one⟩

def originalFaces : Slice circuit.Face :=
  five (face (.Cell 1#usize) (.Cell 0#usize)) (face (.Cell 2#usize) (.Cell 0#usize))
    (face (.Cell 3#usize) (.Cell 0#usize)) (face (.Cell 4#usize) (.Cell 0#usize))
    (face (.Cell 0#usize) (.Electrode 0#usize))

def ports : Slice U64 := five one a b negativeA negativeB

private def point (word : U64) : sum.ExactSum := .Compact word 0#u64

def witnessRows : Rows := five (point a) (point b) (point negativeA) (point negativeB) (point one)
def scratchRows : Rows :=
  five (point 0#u64) (point 0#u64) (point 0#u64) (point 0#u64) (point 0#u64)

def mandatoryReserve (_ : Usize) : Bool := true
def optionalReserve (cell : Usize) : Bool := decide (cell.val ≠ 0)

private def values (face : Fin originalFaces.length) : Int :=
  valueUnits ((five a b negativeA negativeB one).val[face.val]?.getD 0#u64)

private theorem point_representation (word : U64) (finite : FiniteWord word)
    (admitted : (valueUnits word).natAbs < Max.WideNearest.overflowMidpoint) :
    Max.Accumulator.Represents (valueUnits word) (point word).asAccumulator := by
  change Max.FastTwoSum.ExactPair (valueUnits word) word 0#u64
  refine ⟨⟨finite, ?_, ?_⟩, by decide, by simp [show valueUnits (0#u64 : U64) = 0 from rfl], admitted⟩
  · intro other _
    simp
  · intro other _ unequal tied
    have zero : valueUnits word - valueUnits other = 0 := abs_eq_zero.mp (by simpa using tied.symm)
    exact (unequal (sub_eq_zero.mp zero).symm).elim

private theorem witness_representation : FacesRepresent originalFaces witnessRows 5 values := by
  constructor
  · refine ⟨rfl, ?_, ?_⟩
    · intro index
      fin_cases index <;> simp [FaceWithin, HasCell, BoundedEndpoint, originalFaces, five, face]
    · intro index
      fin_cases index <;> apply point_representation <;> decide +kernel
  · intro index
    fin_cases index <;> decide +kernel

private theorem scratch_representation : RowsRepresent scratchRows 5 (fun _ => 0) := by
  refine ⟨rfl, ?_⟩
  intro cell bound
  change Max.Accumulator.Represents 0 ((List.replicate 5 (point 0#u64))[cell]'bound).asAccumulator
  rw [List.getElem_replicate]
  exact point_representation 0#u64 (by decide) (by decide +kernel)

private theorem port_representation : ValidPorts 5 (some ports) := by
  refine ⟨rfl, ?_⟩
  intro word occurs
  change word ∈ [one, a, b, negativeA, negativeB] at occurs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem mandatory_rescan_succeeds :
    ∃ after, check_witness mandatoryReserve originalFaces witnessRows (some ports) scratchRows =
      ok (.Ok (), after) := by
  apply (check_witness_iff originalFaces witnessRows scratchRows 5 values witness_representation
    (some ports) port_representation (fun _ => 0) scratch_representation).2
  have balances (index : Fin 5) :
      originalOutflow (pairedFaces originalFaces values) index.val = portValue (some ports) index.val := by
    fin_cases index <;> decide +kernel
  exact fun cell bound => balances ⟨cell, bound⟩

private def seededRows : Rows :=
  five (point negativeOne) (point negativeA) (point negativeB) (point a) (point b)

private def centerPrefix : sum.ExactSum := .Compact negativeOne negativeA

private def afterFirst : Rows :=
  five centerPrefix (point 0#u64) (point negativeB) (point a) (point b)

def refusedRows : Rows :=
  five centerPrefix (point 0#u64) (point 0#u64) (point a) (point b)

theorem small_successor (index next : Usize) (adjacent : next.val = index.val + 1) :
    index + 1#usize = ok next := by
  have within : index.val + 1 ≤ Usize.max := adjacent ▸ (by scalar_tac : next.val ≤ Usize.max)
  have added : (index + 1#usize) ⦃ actual => actual.val = index.val + 1 ⦄ := by
    apply Usize.add_spec
    simpa using within
  obtain ⟨actual, ran, value⟩ := spec_imp_exists added
  rw [UScalar.eq_of_val_eq (value.trans (by simpa using adjacent.symm))] at ran
  exact ran

theorem advance_zero : (0#usize : Usize) + 1#usize = ok 1#usize :=
  small_successor _ _ (by scalar_tac)
theorem advance_one : (1#usize : Usize) + 1#usize = ok 2#usize :=
  small_successor _ _ (by scalar_tac)
theorem advance_two : (2#usize : Usize) + 1#usize = ok 3#usize :=
  small_successor _ _ (by scalar_tac)
theorem advance_three : (3#usize : Usize) + 1#usize = ok 4#usize :=
  small_successor _ _ (by scalar_tac)
theorem advance_four : (4#usize : Usize) + 1#usize = ok 5#usize :=
  small_successor _ _ (by scalar_tac)

attribute [local simp] advance_zero advance_one advance_two advance_three advance_four
  core.result.Result.is_ok core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual bind_tc_ok

private theorem cleared_point :
    sum.ExactSum.clear (point 0#u64) = ok (point 0#u64) := rfl

private theorem clear_scratch : clear_outflow scratchRows = ok scratchRows := by
  unfold clear_outflow clear_outflow_loop
  apply runFor_sound (fuel := 6)
  simp [runFor, clear_outflow_loop.body, UScalar.lt_equiv, scratchRows, five,
    Slice.index_mut_usize, Slice.index_usize, Slice.set, Slice.setAtNat, cleared_point]

private theorem compact_step {high low word newHigh newLow : U64} (cell : Usize)
    (valueFinite : FiniteWord word)
    (valueNonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (updated : MaxCompactUpdateSource.sum.add_compact high low word = ok (some (newHigh, newLow))) :
    add_word optionalReserve (.Compact high low) word cell =
      ok (.Ok (), .Compact newHigh newLow) := by
  simp [add_word, sum.ExactSum.add_for_total, sum.ExactSum.asAccumulator,
    MaxAccumulatorSource.sum.ExactSum.add_for_total, MaxAccumulatorSource.sum.ExactSum.add_term,
    max.binary64.is_finite, valueFinite, lift, valueNonzero, MaxAccumulatorSource.sum.add_compact,
    updated, sum.ExactSum.ofAccumulator]

private theorem compact_initial (word : U64) (finite : FiniteWord word)
    (nonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (computed : Max.FastTwoSum.addCompact 0#u64 0#u64 word = some (word, 0#u64))
    (cell : Usize) :
    add_word optionalReserve (point 0#u64) word cell = ok (.Ok (), point word) := by
  have update := Max.CompactUpdate.add_compact_execution 0#u64 0#u64 word (by decide) (by decide) finite
  rw [computed] at update
  exact compact_step cell finite nonzero update

private theorem flip_one : one ^^^ 9223372036854775808#u64 = negativeOne := rfl
private theorem flip_a : a ^^^ 9223372036854775808#u64 = negativeA := rfl
private theorem flip_b : b ^^^ 9223372036854775808#u64 = negativeB := rfl
private theorem flip_negative_a : negativeA ^^^ 9223372036854775808#u64 = a := rfl
private theorem flip_negative_b : negativeB ^^^ 9223372036854775808#u64 = b := rfl

attribute [local simp] flip_one flip_a flip_b flip_negative_a flip_negative_b

set_option linter.unusedSimpArgs false in
private theorem subtract_loads :
    subtract_ports optionalReserve ports scratchRows = ok (.Ok (), seededRows) := by
  have startOne := compact_initial negativeOne (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have startA := compact_initial negativeA (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have startB := compact_initial negativeB (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have startNegA := compact_initial a (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have startNegB := compact_initial b (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold subtract_ports subtract_ports_loop
  apply runFor_sound (fuel := 6)
  simp [runFor, subtract_ports_loop.body, UScalar.lt_equiv, ports, scratchRows, seededRows, five,
    Slice.index_mut_usize, Slice.index_usize, Slice.set, Slice.setAtNat, lift,
    startOne, startA, startB, startNegA, startNegB]

private theorem cancel_a :
    add_word optionalReserve (point negativeA) a 1#usize = ok (.Ok (), point 0#u64) := by
  have update := Max.CompactUpdate.add_compact_execution negativeA 0#u64 a
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [show Max.FastTwoSum.addCompact negativeA 0#u64 a = some (0#u64, 0#u64) by decide +kernel] at update
  exact compact_step _ (by decide +kernel) (by decide +kernel) update

private theorem cancel_b :
    add_word optionalReserve (point negativeB) b 2#usize = ok (.Ok (), point 0#u64) := by
  have update := Max.CompactUpdate.add_compact_execution negativeB 0#u64 b
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [show Max.FastTwoSum.addCompact negativeB 0#u64 b = some (0#u64, 0#u64) by decide +kernel] at update
  exact compact_step _ (by decide +kernel) (by decide +kernel) update

private theorem extend_center :
    add_word optionalReserve (point negativeOne) negativeA 0#usize = ok (.Ok (), centerPrefix) := by
  have update := Max.CompactUpdate.add_compact_execution negativeOne 0#u64 negativeA
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [show Max.FastTwoSum.addCompact negativeOne 0#u64 negativeA = some (negativeOne, negativeA)
    by decide +kernel] at update
  exact compact_step _ (by decide +kernel) (by decide +kernel) update

private theorem refuse_center :
    add_word optionalReserve centerPrefix negativeB 0#usize = ok (.Err .Allocation, centerPrefix) := by
  have finite : FiniteWord negativeB := by decide +kernel
  have nonzero : negativeB &&& 9223372036854775807#u64 ≠ 0#u64 := by decide +kernel
  have update := Max.CompactUpdate.add_compact_execution negativeOne negativeA negativeB
    (by decide +kernel) (by decide +kernel) finite
  rw [show Max.FastTwoSum.addCompact negativeOne negativeA negativeB = none by decide +kernel] at update
  simp [add_word, centerPrefix, sum.ExactSum.add_for_total, sum.ExactSum.asAccumulator,
    sum.ExactSum.ofAccumulator, error.Error.ofAccumulator,
    MaxAccumulatorSource.sum.ExactSum.add_for_total, MaxAccumulatorSource.sum.ExactSum.add_term,
    max.binary64.is_finite, finite, lift, nonzero, MaxAccumulatorSource.sum.add_compact, update,
    show optionalReserve 0#usize = false from rfl,
    show MaxAccumulatorSource.sum.Wide.new false = ok (.Err .Allocation) from rfl]

private theorem start_expansion (word : U64) (nonzero : magnitudeCode word ≠ 0) :
    sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next (.Compact word 0#u64) =
      ok (some word, .Compact 0#u64 0#u64) := by
  simp [sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next,
    MaxWordExpansionSource.sum.WordExpansion.iterator_next, sum.WordExpansion.asExpansion,
    sum.WordExpansion.ofExpansion, Max.WordExpansion.compact_next, nonzero]

private theorem finish_expansion :
    sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next (.Compact 0#u64 0#u64) =
      ok (none, .Compact 0#u64 0#u64) := by
  simp [sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next,
    MaxWordExpansionSource.sum.WordExpansion.iterator_next, sum.WordExpansion.asExpansion,
    sum.WordExpansion.ofExpansion, Max.WordExpansion.compact_next,
    show magnitudeCode (0#u64 : U64) = 0 from rfl]

private theorem compact_point_face (index : Usize) (word : U64) (nonzero : magnitudeCode word ≠ 0)
    (rows : Rows) :
    scatter_face optionalReserve (face (.Cell index) (.Cell 0#usize)) (point word) rows =
      scatter_face_loop optionalReserve (some word) (face (.Cell index) (.Cell 0#usize))
        rows (.Compact 0#u64 0#u64) (.Ok ()) := by
  have words : sum.ExactSum.words (point word) = ok (.Compact word 0#u64) := rfl
  have total : sum.ExactSum.total (point word) = ok (some word) := rfl
  simp [scatter_face, incident_cell, face, total, core.option.Option.is_none, words,
    start_expansion word nonzero]

set_option linter.unusedSimpArgs false in
private theorem first_face :
    scatter_face optionalReserve (face (.Cell 1#usize) (.Cell 0#usize))
      (point a) seededRows = ok (.Ok (), afterFirst) := by
  rw [compact_point_face 1#usize a (by decide +kernel)]
  unfold scatter_face_loop
  apply runFor_sound (fuel := 2)
  simp [runFor, scatter_face_loop.body, scatter_word, add_at_endpoint, face,
    Slice.index_mut_usize, Slice.index_usize, Slice.set, Slice.setAtNat,
    seededRows, afterFirst, five, cancel_a, lift, extend_center, finish_expansion]

set_option linter.unusedSimpArgs false in
private theorem second_face :
    scatter_face optionalReserve (face (.Cell 2#usize) (.Cell 0#usize))
      (point b) afterFirst = ok (.Err .Allocation, refusedRows) := by
  rw [compact_point_face 2#usize b (by decide +kernel)]
  unfold scatter_face_loop
  apply runFor_sound (fuel := 2)
  simp [runFor, scatter_face_loop.body, scatter_word, add_at_endpoint, face,
    Slice.index_mut_usize, Slice.index_usize, Slice.set, Slice.setAtNat,
    afterFirst, refusedRows, five, cancel_b, lift, refuse_center]

set_option linter.unusedSimpArgs false in
private theorem scatter_refusal :
    scatter_faces optionalReserve originalFaces witnessRows seededRows =
      ok (.Err .Allocation, refusedRows) := by
  have first : scatter_faces_loop.body optionalReserve originalFaces witnessRows seededRows 0#usize
      (.Ok ()) = ok (.cont (afterFirst, 1#usize, .Ok ())) := by
    simp [scatter_faces_loop.body, UScalar.lt_equiv, originalFaces, witnessRows, five,
      Slice.index_usize, first_face]
  have second : scatter_faces_loop.body optionalReserve originalFaces witnessRows afterFirst 1#usize
      (.Ok ()) = ok (.cont (refusedRows, 2#usize, .Err .Allocation)) := by
    simp [scatter_faces_loop.body, UScalar.lt_equiv, originalFaces, witnessRows, five,
      Slice.index_usize, second_face]
  have stop : scatter_faces_loop.body optionalReserve originalFaces witnessRows refusedRows 2#usize
      (.Err .Allocation) = ok (.done (.Err .Allocation, refusedRows)) := by
    simp [scatter_faces_loop.body, UScalar.lt_equiv, originalFaces, five]
  unfold scatter_faces scatter_faces_loop
  apply runFor_sound (fuel := 3)
  simp [runFor, first, second, stop]

/-- Cell zero starts with the negated one-ampere port. The first face
adds the middle word and the second face adds the small word. The refusal
preserves the center's two-word prefix and both completed leaf updates. -/
theorem optional_rescan_refuses :
    check_witness optionalReserve originalFaces witnessRows (some ports) scratchRows =
      ok (.Err .Allocation, refusedRows) := by
  simp [check_witness, clear_scratch, subtract_loads, scatter_refusal]

end Max.HeatLoadedScanFixture
