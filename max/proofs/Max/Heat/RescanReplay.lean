import Max.Heat.RescanRows
import Max.Heat.RescanCapacity
import Max.Arithmetic.WordExpansion

/-! Exact replay of native port and face contributions in their original order. -/

namespace Max.Rescan

open Aeneas Aeneas.Std Result WP ControlFlow Max.CompactBinary64 MaxRescanSource
open MaxRescanSource.heat.forest
open Max.SignedUpdate (capacity)
open Max.WordExpansion (emittedValue Emits)
open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

local notation "iteratorNext" => sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next

set_option exponentiation.threshold 2200

def ReplayReport (available : Usize → Bool) (count : Nat) (values : CellValues)
    (status : HeatResult) (rows : Rows) : Prop :=
  match status with
  | .Ok () => RowsRepresent rows count values
  | .Err .Allocation => ∃ cell : Usize, cell.val < count ∧ available cell = false
  | .Err _ => False

private def heatStatus (cell : Usize) : Max.Accumulator.NativeResult → HeatResult
  | .Ok () => .Ok ()
  | .Err .Allocation => .Err .Allocation
  | .Err _ => .Err (.WitnessRange cell)

/-- The captured leaf preserves the cell label for arithmetic refusal and
reports allocation refusal separately. -/
theorem add_word_execution (available : Usize → Bool) (row : sum.ExactSum) {exact : Int}
    (valid : Max.Accumulator.Represents exact row.asAccumulator) (word : U64) (cell : Usize) :
    ∃ result next, add_word available row word cell =
        ok (heatStatus cell result, sum.ExactSum.ofAccumulator next) ∧
      Max.Accumulator.AddReport (available cell) row.asAccumulator exact word
        MaxAccumulatorSource.error.Stage.Continuity cell false result next := by
  obtain ⟨result, next, ran, report⟩ :=
    Max.Accumulator.add_for_total_execution (available cell) row.asAccumulator valid word cell
  refine ⟨result, next, ?_, report⟩
  cases result with
  | Ok units =>
    cases units
    simp [add_word, sum.ExactSum.add_for_total, ran, heatStatus]
  | Err error =>
    cases error <;> simp [add_word, sum.ExactSum.add_for_total, ran, heatStatus, error.Error.ofAccumulator]

private theorem add_word_fits (available : Usize → Bool) (row : sum.ExactSum) {exact : Int}
    (valid : Max.Accumulator.Represents exact row.asAccumulator) (word : U64)
    (finite : FiniteWord word) (fits : (exact + valueUnits word).natAbs < capacity) (cell : Usize) :
    ∃ status next, add_word available row word cell = ok (status, next) ∧
      ((status = .Ok () ∧ Max.Accumulator.Represents (exact + valueUnits word) next.asAccumulator) ∨
       (status = .Err .Allocation ∧ available cell = false)) := by
  obtain ⟨result, next, ran, report⟩ := add_word_execution available row valid word cell
  refine ⟨heatStatus cell result, sum.ExactSum.ofAccumulator next, ran, ?_⟩
  have success (accepted : result = .Ok ()) :
      heatStatus cell result = .Ok () ∧
        Max.Accumulator.Represents (exact + valueUnits word) (sum.ExactSum.ofAccumulator next).asAccumulator := by
    exact ⟨by rw [accepted]; rfl, by rw [sum.ExactSum.accumulator_roundtrip]; exact report.success valid accepted⟩
  cases report with
  | zero _ _ => exact .inl (success rfl)
  | compact _ _ _ _ _ _ _ _ _ => exact .inl (success rfl)
  | promoted _ _ _ _ _ _ _ _ _ _ => exact .inl (success rfl)
  | wide _ _ _ _ _ _ => exact .inl (success rfl)
  | allocation _ _ _ _ _ unavailable _ => exact .inr ⟨rfl, unavailable⟩
  | nonfinite nonfinite => exact (nonfinite finite).elim
  | refusedPromotion _ _ _ _ _ _ _ physical _ => cases physical
  | limbOverflow _ _ _ _ _ carried _ =>
    have impossible : (none : Option Unit) = some () := carried.status_eq.trans (if_pos fits)
    cases impossible

private theorem next_index {index : Usize} {count : Nat} (bound : index.val < count)
    (size : count ≤ Usize.max) : ∃ next : Usize, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  apply WP.spec_imp_exists
  apply Usize.add_spec
  change index.val + 1 ≤ Usize.max
  omega

theorem finiteMagnitude (word : U64) (finite : FiniteWord word) :
    (valueUnits word).natAbs < 2 ^ 2098 := by
  let field := (word.val / 2 ^ 52) % 2 ^ 11
  let fraction := word.val % 2 ^ 52
  have fieldEq : magnitudeCode word / 2 ^ 52 = field := by
    rw [magnitudeCode_eq, show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide, Nat.mod_mul_right_div_self]
  have fieldBound : field < 2047 := by
    rw [← fieldEq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)]
    exact finite
  have fractionBound : fraction < 2 ^ 52 := Nat.mod_lt _ (Nat.two_pow_pos 52)
  have mantissaBound : (if field = 0 then fraction else 2 ^ 52 + fraction) < 2 ^ 53 := by
    split <;> omega
  rw [natAbs_valueUnits_fields]
  change (if field = 0 then fraction else 2 ^ 52 + fraction) * 2 ^ (field - 1) < 2 ^ 2098
  calc
    _ < 2 ^ 53 * 2 ^ (field - 1) := Nat.mul_lt_mul_of_pos_right mantissaBound (Nat.two_pow_pos _)
    _ ≤ 2 ^ 53 * 2 ^ 2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ 2098 := (Nat.pow_add 2 53 2045).symm

private theorem magnitude_fits {value : Int} (bound : value.natAbs < 2 ^ 2098) :
    value.natAbs < capacity := by
  apply bound.trans_le
  unfold capacity
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

/-- The port value at an original cell, with zero beyond the optional input. -/
def portValue (ports : Option (Slice U64)) (cell : Nat) : Int :=
  match ports with
  | none => 0
  | some words => (words.val[cell]?.map valueUnits).getD 0

private def seeded (ports : Slice U64) (stop : Nat) : CellValues :=
  fun i => if i < stop then -portValue (some ports) i else 0

private theorem subtract_ports_stopped (available : Usize → Bool) (ports : Slice U64) (rows : Rows)
    (cell : Usize) (error : heat.HeatCertificateError) :
    subtract_ports_loop available ports rows cell (.Err error) = ok (.Err error, rows) := by
  change loop _ _ = _
  rw [loop.eq_1]
  by_cases bound : cell < Slice.len ports <;>
    simp [subtract_ports_loop.body, bound, core.result.Result.is_ok]

private theorem port_loop (available : Usize → Bool) (ports : Slice U64) (rows : Rows) (cell : Usize)
    (through : cell.val ≤ ports.length) (valid : RowsRepresent rows ports.length (seeded ports cell.val))
    (finite : ∀ word ∈ ports.val, FiniteWord word) :
    ∃ status next, subtract_ports_loop available ports rows cell (.Ok ()) = ok (status, next) ∧
      ReplayReport available ports.length (seeded ports ports.length) status next := by
  by_cases within : cell.val < ports.length
  · have rowBound : cell.val < rows.length := by rwa [valid.length]
    have condition : cell < Slice.len ports := (UScalar.lt_equiv _ _).mpr within
    obtain ⟨⟨row, put⟩, accessed, rowEq, putEq⟩ :=
      spec_imp_exists (Slice.index_mut_usize_spec rows cell rowBound)
    obtain ⟨word, readPort, wordEq⟩ := spec_imp_exists (Slice.index_usize_spec ports cell within)
    have wordFinite : FiniteWord word := finite word (wordEq ▸ List.getElem_mem _)
    have zero : Max.Accumulator.Represents 0 row.asAccumulator := by
      simpa [seeded, rowEq] using valid.row cell.val rowBound
    have negFinite := (finite_opposite word).mpr wordFinite
    have fits : (0 + valueUnits (opposite word)).natAbs < capacity := by
      simpa only [zero_add] using magnitude_fits (finiteMagnitude (opposite word) negFinite)
    obtain ⟨status, after, added, outcome⟩ :=
      add_word_fits available row zero (opposite word) negFinite fits cell
    change add_word available row (word ^^^ 9223372036854775808#u64) cell =
      ok (status, after) at added
    obtain ⟨nextCell, incremented, nextVal⟩ := next_index within ports.length_ineq
    have firstStep : subtract_ports_loop.body available ports rows cell (.Ok ()) =
        ok (cont (put after, nextCell, status)) := by
      simp [subtract_ports_loop.body, condition, core.result.Result.is_ok, accessed, readPort, lift,
        added, incremented]
    rcases outcome with ⟨accepted, represented⟩ | ⟨refused, unavailable⟩
    · have updated := valid.replace cell after (0 + valueUnits (opposite word)) represented
      rw [← putEq] at updated
      have portExact : portValue (some ports) cell.val = valueUnits word := by
        simp [portValue, List.getElem?_eq_getElem within, ← wordEq]
      have valuesEq : replaceRow (seeded ports cell.val) cell.val (0 + valueUnits (opposite word)) =
          seeded ports nextCell.val := by
        funext i
        by_cases atCell : i = cell.val
        · subst i
          simp [replaceRow, seeded, nextVal, portExact, valueUnits_opposite]
        · have sameBound : i < cell.val ↔ i < nextCell.val := by omega
          simp [replaceRow, seeded, atCell, sameBound]
      rw [valuesEq] at updated
      obtain ⟨result, final, finished, report⟩ := port_loop available ports (put after) nextCell
        (by omega) updated finite
      refine ⟨result, final, ?_, report⟩
      change loop _ _ = _
      rw [loop.eq_1]
      simpa only [subtract_ports_loop, firstStep, accepted] using finished
    · refine ⟨.Err .Allocation, put after, ?_, cell, within, unavailable⟩
      change loop _ _ = _
      rw [loop.eq_1]
      simpa only [subtract_ports_loop, firstStep, refused] using
        subtract_ports_stopped available ports (put after) nextCell .Allocation
  · have atEnd : cell.val = ports.length := by omega
    have condition : ¬ cell < Slice.len ports := by
      simpa only [UScalar.lt_equiv, Slice.len_val] using within
    refine ⟨.Ok (), rows, ?_, ?_⟩
    · change loop _ _ = _
      rw [loop.eq_1]
      simp [subtract_ports_loop.body, condition]
    · simpa [ReplayReport, atEnd] using valid
termination_by ports.length - cell.val
decreasing_by omega

/-- Optional prescribed inflows enter the exact residual with a minus sign,
one port per original cell. -/
theorem subtract_ports_execution (available : Usize → Bool) (ports : Slice U64) (rows : Rows)
    (valid : RowsRepresent rows ports.length (fun _ => 0)) (finite : ∀ word ∈ ports.val, FiniteWord word) :
    ∃ status next, subtract_ports available ports rows = ok (status, next) ∧
      ReplayReport available ports.length (fun cell => -portValue (some ports) cell) status next := by
  have initial : seeded ports 0 = fun _ => 0 := by
    funext cell
    simp [seeded]
  obtain ⟨status, next, ran, report⟩ := port_loop available ports rows 0#usize
    (Nat.zero_le _) (initial.symm ▸ valid) finite
  refine ⟨status, next, ran, ?_⟩
  cases status with
  | Err error => cases error <;> exact report
  | Ok units =>
    cases units
    exact ⟨report.length, fun i bound => by
      have real : i < ports.length := by rwa [report.length] at bound
      simpa [seeded, real] using report.row i bound⟩

/-- Electrode endpoints have no cell row. Cell indices name original entries
of the outflow slice. -/
def BoundedEndpoint (count : Nat) : circuit.Node → Prop
  | .Cell cell => cell.val < count
  | .Electrode _ => True

private theorem endpoint_abs (node : circuit.Node) (cell : Nat) (amount : Int) :
    (endpointDelta node cell amount).natAbs ≤ amount.natAbs := by
  cases node with
  | Electrode _ => simp [endpointDelta]
  | Cell index =>
    by_cases atCell : index.val = cell <;> simp [endpointDelta, atCell]

private theorem face_abs (face : circuit.Face) (cell : Nat) (amount : Int) :
    (faceDelta face cell amount).natAbs ≤ 2 * amount.natAbs := by
  unfold faceDelta
  have tail := endpoint_abs face.tail cell amount
  have head := endpoint_abs face.head cell (-amount)
  have triangular := Int.natAbs_add_le (endpointDelta face.tail cell amount)
    (endpointDelta face.head cell (-amount))
  rw [Int.natAbs_neg] at head
  omega

private theorem add_endpoint_execution (available : Usize → Bool) (rows : Rows) (count : Nat)
    (values : CellValues) (valid : RowsRepresent rows count values) (node : circuit.Node)
    (bounded : BoundedEndpoint count node) (word : U64) (finite : FiniteWord word)
    (fits : ∀ cell, (values cell).natAbs + (valueUnits word).natAbs < capacity) :
    ∃ status next, add_at_endpoint available node word rows = ok (status, next) ∧
      ReplayReport available count (fun cell => values cell + endpointDelta node cell (valueUnits word))
        status next := by
  cases node with
  | Electrode index =>
    exact ⟨.Ok (), rows, rfl, by simpa [ReplayReport, endpointDelta] using valid⟩
  | Cell cell =>
    have bound : cell.val < rows.length := by
      rw [valid.length]
      exact bounded
    obtain ⟨⟨row, put⟩, accessed, rowEq, putEq⟩ :=
      spec_imp_exists (Slice.index_mut_usize_spec rows cell bound)
    obtain ⟨status, after, added, report⟩ := add_word_fits available row
      (rowEq ▸ valid.row cell.val bound) word finite
      ((Int.natAbs_add_le _ _).trans_lt (fits cell.val)) cell
    have ran : add_at_endpoint available (.Cell cell) word rows = ok (status, put after) := by
      simp [add_at_endpoint, accessed, added]
    rcases report with ⟨accepted, updated⟩ | ⟨refused, unavailable⟩
    · subst status
      refine ⟨.Ok (), put after, ran, ?_⟩
      have new := valid.replace cell after (values cell.val + valueUnits word) updated
      rw [← putEq] at new
      have equation : replaceRow values cell.val (values cell.val + valueUnits word) =
          fun i => values i + endpointDelta (.Cell cell) i (valueUnits word) := by
        funext i
        by_cases atCell : i = cell.val
        · subst i
          simp [replaceRow, endpointDelta]
        · simp [replaceRow, endpointDelta, atCell, Ne.symm atCell]
      rwa [equation] at new
    · subst status
      exact ⟨.Err .Allocation, put after, ran, cell, bounded, unavailable⟩

/-- The native scatter puts the same word at the tail and its sign reversal
at the head, visiting those endpoints in that order. -/
theorem scatter_word_execution (available : Usize → Bool) (rows : Rows) (count : Nat)
    (values : CellValues) (valid : RowsRepresent rows count values) (face : circuit.Face)
    (tail : BoundedEndpoint count face.tail) (head : BoundedEndpoint count face.head)
    (word : U64) (finite : FiniteWord word)
    (fits : ∀ cell, (values cell).natAbs + 2 * (valueUnits word).natAbs < capacity) :
    ∃ status next, scatter_word available face word rows = ok (status, next) ∧
      ReplayReport available count (fun cell => values cell + faceDelta face cell (valueUnits word)) status next := by
  have tailFits (cell : Nat) : (values cell).natAbs + (valueUnits word).natAbs < capacity := by
    have budget := fits cell
    omega
  obtain ⟨tailStatus, tailRows, addedTail, tailReport⟩ :=
    add_endpoint_execution available rows count values valid face.tail tail word finite tailFits
  cases tailStatus with
  | Err error =>
    cases error <;> try exact False.elim tailReport
    refine ⟨.Err .Allocation, tailRows, ?_, tailReport⟩
    simp [scatter_word, addedTail, branch, from_residual]
  | Ok accepted =>
    cases accepted
    have tailValid : RowsRepresent tailRows count
        (fun cell => values cell + endpointDelta face.tail cell (valueUnits word)) := tailReport
    have headFits (cell : Nat) :
        (values cell + endpointDelta face.tail cell (valueUnits word)).natAbs +
          (valueUnits (opposite word)).natAbs < capacity := by
      rw [valueUnits_opposite, Int.natAbs_neg]
      have triangular := Int.natAbs_add_le (values cell) (endpointDelta face.tail cell (valueUnits word))
      have single := endpoint_abs face.tail cell (valueUnits word)
      have budget := fits cell
      omega
    obtain ⟨headStatus, after, addedHead, headReport⟩ :=
      add_endpoint_execution available tailRows count _ tailValid face.head head (opposite word)
        ((finite_opposite word).mpr finite) headFits
    change add_at_endpoint available face.head (word ^^^ 9223372036854775808#u64) tailRows =
      ok (headStatus, after) at addedHead
    refine ⟨headStatus, after, ?_, ?_⟩
    · simp [scatter_word, addedTail, branch, lift, addedHead]
    · simpa only [faceDelta, ← add_assoc, valueUnits_opposite] using headReport

def HasCell (face : circuit.Face) : Prop :=
  match face.tail, face.head with
  | .Electrode _, .Electrode _ => False
  | _, _ => True

def FaceWithin (count : Nat) (face : circuit.Face) : Prop :=
  HasCell face ∧ BoundedEndpoint count face.tail ∧ BoundedEndpoint count face.head

private theorem incident_cell_execution (face : circuit.Face) (hep : HasCell face) :
    ∃ cell, incident_cell face = ok cell := by
  cases tail : face.tail with
  | Cell cell => exact ⟨cell, by simp [incident_cell, tail]⟩
  | Electrode _ =>
    cases head : face.head with
    | Cell cell => exact ⟨cell, by simp [incident_cell, tail, head]⟩
    | Electrode _ => simp [HasCell, tail, head] at hep

private theorem endpointDelta_add (node : circuit.Node) (cell : Nat) (first second : Int) :
    endpointDelta node cell (first + second) =
      endpointDelta node cell first + endpointDelta node cell second := by
  cases node with
  | Electrode _ => simp [endpointDelta]
  | Cell index => by_cases same : index.val = cell <;> simp [endpointDelta, same]

private theorem faceDelta_add (face : circuit.Face) (cell : Nat) (first second : Int) :
    faceDelta face cell (first + second) = faceDelta face cell first + faceDelta face cell second := by
  unfold faceDelta
  rw [neg_add, endpointDelta_add, endpointDelta_add]
  omega

private def driveWords (available : Usize → Bool) (face : circuit.Face) (rows : Rows)
    (expansion : sum.WordExpansion) : Result (HeatResult × Rows) := do
  let (word, next) ← iteratorNext expansion
  scatter_face_loop available word face rows next (.Ok ())

private theorem iterator_step (state : sum.WordExpansion) :
    iteratorNext state = (do
      let (word, next) ← MaxWordExpansionSource.sum.WordExpansion.next_bits state.asExpansion
      ok (word, sum.WordExpansion.ofExpansion next)) := by
  unfold sum.WordExpansion.Insts.CoreIterTraitsIteratorIteratorU64.next
  rw [Max.WordExpansion.iterator_next_execution]

private theorem scatter_word_stop (available : Usize → Bool) (face : circuit.Face) (rows : Rows)
    (expansion : sum.WordExpansion) (status : HeatResult) :
    scatter_face_loop available none face rows expansion status = ok (status, rows) := by
  change loop _ _ = _
  rw [loop.eq_1]
  simp [scatter_face_loop.body]

private theorem scatter_word_continue (available : Usize → Bool) (face : circuit.Face)
    (rows updated : Rows) (expansion : sum.WordExpansion) (word : U64)
    (step : scatter_word available face word rows = ok (.Ok (), updated)) :
    scatter_face_loop available (some word) face rows expansion (.Ok ()) =
      driveWords available face updated expansion := by
  unfold scatter_face_loop driveWords
  rw [loop.eq_1]
  cases upcoming : iteratorNext expansion with
  | ok pair =>
    rcases pair with ⟨nextWord, nextExpansion⟩
    simp [scatter_face_loop.body, step, core.result.Result.is_ok, upcoming, scatter_face_loop]
  | fail _ => simp [scatter_face_loop.body, step, core.result.Result.is_ok, upcoming]
  | div => simp [scatter_face_loop.body, step, core.result.Result.is_ok, upcoming]

private theorem scatter_word_refused (available : Usize → Bool) (face : circuit.Face)
    (rows updated : Rows) (expansion : sum.WordExpansion) (word : U64)
    (error : heat.HeatCertificateError)
    (step : scatter_word available face word rows = ok (.Err error, updated)) :
    scatter_face_loop available (some word) face rows expansion (.Ok ()) =
      ok (.Err error, updated) := by
  unfold scatter_face_loop
  rw [loop.eq_1]
  simpa [scatter_face_loop.body, step, core.result.Result.is_ok, scatter_face_loop]
    using scatter_word_stop available face updated expansion (.Err error)

def FitsWithinFace (base : CellValues) (face : circuit.Face) (words : List U64) : Prop :=
  ∀ prior word suffix, words = prior ++ word :: suffix →
    ∀ cell, (base cell + faceDelta face cell (emittedValue prior)).natAbs +
      2 * (valueUnits word).natAbs < capacity

private theorem replay_words (available : Usize → Bool) (rows : Rows) (count : Nat)
    (base : CellValues) (face : circuit.Face) (bounded : FaceWithin count face)
    (expansion : sum.WordExpansion) (words prior pending : List U64)
    (packet : words = prior ++ pending) (trace : Emits expansion.asExpansion pending)
    (valid : RowsRepresent rows count (fun cell => base cell + faceDelta face cell (emittedValue prior)))
    (finite : ∀ word ∈ words, FiniteWord word) (room : FitsWithinFace base face words) :
    ∃ status next, driveWords available face rows expansion = ok (status, next) ∧
      ReplayReport available count (fun cell => base cell + faceDelta face cell (emittedValue words)) status next := by
  cases pending with
  | nil =>
    cases trace with
    | done stop =>
      refine ⟨.Ok (), rows, ?_, ?_⟩
      · simp [driveWords, iterator_step, stop, scatter_word_stop]
      · simpa [ReplayReport, packet] using valid
  | cons word suffix =>
    cases trace with
    | step run rest =>
      rename_i afterExpansion
      let remaining := sum.WordExpansion.ofExpansion afterExpansion
      have advanced : iteratorNext expansion = ok (some word, remaining) := by
        simp [iterator_step, run, remaining]
      have wordFinite := finite word (by rw [packet]; simp)
      obtain ⟨status, after, step, result⟩ := scatter_word_execution available rows count _ valid
        face bounded.2.1 bounded.2.2 word wordFinite (room prior word suffix packet)
      cases status with
      | Err error =>
        cases error <;> try exact False.elim result
        refine ⟨.Err .Allocation, after, ?_, result⟩
        unfold driveWords
        rw [advanced, bind_tc_ok]
        exact scatter_word_refused available face rows after remaining word .Allocation step
      | Ok accepted =>
        cases accepted
        let prefixNext := prior ++ [word]
        have package : words = prefixNext ++ suffix := by
          simpa [prefixNext, List.append_assoc] using packet
        have sumNext : emittedValue prefixNext = emittedValue prior + valueUnits word := by
          simp [emittedValue, prefixNext]
        have nextValid : RowsRepresent after count
            (fun cell => base cell + faceDelta face cell (emittedValue prefixNext)) := by
          simpa only [ReplayReport, sumNext, faceDelta_add, add_assoc] using result
        have nextTrace : Emits remaining.asExpansion suffix := by simpa [remaining] using rest
        obtain ⟨outcome, final, finished, finalSpec⟩ := replay_words available after count base face bounded
          remaining words prefixNext suffix package nextTrace nextValid finite room
        refine ⟨outcome, final, ?_, finalSpec⟩
        unfold driveWords
        rw [advanced, bind_tc_ok]
        exact (scatter_word_continue available face rows after remaining word step).trans finished
termination_by pending.length

private theorem admitted_expansion (witness : sum.ExactSum) {exact : Int}
    (valid : Max.Accumulator.Represents exact witness.asAccumulator)
    (admitted : exact.natAbs < Max.WideNearest.overflowMidpoint) :
    Max.WordExpansion.Admitted witness.asExpansionInput ∧
      Max.WordExpansion.exactValue witness.asExpansionInput = exact := by
  cases witness with
  | Compact high low =>
    exact ⟨⟨valid.nearest.finite, valid.lowFinite⟩, valid.decoded⟩
  | Wide wide =>
    obtain ⟨size, contents⟩ := valid
    refine ⟨⟨size, ?_⟩, contents⟩
    rw [← contents] at admitted
    change (Max.WideNearest.signedUnits (Max.WideMagnitude.limbValue wide.words.val)
      wide.negative).natAbs < _ at admitted
    cases sign : wide.negative <;> simpa [sign, Max.WideNearest.signedUnits, sum.ExactSum.asExpansionInput,
      Max.WordExpansion.Admitted, alloc.vec.Vec.deref] using admitted

/-- A face whose exact value is out of binary64 range is rejected at its
incident cell before starting its word expansion or touching any row. -/
theorem scatter_face_range (available : Usize → Bool) (face : circuit.Face) (hasCell : HasCell face)
    (witness : sum.ExactSum) {exact : Int} (valid : Max.Accumulator.Represents exact witness.asAccumulator)
    (overflow : Max.WideNearest.overflowMidpoint ≤ exact.natAbs) (rows : Rows) :
    ∃ cell, incident_cell face = ok cell ∧ scatter_face available face witness rows =
      ok (.Err (.WitnessRange cell), rows) := by
  obtain ⟨cell, incident⟩ := incident_cell_execution face hasCell
  have total := (Max.Accumulator.total_none_iff_overflow witness.asAccumulator valid).mpr overflow
  exact ⟨cell, incident, by simp [scatter_face, incident, sum.ExactSum.total, total]⟩

/-- One admitted face uses the complete captured expansion and its full
signed value in the original endpoint rows. -/
theorem scatter_face_execution (available : Usize → Bool) (face : circuit.Face)
    (witness : sum.ExactSum) {exact : Int} (witnessValid : Max.Accumulator.Represents exact witness.asAccumulator)
    (admitted : exact.natAbs < Max.WideNearest.overflowMidpoint)
    (rows : Rows) (count : Nat) (base : CellValues) (valid : RowsRepresent rows count base)
    (bounded : FaceWithin count face)
    (fits : ∀ words : List U64, (∀ n, (emittedValue (words.take n)).natAbs < 2 ^ 2099) →
      (∀ word ∈ words, FiniteWord word) → FitsWithinFace base face words) :
    ∃ status next, scatter_face available face witness rows = ok (status, next) ∧
      ReplayReport available count (fun cell => base cell + faceDelta face cell exact) status next := by
  obtain ⟨cell, incident⟩ := incident_cell_execution face bounded.1
  obtain ⟨total, rounded, totalReport⟩ :=
    Max.Accumulator.total_execution witness.asAccumulator witnessValid
  cases total with
  | none => exact (Nat.not_le_of_lt admitted totalReport).elim
  | some roundedWord =>
    obtain ⟨expansionAdmitted, exactInput⟩ := admitted_expansion witness witnessValid admitted
    obtain ⟨inner, words, generated, trace, finite, wordSum, prefixBound⟩ :=
      Max.WordExpansion.word_expansion_bounded witness.asExpansionInput expansionAdmitted
    let expansion := sum.WordExpansion.ofExpansion inner
    have snapshot : sum.ExactSum.words witness = ok expansion := by
      simp [sum.ExactSum.words, MaxWordExpansionSource.sum.ExactSum.words, generated, expansion]
    have zeroDelta (node : circuit.Node) (cell : Nat) : endpointDelta node cell 0 = 0 := by
      cases node <;> simp [endpointDelta]
    have startValues : (fun cell => base cell + faceDelta face cell (emittedValue [])) = base := by
      funext cell
      simp [emittedValue, faceDelta, zeroDelta]
    have startValid : RowsRepresent rows count
        (fun cell => base cell + faceDelta face cell (emittedValue [])) := by
      rw [startValues]
      exact valid
    have startTrace : Emits expansion.asExpansion words := by simpa [expansion] using trace
    have wordsFinite : ∀ word ∈ words, FiniteWord word := fun word member => (finite word member).1
    obtain ⟨status, out, ran, report⟩ := replay_words available rows count base face bounded expansion
      words [] words rfl startTrace startValid wordsFinite (fits words prefixBound wordsFinite)
    rw [wordSum, exactInput] at report
    exact ⟨status, out, by simpa [scatter_face, incident, sum.ExactSum.total, rounded, snapshot, driveWords]
      using ran, report⟩

/-- The original face order and one signed accumulator per face. -/
structure FacesShaped (faces : Slice circuit.Face) (witness : Slice sum.ExactSum) (count : Nat)
    (currents : Fin faces.length → Int) : Prop where
  length : witness.length = faces.length
  endpoints : ∀ face : Fin faces.length, FaceWithin count faces.val[face.val]
  exact : ∀ face : Fin faces.length, Max.Accumulator.Represents (currents face)
    (witness.val[face.val]'(by change face.val < witness.length; rw [length]; exact face.isLt)).asAccumulator

/-- Every signed face witness fits finite binary64 rounding. -/
structure FacesRepresent (faces : Slice circuit.Face) (witness : Slice sum.ExactSum) (count : Nat)
    (currents : Fin faces.length → Int) : Prop extends FacesShaped faces witness count currents where
  admitted : ∀ face : Fin faces.length, (currents face).natAbs < Max.WideNearest.overflowMidpoint

def pairedFaces (faces : Slice circuit.Face) (currents : Fin faces.length → Int) :
    List (circuit.Face × Int) :=
  List.ofFn fun face : Fin faces.length => (faces.val[face.val], currents face)

def prefixValues (faces : Slice circuit.Face) (currents : Fin faces.length → Int)
    (base : CellValues) (index : Nat) : CellValues :=
  fun cell => base cell + originalOutflow ((pairedFaces faces currents).take index) cell

private theorem midpoint_le_word_limit : Max.WideNearest.overflowMidpoint ≤ faceUnitBound := by
  unfold Max.WideNearest.overflowMidpoint faceUnitBound
  calc
    (2 ^ 54 - 1) * 2 ^ 2044 ≤ 2 ^ 54 * 2 ^ 2044 := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ = 2 ^ 2098 := (Nat.pow_add 2 54 2044).symm
    _ ≤ 2 ^ 2099 := Nat.pow_le_pow_right (by decide) (by decide)

private theorem prefix_room (faces : Slice circuit.Face) (currents : Fin faces.length → Int)
    (base : CellValues) (baseBound : ∀ cell, (base cell).natAbs ≤ faceUnitBound)
    (index : Fin faces.length)
    (priorAdmitted : ∀ face : Fin faces.length, face.val < index.val →
      (currents face).natAbs < Max.WideNearest.overflowMidpoint)
    (words : List U64)
    (prefixBound : ∀ n, (emittedValue (words.take n)).natAbs < 2 ^ 2099)
    (wordFinite : ∀ word ∈ words, FiniteWord word) :
    FitsWithinFace (prefixValues faces currents base index.val) faces.val[index.val] words := by
  intro prior word suffix packet cell
  have prefixEq : words.take prior.length = prior := by
    rw [packet]
    simp
  have emittedBound : (emittedValue prior).natAbs < faceUnitBound := by
    simpa only [faceUnitBound, prefixEq] using prefixBound prior.length
  have finite := wordFinite word (by rw [packet]; simp)
  have wordBound : (valueUnits word).natAbs < faceUnitBound :=
    (finiteMagnitude word finite).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have prefixLength : ((pairedFaces faces currents).take index.val).length = index.val := by
    simp [pairedFaces, List.length_take]
  have completeBound (pair : circuit.Face × Int) (member : pair ∈ (pairedFaces faces currents).take index.val) :
      pair.2.natAbs < faceUnitBound := by
    obtain ⟨i, bound, entry⟩ := List.getElem_of_mem member
    have before : i < index.val := prefixLength ▸ bound
    let earlier : Fin faces.length := ⟨i, before.trans index.isLt⟩
    have amount : pair.2 = currents earlier := by
      rw [← entry, List.getElem_take]
      simp [pairedFaces, earlier]
    exact amount ▸ (priorAdmitted earlier before).trans_le midpoint_le_word_limit
  have outgoing := originalOutflow_abs_bound ((pairedFaces faces currents).take index.val) completeBound cell
  rw [prefixLength] at outgoing
  have subtotalBound : (prefixValues faces currents base index.val cell).natAbs ≤
      (2 * index.val + 1) * faceUnitBound := by
    unfold prefixValues
    have triangle := Int.natAbs_add_le (base cell)
      (originalOutflow ((pairedFaces faces currents).take index.val) cell)
    have port := baseBound cell
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have prefixContribution := (face_abs faces.val[index.val] cell (emittedValue prior)).trans
    (Nat.mul_le_mul_left 2 emittedBound.le)
  exact within_face_room faces.length_ineq index.isLt.le subtotalBound prefixContribution wordBound

private theorem prefix_next (faces : Slice circuit.Face) (currents : Fin faces.length → Int)
    (base : CellValues) (index : Fin faces.length) :
    (fun cell => prefixValues faces currents base index.val cell +
      faceDelta faces.val[index.val] cell (currents index)) =
      prefixValues faces currents base (index.val + 1) := by
  funext cell
  have valid : index.val < (pairedFaces faces currents).length := by simp [pairedFaces]
  unfold prefixValues originalOutflow
  rw [List.take_succ_eq_append_getElem valid, List.map_append, List.sum_append]
  have item : (pairedFaces faces currents)[index.val] = (faces.val[index.val], currents index) := by
    simp [pairedFaces]
  simp [item, add_assoc]

private theorem scatter_faces_stopped (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows : Rows) (index : Usize) (error : heat.HeatCertificateError) :
    scatter_faces_loop available faces witness rows index (.Err error) = ok (.Err error, rows) := by
  change loop _ _ = _
  rw [loop.eq_1]
  by_cases bound : index < Slice.len faces <;>
    simp [scatter_faces_loop.body, bound, core.result.Result.is_ok]

private theorem faces_prefix_loop (available : Usize → Bool) (faces : Slice circuit.Face) (witness rows : Rows)
    (count : Nat) (currents : Fin faces.length → Int) (inputs : FacesShaped faces witness count currents)
    (base : CellValues) (baseBound : ∀ cell, (base cell).natAbs ≤ faceUnitBound)
    (limit : Nat) (withinFaces : limit ≤ faces.length)
    (admitted : ∀ face : Fin faces.length, face.val < limit →
      (currents face).natAbs < Max.WideNearest.overflowMidpoint)
    (finalReport : HeatResult → Rows → Prop)
    (finish : ∀ (i : Usize) (current : Rows), i.val = limit →
      RowsRepresent current count (prefixValues faces currents base i.val) →
      ∃ status next, scatter_faces_loop available faces witness current i (.Ok ()) = ok (status, next) ∧
        finalReport status next)
    (index : Usize) (through : index.val ≤ limit)
    (valid : RowsRepresent rows count (prefixValues faces currents base index.val)) :
    ∃ status next, scatter_faces_loop available faces witness rows index (.Ok ()) = ok (status, next) ∧
      ((status = .Err .Allocation ∧ ∃ cell : Usize, cell.val < count ∧ available cell = false) ∨
        finalReport status next) := by
  by_cases before : index.val < limit
  · have within := before.trans_le withinFaces
    have condition : index < Slice.len faces := (UScalar.lt_equiv _ _).mpr within
    let nativeIndex : Fin faces.length := ⟨index.val, within⟩
    have witnessBound : index.val < witness.length := by rwa [inputs.length]
    obtain ⟨face, readFace, faceEq⟩ := spec_imp_exists (Slice.index_usize_spec faces index within)
    obtain ⟨accumulator, readWitness, witnessEq⟩ :=
      spec_imp_exists (Slice.index_usize_spec witness index witnessBound)
    have bounded : FaceWithin count face := faceEq ▸ inputs.endpoints nativeIndex
    have witnessValid : Max.Accumulator.Represents (currents nativeIndex) accumulator.asAccumulator :=
      witnessEq ▸ inputs.exact nativeIndex
    have room (words : List U64) (prefixBound : ∀ n, (emittedValue (words.take n)).natAbs < 2 ^ 2099)
        (finite : ∀ word ∈ words, FiniteWord word) :
        FitsWithinFace (prefixValues faces currents base index.val) face words :=
      faceEq ▸ prefix_room faces currents base baseBound nativeIndex
        (fun earlier earlierBound => admitted earlier (earlierBound.trans before)) words prefixBound finite
    obtain ⟨status, updated, scattered, report⟩ := scatter_face_execution available face accumulator witnessValid
      (admitted nativeIndex before) rows count _ valid bounded room
    obtain ⟨nextIndex, incremented, nextVal⟩ := next_index within faces.length_ineq
    have step : scatter_faces_loop.body available faces witness rows index (.Ok ()) =
        ok (cont (updated, nextIndex, status)) := by
      simp [scatter_faces_loop.body, condition, core.result.Result.is_ok, readFace, readWitness,
        scattered, incremented]
    cases status with
    | Err error =>
      cases error <;> try exact False.elim report
      refine ⟨.Err .Allocation, updated, ?_, .inl ⟨rfl, report⟩⟩
      change loop _ _ = _
      rw [loop.eq_1]
      simpa only [scatter_faces_loop, step] using
        scatter_faces_stopped available faces witness updated nextIndex .Allocation
    | Ok accepted =>
      cases accepted
      have nextValues : (fun cell => prefixValues faces currents base index.val cell +
          faceDelta face cell (currents nativeIndex)) =
          prefixValues faces currents base nextIndex.val := by
        rw [nextVal, faceEq]
        exact prefix_next faces currents base nativeIndex
      rw [nextValues] at report
      obtain ⟨finalStatus, final, finished, finalSpec⟩ := faces_prefix_loop available faces witness updated count
        currents inputs base baseBound limit withinFaces admitted finalReport finish nextIndex (by omega) report
      refine ⟨finalStatus, final, ?_, finalSpec⟩
      change loop _ _ = _
      rw [loop.eq_1]
      simpa only [scatter_faces_loop, step] using finished
  · obtain ⟨status, next, ran, report⟩ := finish index rows (by omega) valid
    exact ⟨status, next, ran, .inr report⟩
termination_by limit - index.val
decreasing_by omega

/-- Replay all original faces in their original order. Intermediate exact
integer states remain within the wide limbs even through out-of-binary64 prefixes. -/
theorem scatter_faces_execution (available : Usize → Bool) (faces : Slice circuit.Face) (witness rows : Rows)
    (count : Nat) (currents : Fin faces.length → Int) (inputs : FacesRepresent faces witness count currents)
    (base : CellValues) (baseBound : ∀ cell, (base cell).natAbs ≤ faceUnitBound)
    (valid : RowsRepresent rows count base) :
    ∃ status next, scatter_faces available faces witness rows = ok (status, next) ∧
      ReplayReport available count (fun cell => base cell + originalOutflow (pairedFaces faces currents) cell)
        status next := by
  have initial : prefixValues faces currents base 0 = base := by
    funext cell
    simp [prefixValues, originalOutflow]
  have finish (i : Usize) (current : Rows) (stopped : i.val = faces.length)
      (prefixValid : RowsRepresent current count (prefixValues faces currents base i.val)) :
      ∃ status next, scatter_faces_loop available faces witness current i (.Ok ()) = ok (status, next) ∧
        ReplayReport available count (prefixValues faces currents base faces.length) status next := by
    have condition : ¬ i < Slice.len faces := by
      simp [UScalar.lt_equiv, stopped]
    refine ⟨.Ok (), current, ?_, ?_⟩
    · change loop _ _ = _
      rw [loop.eq_1]
      simp [scatter_faces_loop.body, condition]
    · simpa [ReplayReport, stopped] using prefixValid
  obtain ⟨status, next, ran, report⟩ := faces_prefix_loop available faces witness rows count currents
    inputs.toFacesShaped base baseBound faces.length (Nat.le_refl _) (fun face _ => inputs.admitted face)
    _ finish 0#usize (Nat.zero_le _) (initial.symm ▸ valid)
  have whole : (pairedFaces faces currents).take faces.length = pairedFaces faces currents :=
    List.take_of_length_le (by simp [pairedFaces])
  have finishValues : prefixValues faces currents base faces.length =
      fun cell => base cell + originalOutflow (pairedFaces faces currents) cell := by
    funext cell
    unfold prefixValues
    rw [whole]
  refine ⟨status, next, ran, ?_⟩
  rcases report with ⟨rfl, refused⟩ | report
  · exact refused
  · rw [finishValues] at report
    exact report

/-- The first out-of-range face stops replay at its original incident cell.
An earlier unavailable allocation can stop replay before that face. -/
inductive RangeReport (available : Usize → Bool) (count : Nat) (face : circuit.Face)
    (values : CellValues) : HeatResult → Rows → Prop
  | allocation (rows : Rows) (cell : Usize) (bound : cell.val < count)
      (refused : available cell = false) : RangeReport available count face values (.Err .Allocation) rows
  | range (rows : Rows) (cell : Usize) (incident : incident_cell face = ok cell)
      (prior : RowsRepresent rows count values) :
      RangeReport available count face values (.Err (.WitnessRange cell)) rows

theorem scatter_faces_first_range (available : Usize → Bool) (faces : Slice circuit.Face) (witness rows : Rows)
    (count : Nat) (currents : Fin faces.length → Int) (inputs : FacesShaped faces witness count currents)
    (bad : Fin faces.length)
    (earlier : ∀ face : Fin faces.length, face.val < bad.val →
      (currents face).natAbs < Max.WideNearest.overflowMidpoint)
    (overflow : Max.WideNearest.overflowMidpoint ≤ (currents bad).natAbs)
    (base : CellValues) (baseBound : ∀ cell, (base cell).natAbs ≤ faceUnitBound)
    (valid : RowsRepresent rows count base) :
    ∃ status next, scatter_faces available faces witness rows = ok (status, next) ∧
      RangeReport available count faces.val[bad.val] (prefixValues faces currents base bad.val) status next := by
  have finish (i : Usize) (current : Rows) (stopped : i.val = bad.val)
      (prefixValid : RowsRepresent current count (prefixValues faces currents base i.val)) :
      ∃ status next, scatter_faces_loop available faces witness current i (.Ok ()) = ok (status, next) ∧
        RangeReport available count faces.val[bad.val] (prefixValues faces currents base bad.val) status next := by
    have within : i.val < faces.length := stopped.symm ▸ bad.isLt
    have condition : i < Slice.len faces := (UScalar.lt_equiv _ _).mpr within
    let nativeIndex : Fin faces.length := ⟨i.val, within⟩
    have same : nativeIndex = bad := Fin.ext stopped
    have witnessBound : i.val < witness.length := by rwa [inputs.length]
    obtain ⟨face, readFace, faceEq⟩ := spec_imp_exists (Slice.index_usize_spec faces i within)
    obtain ⟨accumulator, readWitness, witnessEq⟩ :=
      spec_imp_exists (Slice.index_usize_spec witness i witnessBound)
    have bounded : FaceWithin count face := faceEq ▸ inputs.endpoints nativeIndex
    have witnessValid : Max.Accumulator.Represents (currents nativeIndex) accumulator.asAccumulator :=
      witnessEq ▸ inputs.exact nativeIndex
    obtain ⟨cell, incident, refusal⟩ := scatter_face_range available face bounded.1 accumulator witnessValid
      (same.symm ▸ overflow) current
    obtain ⟨nextIndex, incremented, _⟩ := next_index within faces.length_ineq
    have step : scatter_faces_loop.body available faces witness current i (.Ok ()) =
        ok (cont (current, nextIndex, .Err (.WitnessRange cell))) := by
      simp [scatter_faces_loop.body, condition, core.result.Result.is_ok, readFace, readWitness, refusal, incremented]
    have original : face = faces.val[bad.val] := by simpa only [stopped] using faceEq
    rw [stopped] at prefixValid
    refine ⟨.Err (.WitnessRange cell), current, ?_, .range current cell (original ▸ incident) prefixValid⟩
    change loop _ _ = _
    rw [loop.eq_1]
    simpa only [scatter_faces_loop, step] using
      scatter_faces_stopped available faces witness current nextIndex (.WitnessRange cell)
  have initial : prefixValues faces currents base 0 = base := by
    funext cell
    simp [prefixValues, originalOutflow]
  obtain ⟨status, next, ran, report⟩ := faces_prefix_loop available faces witness rows count currents
    inputs base baseBound bad.val bad.isLt.le earlier _ finish 0#usize (Nat.zero_le _) (initial.symm ▸ valid)
  rcases report with ⟨rfl, cell, bound, unavailable⟩ | report
  · exact ⟨.Err .Allocation, next, ran, .allocation next cell bound unavailable⟩
  · exact ⟨status, next, ran, report⟩

end Max.Rescan
