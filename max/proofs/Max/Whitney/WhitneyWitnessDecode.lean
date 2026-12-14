import Max.Arithmetic.CheckedRefinementVerdictInputs

/-! Exact witness decoding with a stateful reserve effect. The specification uses the
submitted words and the registered widths in their original orders. -/

namespace Max.WhitneyWitnessDecode

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinementWords CheckedRefinementVerdict CheckedRefinementAdjoint

set_option autoImplicit false

abbrev PublicWord := ellipsoid_curl.RationalValue
abbrev ChainVector := patch_curl.chain.error.WhitneyPatchChainVector
abbrev ChainError := patch_curl.chain.error.WhitneyPatchChainError
abbrev DecodeResult (State α : Type) := Result (core.result.Result α ChainError × State)

/-- A reserve decision advances the state and observes the element type and capacity. -/
abbrev ReserveStep (State : Type) := (element : Type) → State → Usize → Bool × State

def allocator {State : Type} (step : ReserveStep State) : witness.Reserve State where
  reserve {element} state capacity :=
    let (available, next) := step element state capacity
    ok ((if available then .Ok (alloc.vec.Vec.new element) else .Err ()), next)

private def pack {α : Type} (xs : List α) : alloc.vec.Vec α := asVec (sliceOf xs)

private theorem pack_val {α : Type} {xs : List α} (fits : xs.length ≤ Usize.max) :
    (pack xs).val = xs := sliceOf_val fits

private theorem pack_eq {α : Type} (v : alloc.vec.Vec α) : pack v.val = v :=
  Subtype.ext (pack_val v.property)

def decodeWordSpec (word : PublicWord) : Result Rational :=
  Rational.from_word word.numerator word.denominator.val

private theorem denominator_pos (word : PublicWord) : 0 < word.denominator.val.val :=
  Nat.pos_of_ne_zero fun zero => word.denominator.property (UScalar.eq_of_val_eq (by simpa using zero))

private theorem decodeWordSpec_wire (word : PublicWord) (value : Rational)
    (run : decodeWordSpec word = ok value) : WireWord value :=
  ⟨word.numerator, word.denominator.val, denominator_pos word, run⟩

/-- A shape check precedes the reserve attempt. A successful reserve decodes each word,
in order, in lowest terms. -/
def decodeSpec {State : Type} (step : ReserveStep State) (state : State)
    (words : Slice PublicWord) (expected : Usize) (vector : ChainVector) :
    DecodeResult State (alloc.vec.Vec Rational) :=
  if words.len = expected then
    let (available, next) := step Rational state expected
    if available then do
      let values ← words.val.mapM decodeWordSpec
      ok (.Ok (pack values), next)
    else ok (.Err .Allocation, next)
  else ok (.Err (.Shape vector expected words.len), state)

inductive RowKind where
  | full
  | reduced
  | reactions

def RowKind.countVector : RowKind → ChainVector
  | .full | .reduced => .Fields
  | .reactions => .Reactions

def RowKind.rowVector : RowKind → Usize → ChainVector
  | .full => .LocalField
  | .reduced => .ReducedField
  | .reactions => .Reaction

private def gatherRows {State : Type} (step : ReserveStep State) (kind : RowKind) :
    List (Slice PublicWord × Usize) → State → List (alloc.vec.Vec Rational) →
      DecodeResult State (alloc.vec.Vec (alloc.vec.Vec Rational))
  | [], state, values => ok (.Ok (pack values), state)
  | (words, width) :: rest, state, values => do
    let (result, next) ← decodeSpec step state words width (kind.rowVector (sliceOf values).len)
    match result with
    | .Err error => ok (.Err error, next)
    | .Ok row => gatherRows step kind rest next (values ++ [row])

/-- The collection shape precedes allocation of the outer vector. Each row is checked
and decoded before advancing to the next row. -/
def decodeRowsSpec {State : Type} (step : ReserveStep State) (state : State)
    (words : Slice (Slice PublicWord)) (widths : Slice Usize) (kind : RowKind) :
    DecodeResult State (alloc.vec.Vec (alloc.vec.Vec Rational)) :=
  if words.len = widths.len then
    let (available, next) := step (alloc.vec.Vec Rational) state widths.len
    if available then gatherRows step kind (words.val.zip widths.val) next []
    else ok (.Err .Allocation, next)
  else ok (.Err (.Shape kind.countVector widths.len words.len), state)

private theorem decode_word_eq (word : PublicWord) : patch_curl.decode_word word = decodeWordSpec word := by
  rfl

private theorem decode_loop_eq (words : Slice PublicWord) (values : alloc.vec.Vec Rational)
    (index : Usize) (counted : values.val.length = index.val) :
    witness.decode_loop words values index = (do
      let rest ← (words.val.drop index.val).mapM decodeWordSpec
      ok (pack (values.val ++ rest))) := by
  let body := fun s : alloc.vec.Vec Rational × Usize => witness.decode_loop.body words s.1 s.2
  change loop body (values, index) = _
  rw [loop.eq_1]
  by_cases inside : index.val < words.length
  · obtain ⟨next, advance, nextVal⟩ := nextIndex index inside words.property
    have step : body (values, index) = (do
      let value ← decodeWordSpec words.val[index.val]
      let out ← values.push value
      let i ← index + 1#usize
      ok (cont (out, i))) := by
      simp only [body, witness.decode_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
        read_slice words index inside, bind_tc_ok, decode_word_eq]
    rw [step, List.drop_eq_getElem_cons inside]
    simp only [List.mapM_cons, bind_assoc_eq]
    cases decodeWordSpec words.val[index.val] with
    | fail | div => rfl
    | ok value =>
      have room : values.val.length < Usize.max := counted ▸ inside.trans_le words.property
      obtain ⟨out, pushed, appended⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec values value room)
      have newPrefix : out.val.length = next.val := by simp [appended, counted, nextVal]
      simp only [bind_tc_ok, pushed, advance, pure_bind]
      have rest := decode_loop_eq words out next newPrefix
      simpa only [body, witness.decode_loop, appended, nextVal, List.append_assoc, List.singleton_append] using rest
  · have empty : words.val.drop index.val = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt inside)
    simp [body, witness.decode_loop.body, UScalar.lt_equiv, inside, empty, pure, pack_eq]
termination_by words.length - index.val
decreasing_by omega

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual

private theorem check_shape_eq (actual expected : Usize) (vector : ChainVector) :
    patch_curl.chain.check_shape actual expected vector =
      ok (if actual = expected then .Ok () else .Err (.Shape vector expected actual)) := by
  by_cases shape : actual = expected <;> simp [patch_curl.chain.check_shape, shape]

private theorem allocate_eq {State : Type} (step : ReserveStep State) (element : Type)
    (state : State) (capacity : Usize) :
    witness.allocate element (allocator step) state capacity =
      let (available, next) := step element state capacity
      ok ((if available then .Ok (alloc.vec.Vec.new element) else .Err .Allocation), next) := by
  cases reserved : step element state capacity with
  | mk allowed next => cases allowed <;> simp [witness.allocate, allocator, reserved]

/-- The extracted scalar decoder preserves shape and allocation errors, decoded words,
and the resulting allocator state. -/
theorem decode_eq {State : Type} (step : ReserveStep State) (state : State)
    (words : Slice PublicWord) (expected : Usize) (vector : ChainVector) :
    witness.decode (allocator step) state words expected vector = decodeSpec step state words expected vector := by
  by_cases shape : words.len = expected
  · cases reserved : step Rational state expected with
    | mk allowed next =>
      cases allowed with
      | false =>
        simp [witness.decode, check_shape_eq, shape, allocate_eq, reserved, decodeSpec]
      | true =>
        have run := decode_loop_eq words (alloc.vec.Vec.new Rational) 0#usize rfl
        simp [witness.decode, check_shape_eq, shape, allocate_eq, reserved, decodeSpec, run]
  · simp [witness.decode, check_shape_eq, shape, decodeSpec]

def borrowedRows : witness.WordRow (Slice PublicWord) :=
  ⟨Shared0SliceRationalValue.Insts.MaxPatch_curlChainWitnessWordRow.words⟩

def rowKind : witness.Rows → RowKind
  | .Full _ => .full
  | .Reduced _ => .reduced
  | .Reactions _ => .reactions

private def mapWidths {α : Type} (data : Slice α) (width : α → Usize) : Slice Usize :=
  ⟨data.val.map width, by simpa using data.property⟩

def rowWidths : witness.Rows → Slice Usize
  | .Full patches => mapWidths patches (fun p => p.patch.block.curl_gram.columns)
  | .Reduced blocks => mapWidths blocks (fun b => b.curl_gram.columns)
  | .Reactions seams => mapWidths seams (fun s => s.edges.len)

@[simp] theorem full_widths_val (patches : Slice RawPatch) :
    (rowWidths (.Full patches)).val = patches.val.map (fun p => p.patch.block.curl_gram.columns) := rfl

@[simp] theorem reduced_widths_val (blocks : Slice RawBlock) :
    (rowWidths (.Reduced blocks)).val = blocks.val.map (fun b => b.curl_gram.columns) := rfl

@[simp] theorem reaction_widths_val (seams : Slice RawSeam) :
    (rowWidths (.Reactions seams)).val = seams.val.map (fun s => s.edges.len) := rfl

private theorem mapWidths_len {α : Type} (data : Slice α) (width : α → Usize) :
    (mapWidths data width).len = data.len :=
  UScalar.eq_of_val_eq (by simp [mapWidths])

private theorem rows_count_eq (rows : witness.Rows) :
    rows.count = ok ((rowWidths rows).len, (rowKind rows).countVector) := by
  cases rows <;> simp [witness.Rows.count, rowWidths, rowKind, RowKind.countVector, mapWidths_len]

private theorem rows_row_eq (rows : witness.Rows) (index : Usize) (inside : index.val < (rowWidths rows).length) :
    rows.row index = ok ((rowWidths rows).val[index.val], (rowKind rows).rowVector index) := by
  cases rows with
  | Full patches =>
    have valid : index.val < patches.length := by simpa [Slice.length] using inside
    simp [witness.Rows.row, patch_curl.Block.columns, rowKind, RowKind.rowVector, read_slice patches index valid]
  | Reduced blocks =>
    have valid : index.val < blocks.length := by simpa [Slice.length] using inside
    simp [witness.Rows.row, patch_curl.Block.columns, rowKind, RowKind.rowVector, read_slice blocks index valid]
  | Reactions seams =>
    have valid : index.val < seams.length := by simpa [Slice.length] using inside
    simp [witness.Rows.row, rowKind, RowKind.rowVector, read_slice seams index valid]

private theorem decode_rows_loop_eq {State : Type} (step : ReserveStep State) (state : State)
    (words : Slice (Slice PublicWord)) (rows : witness.Rows) (values : alloc.vec.Vec (alloc.vec.Vec Rational))
    (index : Usize) (count : words.length = (rowWidths rows).length) (counted : values.val.length = index.val) :
    witness.decode_rows_loop (allocator step) borrowedRows state words rows values index =
      gatherRows step (rowKind rows) ((words.val.zip (rowWidths rows).val).drop index.val) state values.val := by
  have zipCount : (words.val.zip (rowWidths rows).val).length = words.length := by
    rw [List.length_zip]
    change min words.length (rowWidths rows).length = words.length
    rw [← count, Nat.min_self]
  let body := fun s : State × alloc.vec.Vec (alloc.vec.Vec Rational) × Usize =>
    witness.decode_rows_loop.body (allocator step) borrowedRows words rows s.1 s.2.1 s.2.2
  change loop body (state, values, index) = _
  rw [loop.eq_1]
  by_cases inside : index.val < words.length
  · have widthIndex := inside.trans_eq count
    have zipIndex := inside.trans_eq zipCount.symm
    have packedIndex : (sliceOf values.val).len = index := by
      apply UScalar.eq_of_val_eq
      simp [sliceOf_val values.property, counted]
    obtain ⟨next, advance, nextVal⟩ := nextIndex index inside words.property
    have runRow : body (state, values, index) = (do
      let (result, afterRow) ← decodeSpec step state words.val[index.val] (rowWidths rows).val[index.val]
        ((rowKind rows).rowVector index)
      match result with
      | .Err error => ok (done (.Err error, afterRow))
      | .Ok row => do
        let out ← values.push row
        let i ← index + 1#usize
        ok (cont (afterRow, out, i))) := by
      simp only [body, witness.decode_rows_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
        rows_row_eq rows index widthIndex, read_slice words index inside, bind_tc_ok, borrowedRows,
        Shared0SliceRationalValue.Insts.MaxPatch_curlChainWitnessWordRow.words, decode_eq]
      apply (bind_eq_iff ..).mpr
      rintro ⟨result, _⟩ _
      cases result <;> rfl
    rw [List.drop_eq_getElem_cons zipIndex]
    simp only [List.getElem_zip, gatherRows, packedIndex]
    cases decoded : decodeSpec step state words.val[index.val] (rowWidths rows).val[index.val]
        ((rowKind rows).rowVector index) with
    | fail | div => rw [runRow, decoded]; rfl
    | ok result =>
      obtain ⟨result, afterRow⟩ := result
      cases result with
      | Err error => rw [runRow, decoded]; rfl
      | Ok row =>
        have room : values.val.length < Usize.max := counted ▸ inside.trans_le words.property
        obtain ⟨out, pushed, appended⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec values row room)
        have newPrefix : out.val.length = next.val := by simp [appended, counted, nextVal]
        have advanced : body (state, values, index) = ok (cont (afterRow, out, next)) := by
          rw [runRow, decoded, bind_tc_ok]
          change (do
            let appended ← values.push row
            let i ← index + 1#usize
            ok (cont (afterRow, appended, i))) = _
          rw [pushed, bind_tc_ok, advance, bind_tc_ok]
        rw [advanced]
        change witness.decode_rows_loop (allocator step) borrowedRows afterRow words rows out next =
          gatherRows step (rowKind rows) ((words.val.zip (rowWidths rows).val).drop (index.val + 1)) afterRow
            (values.val ++ [row])
        have rest := decode_rows_loop_eq step afterRow words rows out next count newPrefix
        simpa only [appended, nextVal] using rest
  · have empty : ((words.val.zip (rowWidths rows).val).drop index.val) = [] :=
      List.drop_eq_nil_of_le (zipCount ▸ Nat.le_of_not_gt inside)
    simp [body, witness.decode_rows_loop.body, UScalar.lt_equiv, inside, empty, gatherRows, pack_eq]
termination_by words.length - index.val
decreasing_by omega

/-- The extracted row decoder follows the registered widths and reports the first public
error with the allocator state at that error. -/
theorem decode_rows_eq {State : Type} (step : ReserveStep State) (state : State)
    (words : Slice (Slice PublicWord)) (rows : witness.Rows) :
    witness.decode_rows (allocator step) borrowedRows state words rows =
      decodeRowsSpec step state words (rowWidths rows) (rowKind rows) := by
  by_cases shape : words.len = (rowWidths rows).len
  · have count : words.length = (rowWidths rows).length := by
      simpa only [Slice.len_val] using congrArg UScalar.val shape
    cases reserved : step (alloc.vec.Vec Rational) state (rowWidths rows).len with
    | mk allowed next =>
      cases allowed with
      | false =>
        simp [witness.decode_rows, rows_count_eq, check_shape_eq, shape, allocate_eq, reserved, decodeRowsSpec]
      | true =>
        have run := decode_rows_loop_eq step next words rows (alloc.vec.Vec.new (alloc.vec.Vec Rational))
          0#usize count rfl
        simp [witness.decode_rows, rows_count_eq, check_shape_eq, shape, allocate_eq, reserved, decodeRowsSpec, run]
  · simp [witness.decode_rows, rows_count_eq, check_shape_eq, shape, decodeRowsSpec]

/-- A successful scalar decode has the requested length and contains only wire words. -/
theorem decodeSpec_ok {State : Type} {step : ReserveStep State} {state next : State}
    {words : Slice PublicWord} {expected : Usize} {vector : ChainVector}
    {out : alloc.vec.Vec Rational} (run : decodeSpec step state words expected vector = ok (.Ok out, next)) :
    out.val.length = expected.val ∧ out.val.length = words.length ∧ ∀ w ∈ out.val, WireWord w := by
  by_cases shape : words.len = expected
  · cases reserved : step Rational state expected with
    | mk allowed newState =>
      cases allowed with
      | false => simp [decodeSpec, shape, reserved] at run
      | true =>
        cases decoded : words.val.mapM decodeWordSpec with
        | fail | div => simp [decodeSpec, shape, reserved, decoded] at run
        | ok values =>
          have length := List.mapM_Result_length decoded
          have fits : values.length ≤ Usize.max := length.symm ▸ words.property
          simp [decodeSpec, shape, reserved, decoded] at run
          obtain ⟨rfl, _⟩ := run
          rw [pack_val fits]
          refine ⟨by simpa [← shape, Slice.length] using length, length, ?_⟩
          intro value mem
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
          have inside : i < words.val.length := hi.trans_eq length
          have word := List.mapM_Result_ok decoded i inside
          exact decodeWordSpec_wire words.val[i] values[i] word
  · simp [decodeSpec, shape] at run

private theorem gatherRows_ok {State : Type} (step : ReserveStep State) (kind : RowKind)
    (rows : List (Slice PublicWord × Usize)) (state : State) (collected : List (alloc.vec.Vec Rational))
    {out : alloc.vec.Vec (alloc.vec.Vec Rational)} {next : State}
    (fits : collected.length + rows.length ≤ Usize.max)
    (wire : ∀ u ∈ collected, ∀ w ∈ u.val, WireWord w)
    (run : gatherRows step kind rows state collected = ok (.Ok out, next)) :
    out.val.map (fun row => row.val.length) = collected.map (fun row => row.val.length) ++ rows.map (fun row => row.2.val) ∧
      out.val.map (fun row => row.val.length) = collected.map (fun row => row.val.length) ++ rows.map (fun row => row.1.length) ∧
      ∀ u ∈ out.val, ∀ w ∈ u.val, WireWord w := by
  induction rows generalizing state collected with
  | nil =>
    simp [gatherRows] at run
    obtain ⟨rfl, _⟩ := run
    simpa [pack_val (by simpa using fits)] using wire
  | cons head tail ih =>
    obtain ⟨words, width⟩ := head
    cases decoded : decodeSpec step state words width (kind.rowVector (sliceOf collected).len) with
    | fail | div => simp [gatherRows, decoded] at run
    | ok result =>
      obtain ⟨result, afterRow⟩ := result
      cases result with
      | Err error => simp [gatherRows, decoded] at run
      | Ok row =>
        obtain ⟨size, submitted, wordsWire⟩ := decodeSpec_ok decoded
        have room : (collected ++ [row]).length + tail.length ≤ Usize.max := by
          simp only [List.length_append, List.length_cons, List.length_nil] at fits ⊢
          omega
        have allWire : ∀ u ∈ collected ++ [row], ∀ w ∈ u.val, WireWord w := by
          intro u present
          rcases List.mem_append.mp present with earlier | here
          · exact wire u earlier
          · have : u = row := by simpa using here
            exact this ▸ wordsWire
        have rest := ih afterRow (collected ++ [row]) room allWire (by simpa [gatherRows, decoded] using run)
        refine ⟨?_, ?_, rest.2.2⟩
        · simpa [List.map_append, List.append_assoc, size] using rest.1
        · simpa [List.map_append, List.append_assoc, submitted] using rest.2.1

/-- Success preserves the registered widths in order and decodes every entry as a wire word. -/
theorem decodeRowsSpec_ok {State : Type} {step : ReserveStep State} {state next : State}
    {words : Slice (Slice PublicWord)} {widths : Slice Usize} {kind : RowKind}
    {out : alloc.vec.Vec (alloc.vec.Vec Rational)}
    (run : decodeRowsSpec step state words widths kind = ok (.Ok out, next)) :
    out.val.map (fun row => row.val.length) = widths.val.map UScalar.val ∧
      out.val.map (fun row => row.val.length) = words.val.map Slice.length ∧
      ∀ u ∈ out.val, ∀ w ∈ u.val, WireWord w := by
  by_cases shape : words.len = widths.len
  · have lengths : words.val.length = widths.val.length := by
      simpa only [Slice.len_val, Slice.length] using congrArg UScalar.val shape
    cases reserved : step (alloc.vec.Vec Rational) state widths.len with
    | mk allowed newState =>
      cases allowed with
      | false => simp [decodeRowsSpec, shape, reserved] at run
      | true =>
        have fits : ([] : List (alloc.vec.Vec Rational)).length + (words.val.zip widths.val).length ≤ Usize.max := by
          simpa only [List.length_nil, Nat.zero_add, List.length_zip, lengths, min_self] using widths.property
        have folds := gatherRows_ok step kind _ newState [] fits (by simp)
          (by simpa [decodeRowsSpec, shape, reserved] using run)
        have widthMap : (words.val.zip widths.val).map (fun row => row.2.val) = widths.val.map UScalar.val := by
          simpa only [List.map_map, Function.comp_def] using
            congrArg (List.map UScalar.val) (List.map_snd_zip lengths.ge)
        have wordMap : (words.val.zip widths.val).map (fun row => row.1.length) = words.val.map Slice.length := by
          simpa only [List.map_map, Function.comp_def] using
            congrArg (List.map Slice.length) (List.map_fst_zip lengths.le)
        refine ⟨?_, ?_, folds.2.2⟩
        · simpa only [List.map_nil, List.nil_append, widthMap] using folds.1
        · simpa only [List.map_nil, List.nil_append, wordMap] using folds.2.1
  · simp [decodeRowsSpec, shape] at run

private theorem words_total (words : List PublicWord) : ∃ values, words.mapM decodeWordSpec = ok values := by
  induction words with
  | nil => exact ⟨[], rfl⟩
  | cons word words ih =>
    obtain ⟨value, decoded, _⟩ := from_word_spec (n := word.numerator) (denominator_pos word)
    obtain ⟨values, rest⟩ := ih
    exact ⟨value :: values, by simp [List.mapM_cons, decodeWordSpec, decoded, rest, pure]⟩

/-- Every scalar input yields a Rust result and the corresponding reserve state. -/
theorem decodeSpec_total {State : Type} (step : ReserveStep State) (state : State)
    (words : Slice PublicWord) (expected : Usize) (vector : ChainVector) :
    ∃ result next, decodeSpec step state words expected vector = ok (result, next) := by
  by_cases shape : words.len = expected
  · cases reserved : step Rational state expected with
    | mk available next =>
      cases available with
      | false => exact ⟨.Err .Allocation, next, by simp [decodeSpec, shape, reserved]⟩
      | true =>
        obtain ⟨values, decoded⟩ := words_total words.val
        exact ⟨.Ok (pack values), next, by simp [decodeSpec, shape, reserved, decoded]⟩
  · exact ⟨.Err (.Shape vector expected words.len), state, by simp [decodeSpec, shape]⟩

private theorem gatherRows_total {State : Type} (step : ReserveStep State) (kind : RowKind)
    (rows : List (Slice PublicWord × Usize)) (state : State) (collected : List (alloc.vec.Vec Rational)) :
    ∃ result next, gatherRows step kind rows state collected = ok (result, next) := by
  induction rows generalizing state collected with
  | nil => exact ⟨.Ok (pack collected), state, rfl⟩
  | cons head tail ih =>
    obtain ⟨words, width⟩ := head
    obtain ⟨result, afterRow, decoded⟩ := decodeSpec_total step state words width (kind.rowVector (sliceOf collected).len)
    cases result with
    | Err error => exact ⟨.Err error, afterRow, by simp [gatherRows, decoded]⟩
    | Ok row =>
      obtain ⟨result, next, rest⟩ := ih afterRow (collected ++ [row])
      exact ⟨result, next, by simpa [gatherRows, decoded] using rest⟩

/-- Every row collection yields a Rust result and the state at completion or first error. -/
theorem decodeRowsSpec_total {State : Type} (step : ReserveStep State) (state : State)
    (words : Slice (Slice PublicWord)) (widths : Slice Usize) (kind : RowKind) :
    ∃ result next, decodeRowsSpec step state words widths kind = ok (result, next) := by
  by_cases shape : words.len = widths.len
  · cases reserved : step (alloc.vec.Vec Rational) state widths.len with
    | mk available next =>
      cases available with
      | false => exact ⟨.Err .Allocation, next, by simp [decodeRowsSpec, shape, reserved]⟩
      | true => simpa [decodeRowsSpec, shape, reserved] using gatherRows_total step kind (words.val.zip widths.val) next []
  · exact ⟨.Err (.Shape kind.countVector widths.len words.len), state, by simp [decodeRowsSpec, shape]⟩

end Max.WhitneyWitnessDecode

/-- info: 'Max.WhitneyWitnessDecode.decode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitnessDecode.decode_eq

/-- info: 'Max.WhitneyWitnessDecode.decode_rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitnessDecode.decode_rows_eq

/-- info: 'Max.WhitneyWitnessDecode.decodeSpec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitnessDecode.decodeSpec_ok

/-- info: 'Max.WhitneyWitnessDecode.decodeRowsSpec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitnessDecode.decodeRowsSpec_ok

/-- info: 'Max.WhitneyWitnessDecode.decodeSpec_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitnessDecode.decodeSpec_total

/-- info: 'Max.WhitneyWitnessDecode.decodeRowsSpec_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitnessDecode.decodeRowsSpec_total
