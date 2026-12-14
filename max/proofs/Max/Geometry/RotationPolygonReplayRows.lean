import Max.Geometry.RotationPolygonReplayArithmetic

/-! Soundness of the captured sparse row checker, including its wire bounds. -/

namespace Max.RotationPolygonReplay

open Aeneas Aeneas.Std Result ControlFlow WP
open AttenuatedPolygonCertificate (ExactRow Vertex damping transform)
open MaxRotationPolygonSource.rotation_polygon
open MaxRotationPolygonSource.rotation_polygon.replay
open MaxRotationPolygonSource.rotation_polygon.words
open RotationPolygonWords

set_option autoImplicit false

structure RowTermValid (vertices : Slice PolygonVertex) (width : ℕ) (t : PolygonWeight) : Prop where
  index_lt : t.vertex.val < vertices.length
  weight_fits : wordValue t.numerator.magnitude < radix ^ width
  unsigned : integerValue t.numerator = (wordValue t.numerator.magnitude : ℤ)

structure RowWordsValid (vertices : Slice PolygonVertex) (r : PolygonRotationRow) (width : ℕ) : Prop where
  term_count : 0 < r.term_count.val ∧ r.term_count.val ≤ 3
  denominator_pos : 0 < wordValue r.denominator
  denominator_fits : wordValue r.denominator < radix ^ width
  terms : ∀ t ∈ r.terms.val.take r.term_count.val, RowTermValid vertices width t

/-- The default gives a total decoding. Accepted rows prove the vertex index in range. -/
def termVertex (vertices : Slice PolygonVertex) (term : PolygonWeight) : Vertex :=
  (vertices.val[term.vertex.val]?.map vertexValue).getD (0, 0)

def rowTerms (vertices : Slice PolygonVertex) (r : PolygonRotationRow) : List (ℚ × Vertex) :=
  (r.terms.val.take r.term_count.val).map fun t =>
    ((integerValue t.numerator : ℚ) / (wordValue r.denominator : ℚ), termVertex vertices t)

private def unsignedTerms (vertices : Slice PolygonVertex) (terms : List PolygonWeight) :
    List (ℕ × Vertex) :=
  terms.map fun t => (wordValue t.numerator.magnitude, termVertex vertices t)

private theorem read_slice {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    s.index_usize i = ok s.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact run

private theorem read_array (terms : Std.Array PolygonWeight 3#usize) (i : Usize)
    (h : i.val < terms.val.length) : terms.index_usize i = ok terms.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Std.Array.index_usize_spec terms i h)
  exact run

private theorem result_success {α β : Type} {op : Result α} {next : α → Result β} {res : β}
    (run : (do let x ← op; next x) = ok res) : ∃ x, op = ok x ∧ next x = ok res := by
  cases op with
  | ok x => exact ⟨x, rfl, run⟩
  | fail e => simp at run
  | div => simp at run

private theorem termVertex_get (vertices : Slice PolygonVertex) (term : PolygonWeight)
    (h : term.vertex.val < vertices.length) : termVertex vertices term = vertexValue vertices.val[term.vertex.val] := by
  simp [termVertex, List.getElem?_eq_getElem h]

private structure RowPrefix (vertices : Slice PolygonVertex) (width : ℕ)
    (total : RowSum) (terms : List PolygonWeight) : Prop where
  denominator_pos : 0 < wideValue total.denominator
  valid : ∀ t ∈ terms, RowTermValid vertices width t
  weight_sum : wideValue total.weight = ((unsignedTerms vertices terms).map Prod.fst).sum
  x_sum : coordinateValue total.x / (wideValue total.denominator : ℚ) =
    ((unsignedTerms vertices terms).map (fun t => (t.1 : ℚ) * t.2.1)).sum
  y_sum : coordinateValue total.y / (wideValue total.denominator : ℚ) =
    ((unsignedTerms vertices terms).map (fun t => (t.1 : ℚ) * t.2.2)).sum

private theorem empty_prefix (vertices : Slice PolygonVertex) (width : ℕ) :
    RowPrefix vertices width RowSum.EMPTY [] := by
  constructor <;> simp [RowSum.EMPTY, unsignedTerms]

private theorem append_prefix {vertices : Slice PolygonVertex} {width : ℕ} {total next : RowSum}
    {terms : List PolygonWeight} {term : PolygonWeight} (invariant : RowPrefix vertices width total terms)
    (valid : RowTermValid vertices width term)
    (positive : ∀ v ∈ vertices.val, 0 < wordValue v.denominator)
    (pushed : total.push (vertices.val[term.vertex.val]'valid.index_lt) term.numerator.magnitude = ok (some next)) :
    RowPrefix vertices width next (terms ++ [term]) := by
  let vertex := vertices.val[term.vertex.val]'valid.index_lt
  have hd := positive vertex (List.getElem_mem valid.index_lt)
  obtain ⟨dValue, wValue, xValue, yValue⟩ :=
    row_sum_push_sound total next vertex term.numerator.magnitude invariant.denominator_pos hd pushed
  have read : termVertex vertices term = vertexValue vertex := termVertex_get vertices term valid.index_lt
  refine ⟨by rw [dValue]; exact Nat.mul_pos invariant.denominator_pos hd, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact invariant.valid t ht
    · have same : t = term := by simpa using ht
      simpa [same] using valid
  · rw [wValue, invariant.weight_sum]
    simp [unsignedTerms, List.sum_append]
  · rw [xValue, invariant.x_sum, ← read]
    simp [unsignedTerms, List.sum_append]
  · rw [yValue, invariant.y_sum, ← read]
    simp [unsignedTerms, List.sum_append]

private theorem collect_loop_sound (vertices : Slice PolygonVertex)
    (terms : Std.Array PolygonWeight 3#usize) (count i : Usize) (width : U8) (total out : RowSum)
    (small : count.val ≤ 3) (past : i.val ≤ count.val)
    (positive : ∀ v ∈ vertices.val, 0 < wordValue v.denominator)
    (invariant : RowPrefix vertices width.val total (terms.val.take i.val))
    (run : collect_row_loop vertices terms count width total i = ok (.Ok out)) :
    RowPrefix vertices width.val out (terms.val.take count.val) := by
  let body (state : RowSum × Usize) := collect_row_loop.body vertices terms count width state.1 state.2
  let resume := fun flow => match flow with
    | cont next => loop body next
    | done result => ok result
  have step : loop body (total, i) = (do let flow ← body (total, i); resume flow) := by
    rw [loop.eq_1]
    cases body (total, i) with
    | ok flow => cases flow <;> rfl
    | fail _ => rfl
    | div => rfl
  change loop body (total, i) = _ at run
  rw [step] at run
  dsimp only [body] at run
  by_cases more : i.val < count.val
  · have inside : i.val < terms.val.length := by rw [terms.property]; change i.val < 3; omega
    let term := terms.val[i.val]
    have read : terms.index_usize i = ok term := read_array terms i inside
    simp only [collect_row_loop.body, if_pos (show i < count from more), read, bind_tc_ok,
      UScalar.le_equiv, Slice.len_val] at run
    have inVertices : term.vertex.val < vertices.length := by
      by_contra bound
      simp [resume, Nat.le_of_not_gt bound] at run
    simp only [if_neg (Nat.not_le.mpr inVertices), fits_spec, bind_tc_ok] at run
    have fits : wordValue term.numerator.magnitude < radix ^ width.val := by
      by_contra notFits
      simp [resume, notFits] at run
    simp only [fits, decide_true, if_true, is_zero_spec, bind_tc_ok,
      read_slice vertices term.vertex inVertices] at run
    have signOK : term.numerator.negative = true → wordValue term.numerator.magnitude = 0 := by
      intro sign
      by_contra nonzero
      simp [resume, sign, nonzero] at run
    have unsigned : integerValue term.numerator = (wordValue term.numerator.magnitude : ℤ) := by
      cases sign : term.numerator.negative
      · simp [integerValue, signedMagnitude, sign]
      · simp [integerValue, signedMagnitude, sign, signOK sign]
    have fit : i.val + (1#usize : Usize).val ≤ Usize.max := by scalar_tac
    obtain ⟨j, inc, jValue⟩ := spec_imp_exists (Usize.add_spec fit)
    change j.val = i.val + 1 at jValue
    have advanced : ∃ next, total.push (vertices.val[term.vertex.val]'inVertices)
        term.numerator.magnitude = ok (some next) ∧ loop body (next, j) = ok (.Ok out) := by
      cases sign : term.numerator.negative
      · simp only [sign, Bool.false_eq_true, if_false, bind_assoc_eq] at run
        obtain ⟨next, pushed, run⟩ := checked_option_success run (by simp [resume])
        simp only [inc, bind_tc_ok, resume] at run
        exact ⟨next, pushed, run⟩
      · simp only [sign, signOK sign, decide_true, if_true, bind_assoc_eq] at run
        obtain ⟨next, pushed, run⟩ := checked_option_success run (by simp [resume])
        simp only [inc, bind_tc_ok, resume] at run
        exact ⟨next, pushed, run⟩
    obtain ⟨next, pushed, reduced⟩ := advanced
    have nextPrefix := append_prefix invariant ⟨inVertices, fits, unsigned⟩ positive pushed
    rw [← List.take_succ_eq_append_getElem inside, ← jValue] at nextPrefix
    exact collect_loop_sound vertices terms count j width next out small (by omega) positive nextPrefix reduced
  · simp only [collect_row_loop.body, if_neg (show ¬ i < count from more), bind_tc_ok, resume,
      ok.injEq, core.result.Result.Ok.injEq] at run
    subst out
    have finished : i.val = count.val := by omega
    simpa only [finished] using invariant
termination_by count.val - i.val
decreasing_by omega

private theorem collect_sound (vertices : Slice PolygonVertex)
    (terms : Std.Array PolygonWeight 3#usize) (count : Usize) (width : U8) (out : RowSum)
    (small : count.val ≤ 3) (positive : ∀ v ∈ vertices.val, 0 < wordValue v.denominator)
    (run : collect_row vertices terms count width = ok (.Ok out)) :
    RowPrefix vertices width.val out (terms.val.take count.val) :=
  collect_loop_sound vertices terms count 0#usize width RowSum.EMPTY out small (by simp) positive
    (by simpa using empty_prefix vertices width.val) run

/-- A successful sparse row has valid inputs and yields the exact convex combination. -/
theorem check_row_sound (vertices : Slice PolygonVertex) (sourceIndex : Usize)
    (row : PolygonRotationRow) (width : U8) (powers : Damping) (b : ℕ)
    (sourceBound : sourceIndex.val < vertices.length)
    (positive : ∀ v ∈ vertices.val, 0 < wordValue v.denominator)
    (numerator : powers.numerator.val = 2 ^ b - 1)
    (denominator : powers.rotation_denominator.val = 5 * 2 ^ b)
    (run : check_row vertices sourceIndex row width powers = ok (.Ok ())) :
    RowWordsValid vertices row width.val ∧
      ExactRow (vertexCoordinates vertices) (transform (damping b) (vertexValue vertices.val[sourceIndex.val]))
        (rowTerms vertices row) := by
  let count := UScalar.cast .Usize row.term_count
  have countRun : lift (UScalar.cast .Usize row.term_count) = ok count := rfl
  have countValue : count.val = row.term_count.val := U8.cast_Usize_val_eq row.term_count
  simp only [check_row, countRun, bind_tc_ok, UScalar.eq_equiv, UScalar.lt_equiv, countValue,
    show (0#usize : Usize).val = 0 by rfl, show (3#usize : Usize).val = 3 by rfl] at run
  have nonempty : 0 < row.term_count.val := by
    by_contra h
    have zero : row.term_count.val = 0 := by omega
    simp [zero] at run
  have small : row.term_count.val ≤ 3 := by
    by_contra h
    have bigger : 3 < row.term_count.val := by omega
    simp [nonempty.ne', bigger] at run
  have fits : wordValue row.denominator < radix ^ width.val := by
    by_contra notFits
    simp [nonempty.ne', Nat.not_lt.mpr small, fits_spec, notFits] at run
  have hW : 0 < wordValue row.denominator := by
    by_contra h
    have zero : wordValue row.denominator = 0 := by omega
    simp [nonempty.ne', Nat.not_lt.mpr small, fits_spec, is_zero_spec, zero] at run
  have sourceRun := read_slice vertices sourceIndex sourceBound
  obtain ⟨w, wRun, wValue⟩ := from_word_spec row.denominator
  simp only [nonempty.ne', Nat.not_lt.mpr small, fits_spec, fits, is_zero_spec, hW.ne',
    if_false, if_true, decide_true, decide_false, Bool.false_eq_true, bind_tc_ok, wRun, sourceRun,
    equal_spec] at run
  obtain ⟨result, collect, run⟩ := result_success run
  cases result with
  | Err e => simp at run
  | Ok total =>
    have invariant := collect_sound vertices row.terms count width total (by simpa only [countValue] using small)
      positive collect
    rw [countValue] at invariant
    have hweights : wideValue total.weight = wordValue row.denominator := by
      by_contra h
      simp [wValue, h] at run
    simp only [wValue, hweights, decide_true, if_true] at run
    obtain ⟨verdict, transport, run⟩ := checked_option_success run (by simp)
    have yes : verdict = true := by cases verdict <;> simp_all
    subst verdict
    let source := vertices.val[sourceIndex.val]
    have hd := positive source (List.getElem_mem sourceBound)
    obtain ⟨sumX, sumY⟩ := transport_matches_sound total source row.denominator powers b numerator denominator
      invariant.denominator_pos hd hW transport
    refine ⟨⟨⟨nonempty, small⟩, hW, fits, invariant.valid⟩, ?_⟩
    rw [invariant.weight_sum] at hweights
    rw [invariant.x_sum] at sumX
    rw [invariant.y_sum] at sumY
    have same : rowTerms vertices row = (unsignedTerms vertices
        (row.terms.val.take row.term_count.val)).map fun t =>
          ((t.1 : ℚ) / wordValue row.denominator, t.2) := by
      simp only [rowTerms, unsignedTerms, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro t ht
      rw [(invariant.valid t ht).unsigned, Int.cast_natCast]
    rw [same]
    apply exact_row_of_totals hW _ hweights sumX sumY
    intro t ht
    obtain ⟨wire, hw, rfl⟩ := List.mem_map.mp ht
    have valid := invariant.valid wire hw
    rw [termVertex_get vertices wire valid.index_lt]
    exact vertexValue_mem (List.getElem_mem valid.index_lt)

end Max.RotationPolygonReplay

/-- info: 'Max.RotationPolygonReplay.check_row_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonReplay.check_row_sound
