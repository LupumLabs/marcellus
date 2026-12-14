import Max.Whitney.ExteriorCancellationAdmission
import Mathlib.Algebra.Order.Ring.Abs

/-! Admission of the registered unit-metric exterior path in its original sparse coordinates. -/

namespace Max.ExteriorPositivePathAdmission

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxExteriorCancellationSource.exterior_cancellation
open MaxExteriorCancellationSource.exterior_cancellation.positive_path
open Max.ExteriorCancellationAdmission (ModelAdmitted originalRow stencilWords defect_bounds_spec)

set_option autoImplicit false

def vertexAt (vertices : Slice ExteriorPathVertex) (j : Fin vertices.length) :
    ExteriorPathVertex := vertices.val[j.val]'j.isLt

def activeIndex (j : Nat) (swapped : Bool) : Nat := 3 * j + if swapped then 2 else 0

def dummyIndex (j : Nat) : Nat := 3 * j + 1

def weakIndex (j : Nat) (swapped : Bool) : Nat := 3 * j + if swapped then 0 else 2

/-- Original column IDs and signed numerators of every word of a sparse stencil. -/
def stencilValues (words : List ExteriorStencilTerm) : List (Nat × Int) :=
  words.map (fun word => (word.column.val, word.numerator.val))

def denominatorInt (model : ExteriorCancellationModel) : Int := model.denominator.val

def expectedActive (model : ExteriorCancellationModel) (vertices : Slice ExteriorPathVertex)
    (j : Fin vertices.length) : List (Nat × Int) :=
  let v := vertexAt vertices j
  let diagonal := (activeIndex j.val v.swapped, denominatorInt model)
  if next : j.val + 1 < vertices.length then
    [diagonal, (activeIndex (j.val + 1) (vertexAt vertices ⟨j.val + 1, next⟩).swapped, -v.edge.val)]
  else [diagonal]

def expectedWeak (vertices : Slice ExteriorPathVertex) (j : Fin vertices.length) :
    List (Nat × Int) :=
  let v := vertexAt vertices j
  if v.weak.val = 0 then [] else [(weakIndex j.val v.swapped, v.weak.val)]

/-- The complete registered row, including its owner and all of its nonzero words. -/
structure RowAdmitted (model : ExteriorCancellationModel) (vertex row : Nat)
    (expected : List (Nat × Int)) : Prop where
  in_bounds : row < model.defect.length
  owner : ∃ index : Usize, (model.defect.val[row]'in_bounds).owner = .Vertex index ∧
    index.val = vertex
  words_eq : stencilValues (originalRow model row) = expected

structure VertexAdmitted (model : ExteriorCancellationModel) (vertices : Slice ExteriorPathVertex)
    (j : Fin vertices.length) : Prop where
  root : j.val = 0 → (vertexAt vertices j).swapped = false ∧
    (vertexAt vertices j).weak.val = denominatorInt model
  weak_nonneg : 0 ≤ (vertexAt vertices j).weak.val
  weak_le_scale : (vertexAt vertices j).weak.val ≤ denominatorInt model
  edge : if j.val + 1 < vertices.length then
      (vertexAt vertices j).edge.val ≠ 0 ∧ 2 * |(vertexAt vertices j).edge.val| ≤ denominatorInt model
    else (vertexAt vertices j).edge.val = 0
  active : RowAdmitted model j.val (activeIndex j.val (vertexAt vertices j).swapped)
    (expectedActive model vertices j)
  dummy : RowAdmitted model j.val (dummyIndex j.val) [(dummyIndex j.val, denominatorInt model)]
  weak : RowAdmitted model j.val (weakIndex j.val (vertexAt vertices j).swapped)
    (expectedWeak vertices j)

/-- The captured constructor checks the path against the complete original model. -/
structure PathAdmitted (path : ExteriorPositivePath) : Prop where
  model_admitted : ModelAdmitted path.model
  prefix_pos : 0 < path.prefix_len.val
  prefix_bound : path.prefix_len.val ≤ 16
  prefix_lt : path.prefix_len.val < path.vertices.length
  state_columns : path.model.state_columns.val = 3 * path.vertices.length
  row_count : path.model.defect.length = 3 * path.vertices.length
  mask_length : path.model.retained_vertices.length = path.vertices.length
  retained : ∀ j : Fin path.vertices.length,
    path.model.retained_vertices.val[j.val]? = some (decide (j.val < path.prefix_len.val))
  target : ∃ numerator : Int, stencilValues path.model.target.val = [(0, numerator)] ∧
    2 * numerator = denominatorInt path.model
  vertex : ∀ j : Fin path.vertices.length, VertexAdmitted path.model path.vertices j

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

private theorem read_slot {α : Type} (xs : Slice α) (i : Usize) (inside : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]'inside) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem inside]

private theorem next_index {α : Type} (xs : Slice α) (i : Usize) (inside : i.val < xs.length) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  have fit : xs.length ≤ Usize.max := xs.length_ineq
  change i.val + 1 ≤ Usize.max
  omega

@[local simp] private theorem widen_i32 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  exact IScalar.val_mod_pow_greater_numBits _ _ (by decide)

@[local simp] private theorem widen_u32 (x : U32) :
    (UScalar.hcast .I64 x).val = (x.val : Int) := by
  have fit : (x.val : Int) ≤ IScalar.max .I64 := by scalar_tac
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I64 x fit

private theorem double_word (x : I32) : ∃ double : I64,
    2#i64 * IScalar.cast .I64 x = ok double ∧ double.val = 2 * x.val := by
  obtain ⟨double, run, value⟩ := spec_imp_exists (I64.mul_spec
    (x := 2#i64) (y := IScalar.cast .I64 x) (by scalar_tac) (by scalar_tac))
  exact ⟨double, run, by simpa using value⟩

private theorem negate_word (x : I32) : ∃ negative : I64,
    -. IScalar.cast .I64 x = ok negative ∧ negative.val = -x.val := by
  obtain ⟨negative, run, value⟩ := spec_imp_exists
    (HNeg.hNeg.step (IScalar.cast .I64 x) (by scalar_tac))
  exact ⟨negative, run, by simpa using value⟩

private theorem negate_scale (s : U32) : ∃ negative : I64,
    -. UScalar.hcast .I64 s = ok negative ∧ negative.val = -(s.val : Int) := by
  have not_min : (UScalar.hcast .I64 s).val ≠ IScalar.min .I64 := by
    simp only [widen_u32, IScalar.min, IScalarTy.numBits]
    omega
  obtain ⟨negative, run, value⟩ := spec_imp_exists
    (HNeg.hNeg.step (UScalar.hcast .I64 s) not_min)
  exact ⟨negative, run, by simpa using value⟩

private theorem scan_success {R : Type} (body : Usize → Result (ControlFlow Usize R))
    (size : Nat) (p : Fin size → Prop) (accept : R)
    (step : ∀ (i : Usize) (inside : i.val < size) (out : ControlFlow Usize R),
      body i = ok out → match out with
      | .cont next => next.val = i.val + 1 ∧ p ⟨i.val, inside⟩
      | .done reply => reply ≠ accept)
    (i : Usize) (run : loop body i = ok accept) :
    ∀ j : Fin size, i.val ≤ j.val → p j := by
  intro j lower
  have inside : i.val < size := lower.trans_lt j.isLt
  rw [loop.eq_1] at run
  cases transition : body i with
  | fail | div => simp [transition] at run
  | ok out =>
    rw [transition] at run
    cases out with
    | done reply =>
      have same : reply = accept := Result.ok.inj run
      exact (step i inside (.done reply) transition same).elim
    | cont next =>
      obtain ⟨value, here⟩ := step i inside (.cont next) transition
      by_cases same : j.val = i.val
      · have eq : j = ⟨i.val, inside⟩ := Fin.ext same
        exact eq ▸ here
      · exact scan_success body size p accept step next run j (by omega)
termination_by size - i.val
decreasing_by omega

private theorem stencil_empty (terms : Slice ExteriorStencilTerm) (i finish : Usize)
    (same : i.val = finish.val) : stencilWords terms i finish = [] := by
  apply List.drop_eq_nil_of_le
  simp [List.length_take, same]

private theorem stencil_cons (terms : Slice ExteriorStencilTerm) (i finish next : Usize)
    (inside : i.val < finish.val) (end_in : finish.val ≤ terms.length)
    (value : next.val = i.val + 1) :
    stencilWords terms i finish = terms.val[i.val]'(inside.trans_le end_in) ::
      stencilWords terms next finish := by
  have in_take : i.val < (terms.val.take finish.val).length := by
    simp [List.length_take, Nat.min_eq_left end_in, inside]
  simp only [stencilWords, value]
  rw [List.drop_eq_getElem_cons in_take, List.getElem_take]

private def optionalWord (column : Nat) (value : Int) : List (Nat × Int) :=
  if value = 0 then [] else [(column, value)]

private theorem stencil_checked_word (terms : Slice ExteriorStencilTerm)
    (i finish next column : Usize) (numerator : I64)
    (inside : i.val < finish.val) (end_in : finish.val ≤ terms.length)
    (value : next.val = i.val + 1)
    (same_column : (terms.val[i.val]'(inside.trans_le end_in)).column.val = column.val)
    (same_word : (terms.val[i.val]'(inside.trans_le end_in)).numerator.val = numerator.val) :
    stencilValues (stencilWords terms i finish) =
      (column.val, numerator.val) :: stencilValues (stencilWords terms next finish) := by
  rw [stencil_cons terms i finish next inside end_in value]
  simp [stencilValues, same_column, same_word]

private def checkWordThen (terms : Slice ExteriorStencilTerm) (i finish column : Usize)
    (numerator : I64) (proceed : Usize → Result Bool) : Result Bool := do
  if i = finish then ok false
  else
    let term ← Slice.index_usize terms i
    if term.column != column then ok false
    else
      let word ← lift (IScalar.cast .I64 term.numerator)
      if word != numerator then ok false
      else
        let next ← i + 1#usize
        proceed next

private theorem checkWordThen_sound (terms : Slice ExteriorStencilTerm) (i finish column : Usize)
    (numerator : I64) (proceed : Usize → Result Bool) (ordered : i.val ≤ finish.val)
    (end_in : finish.val ≤ terms.length)
    (run : checkWordThen terms i finish column numerator proceed = ok true) :
    ∃ next : Usize, next.val ≤ finish.val ∧
      stencilValues (stencilWords terms i finish) =
        [(column.val, numerator.val)] ++ stencilValues (stencilWords terms next finish) ∧
      proceed next = ok true := by
  by_cases same : i = finish
  · simp [checkWordThen, same] at run
  have inside : i.val < finish.val := by
    have different : i.val ≠ finish.val := fun h => same (UScalar.eq_of_val_eq h)
    omega
  have in_terms := inside.trans_le end_in
  let term := terms.val[i.val]'in_terms
  have read_term : terms.index_usize i = ok term := read_slot terms i in_terms
  by_cases same_column : term.column.val = column.val
  · by_cases same_word : term.numerator.val = numerator.val
    · obtain ⟨next, advance, value⟩ := next_index terms i in_terms
      have proceed_ok : proceed next = ok true := by
        simpa [checkWordThen, same, read_term, same_column, lift, same_word, advance] using run
      exact ⟨next, by omega,
        stencil_checked_word terms i finish next column numerator inside end_in value
          same_column same_word, proceed_ok⟩
    · simp [checkWordThen, same, read_term, same_column, lift, same_word] at run
  · simp [checkWordThen, same, read_term, same_column] at run

private def checkOptionalWordThen (terms : Slice ExteriorStencilTerm) (i finish column : Usize)
    (numerator : I64) (proceed : Usize → Result Bool) : Result Bool :=
  if numerator != 0#i64 then checkWordThen terms i finish column numerator proceed else proceed i

private theorem checkOptionalWordThen_sound (terms : Slice ExteriorStencilTerm)
    (i finish column : Usize) (numerator : I64) (proceed : Usize → Result Bool)
    (ordered : i.val ≤ finish.val) (end_in : finish.val ≤ terms.length)
    (run : checkOptionalWordThen terms i finish column numerator proceed = ok true) :
    ∃ next : Usize, next.val ≤ finish.val ∧
      stencilValues (stencilWords terms i finish) =
        optionalWord column.val numerator.val ++ stencilValues (stencilWords terms next finish) ∧
      proceed next = ok true := by
  by_cases zero : numerator = 0#i64
  · have zero_val : numerator.val = 0 := (IScalar.eq_equiv _ _).mp zero
    exact ⟨i, ordered, by simp [optionalWord, zero_val], by
      simpa [checkOptionalWordThen, zero] using run⟩
  · have nonzero_val : numerator.val ≠ 0 := fun h => zero ((IScalar.eq_equiv _ _).mpr h)
    simpa only [optionalWord, nonzero_val, if_false] using
      checkWordThen_sound terms i finish column numerator proceed ordered end_in
        (by simpa [checkOptionalWordThen, zero] using run)

private theorem owned_by_vertex_sound (original : ExteriorRowOwner) (vertex : Usize)
    (run : owned_by_vertex original vertex = ok true) : original = .Vertex vertex := by
  cases original <;> simp_all [owned_by_vertex]

private theorem row_matches_sound (model : ExteriorCancellationModel) (admitted : ModelAdmitted model)
    (row vertex : Usize) (diagonal : I64) (next : Usize) (coupling : I64)
    (inside : row.val < model.defect.length)
    (run : row_matches model row vertex diagonal next coupling = ok true) :
    RowAdmitted model vertex.val row.val
      (optionalWord row.val diagonal.val ++ optionalWord next.val coupling.val) := by
  obtain ⟨start, finish, bounds, start_value, end_value, words⟩ := defect_bounds_spec model row inside
  obtain ⟨ordered, end_in⟩ := admitted.row_range ⟨row.val, inside⟩
  have start_in : start.val ≤ finish.val := by simpa [start_value, end_value] using ordered
  have finish_in : finish.val ≤ model.entries.length := by simpa [end_value] using end_in
  simp only [row_matches, read_slot model.defect row inside, bind_tc_ok] at run
  obtain ⟨owned, owner_run, rest⟩ := bind_success run
  cases owned with
  | false => simp at rest
  | true =>
    have owner := owned_by_vertex_sound _ _ owner_run
    refine ⟨inside, ⟨vertex, owner, rfl⟩, ?_⟩
    simp only [if_true, bounds, bind_tc_ok] at rest
    let finishRow (last : Usize) : Result Bool := ok (last = finish)
    let checkCoupling (cursor : Usize) :=
      checkOptionalWordThen model.entries cursor finish next coupling finishRow
    change checkOptionalWordThen model.entries start finish row diagonal checkCoupling = ok true at rest
    obtain ⟨cursor, cursor_in, diagonal_words, rest⟩ :=
      checkOptionalWordThen_sound model.entries start finish row diagonal checkCoupling
        start_in finish_in rest
    obtain ⟨last, _, coupling_words, rest⟩ :=
      checkOptionalWordThen_sound model.entries cursor finish next coupling finishRow
        cursor_in finish_in rest
    have consumed : last = finish := by simpa [finishRow] using rest
    rw [← words, diagonal_words, coupling_words, stencil_empty _ _ _ (by rw [consumed])]
    simp [stencilValues]

private theorem triple_spec (vertex : Usize) (fits : 3 * vertex.val ≤ Usize.max) :
    ∃ base : Usize, 3#usize * vertex = ok base ∧ base.val = 3 * vertex.val := by
  exact spec_imp_exists (Usize.mul_spec (x := 3#usize) (y := vertex) fits)

/-- The captured active row uses the original physical index selected by the swap bit. -/
theorem active_index_spec (vertex : Usize) (swapped : Bool) (fits : 3 * vertex.val + 2 ≤ Usize.max) :
    ∃ row : Usize, active_index vertex swapped = ok row ∧ row.val = activeIndex vertex.val swapped := by
  obtain ⟨base, multiply, base_value⟩ := triple_spec vertex (by omega)
  let offset := if swapped then 2#usize else 0#usize
  have offset_value : offset.val = if swapped then 2 else 0 := by cases swapped <;> rfl
  have offset_bound : offset.val ≤ 2 := by rw [offset_value]; split <;> decide
  obtain ⟨row, add, value⟩ := spec_imp_exists
    (Usize.add_spec (x := base) (y := offset) (by omega))
  exact ⟨row, by cases swapped <;> simp_all [active_index, offset], by
    simpa [activeIndex, base_value, offset_value] using value⟩

private abbrev PathTransition := ControlFlow Usize (core.result.Result Unit ExteriorPathError)

private def StepChecked (out : PathTransition) (accepted : Usize → Prop) : Prop :=
  match out with
  | .cont after => accepted after
  | .done reply => reply ≠ .Ok ()

private theorem refused_step {out : PathTransition} {accepted : Usize → Prop}
    {error : ExteriorPathError} (run : ok (.done (.Err error)) = ok out) :
    StepChecked out accepted := by
  cases run
  simp [StepChecked]

private theorem StepChecked.imp {out : PathTransition} {p q : Usize → Prop}
    (checked : StepChecked out p) (refineNext : ∀ next, p next → q next) : StepChecked out q := by
  cases out with
  | done => exact checked
  | cont next => exact refineNext next checked

-- Both branches of the captured loop check these same three rows.
private def checkVertexRows (model : ExteriorCancellationModel) (i after next : Usize)
    (word : ExteriorPathVertex) : Result PathTransition := do
  let scale := UScalar.hcast .I64 model.denominator
  let active ← active_index i word.swapped
  let base ← 3#usize * i
  let dummy ← base + 1#usize
  let weak ← active_index i (¬ word.swapped)
  let coupling ← -. IScalar.cast .I64 word.edge
  let active_ok ← row_matches model active i scale next coupling
  if active_ok then
    let dummy_ok ← row_matches model dummy i scale 0#usize 0#i64
    if dummy_ok then
      let weak_num ← lift (IScalar.cast .I64 word.weak)
      let weak_ok ← row_matches model weak i weak_num 0#usize 0#i64
      if weak_ok then ok (.cont after) else ok (.done (.Err (.Row weak)))
    else ok (.done (.Err (.Row dummy)))
  else ok (.done (.Err (.Row active)))

private theorem checkVertexRows_sound (model : ExteriorCancellationModel)
    (admitted : ModelAdmitted model) (i after next : Usize) (word : ExteriorPathVertex)
    (block_in : 3 * i.val + 2 < model.defect.length) (out : PathTransition)
    (run : checkVertexRows model i after next word = ok out) :
    StepChecked out (fun resume => resume = after ∧
      RowAdmitted model i.val (activeIndex i.val word.swapped)
        ([(activeIndex i.val word.swapped, denominatorInt model)] ++
          optionalWord next.val (-word.edge.val)) ∧
      RowAdmitted model i.val (dummyIndex i.val) [(dummyIndex i.val, denominatorInt model)] ∧
      RowAdmitted model i.val (weakIndex i.val word.swapped)
        (optionalWord (weakIndex i.val word.swapped) word.weak.val)) := by
  have capacity : model.defect.length ≤ Usize.max := model.defect.length_ineq
  have fits : 3 * i.val + 2 ≤ Usize.max := by omega
  obtain ⟨active, active_call, active_value⟩ := active_index_spec i word.swapped fits
  obtain ⟨base, multiply, base_value⟩ := triple_spec i (by omega)
  obtain ⟨dummy, add, dummy_value⟩ := spec_imp_exists
    (Usize.add_spec (x := base) (y := 1#usize) (by change base.val + 1 ≤ Usize.max; omega))
  obtain ⟨weak, weak_call, weak_value⟩ := active_index_spec i (¬ word.swapped) fits
  obtain ⟨coupling, negate, coupling_value⟩ := negate_word word.edge
  have active_in : active.val < model.defect.length := by
    rw [active_value, activeIndex]
    split <;> omega
  have dummy_in : dummy.val < model.defect.length := by
    change dummy.val = base.val + 1 at dummy_value
    omega
  have weak_in : weak.val < model.defect.length := by
    rw [weak_value, activeIndex]
    split <;> omega
  have dummy_id : dummy.val = dummyIndex i.val := by
    simpa [dummyIndex, base_value] using dummy_value
  have weak_id : weak.val = weakIndex i.val word.swapped := by
    cases h : word.swapped <;> simpa [h, activeIndex, weakIndex] using weak_value
  have scale_nonzero : model.denominator.val ≠ 0 := Nat.ne_of_gt admitted.denominator_positive
  simp only [checkVertexRows, active_call, multiply, add, weak_call, negate, bind_tc_ok] at run
  obtain ⟨active_ok, active_row, rest⟩ := bind_success run
  cases active_ok with
  | false => exact refused_step rest
  | true =>
    simp only [if_true] at rest
    obtain ⟨dummy_ok, dummy_row, rest⟩ := bind_success rest
    cases dummy_ok with
    | false => exact refused_step rest
    | true =>
      simp only [if_true, lift, bind_tc_ok] at rest
      obtain ⟨weak_ok, weak_row, rest⟩ := bind_success rest
      cases weak_ok with
      | false => exact refused_step rest
      | true =>
        have next_eq : .cont after = out := Result.ok.inj rest
        subst out
        refine ⟨rfl, ?_, ?_, ?_⟩
        · simpa [active_value, denominatorInt, optionalWord, scale_nonzero, coupling_value] using
            row_matches_sound model admitted active i (UScalar.hcast .I64 model.denominator)
              next coupling active_in active_row
        · simpa [dummy_id, denominatorInt, optionalWord, scale_nonzero] using
            row_matches_sound model admitted dummy i (UScalar.hcast .I64 model.denominator)
              0#usize 0#i64 dummy_in dummy_row
        · simpa [weak_id, optionalWord] using
            row_matches_sound model admitted weak i (IScalar.cast .I64 word.weak)
              0#usize 0#i64 weak_in weak_row

private def bindBody (model : ExteriorCancellationModel) (vertices : Slice ExteriorPathVertex)
    (prefixLen : Usize) : Usize → Result PathTransition :=
  bind_vertices_loop.body model.state_columns model.denominator model.retained_vertices
    model.defect model.entries model.target vertices prefixLen (UScalar.hcast .I64 model.denominator)

private def CheckedVertex (model : ExteriorCancellationModel) (vertices : Slice ExteriorPathVertex)
    (prefixLen : Usize) (j : Fin vertices.length) : Prop :=
  model.retained_vertices.val[j.val]? = some (decide (j.val < prefixLen.val)) ∧
    VertexAdmitted model vertices j

private theorem bind_vertices_step (model : ExteriorCancellationModel) (admitted : ModelAdmitted model)
    (vertices : Slice ExteriorPathVertex) (prefixLen : Usize)
    (rows : model.defect.length = 3 * vertices.length)
    (mask_length : model.retained_vertices.length = vertices.length)
    (root : ∀ j : Fin vertices.length, j.val = 0 → (vertexAt vertices j).swapped = false ∧
      (vertexAt vertices j).weak.val = denominatorInt model)
    (i : Usize) (inside : i.val < vertices.length) (out : PathTransition)
    (run : bindBody model vertices prefixLen i = ok out) :
    StepChecked out (fun after => after.val = i.val + 1 ∧
      CheckedVertex model vertices prefixLen ⟨i.val, inside⟩) := by
  let j : Fin vertices.length := ⟨i.val, inside⟩
  let word := vertexAt vertices j
  have mask_in : i.val < model.retained_vertices.length := by rwa [mask_length]
  let flag := model.retained_vertices.val[i.val]'mask_in
  have read_flag : model.retained_vertices.index_usize i = ok flag := read_slot _ _ mask_in
  have read_word : vertices.index_usize i = ok word := read_slot _ _ inside
  have loop_condition : i < Slice.len vertices := by simpa using inside
  simp only [bindBody, bind_vertices_loop.body, loop_condition, if_true, read_flag, bind_tc_ok] at run
  split at run
  · exact refused_step run
  rename_i region_pass
  have region : model.retained_vertices.val[j.val]? = some (decide (j.val < prefixLen.val)) := by
    simpa [j, flag, List.getElem?_eq_getElem mask_in] using region_pass
  simp only [read_word, lift, bind_tc_ok] at run
  split at run
  · exact refused_step run
  rename_i weak_lower
  have weak_nonneg : 0 ≤ word.weak.val := by simpa using weak_lower
  split at run
  · exact refused_step run
  rename_i weak_upper
  have weak_le_scale : word.weak.val ≤ denominatorInt model := by
    simpa [denominatorInt] using weak_upper
  obtain ⟨after, advance, after_value⟩ := next_index vertices i inside
  simp only [advance, bind_tc_ok] at run
  have checked_rows (next : Usize)
      (edge_range : if i.val + 1 < vertices.length then
          word.edge.val ≠ 0 ∧ 2 * |word.edge.val| ≤ denominatorInt model else word.edge.val = 0)
      (active_words : [(activeIndex i.val word.swapped, denominatorInt model)] ++
        optionalWord next.val (-word.edge.val) = expectedActive model vertices j)
      (row_run : checkVertexRows model i after next word = ok out) :
      StepChecked out (fun resume => resume.val = i.val + 1 ∧ CheckedVertex model vertices prefixLen j) := by
    have complete := checkVertexRows_sound model admitted i after next word (by omega) out row_run
    apply complete.imp
    rintro resume ⟨rfl, active, dummy, weak⟩
    exact ⟨after_value, region,
      ⟨root j, weak_nonneg, weak_le_scale, edge_range, active_words ▸ active, dummy, weak⟩⟩
  by_cases next_in : i.val + 1 < vertices.length
  · have go : after < Slice.len vertices := by simpa [after_value] using next_in
    simp only [go, if_true] at run
    split at run
    · exact refused_step run
    rename_i edge_nonzero
    have edge_ne : word.edge.val ≠ 0 := by simpa [IScalar.eq_equiv] using edge_nonzero
    obtain ⟨double, multiply, double_value⟩ := double_word word.edge
    obtain ⟨negative, negate, negative_value⟩ := negate_scale model.denominator
    simp only [multiply, negate, bind_tc_ok] at run
    split at run
    · exact refused_step run
    rename_i lower
    have signed_lower : -denominatorInt model ≤ 2 * word.edge.val := by
      simpa [denominatorInt, double_value, negative_value] using lower
    split at run
    · exact refused_step run
    rename_i upper
    have signed_upper : 2 * word.edge.val ≤ denominatorInt model := by
      simpa [denominatorInt, double_value] using upper
    have edge_bound : 2 * |word.edge.val| ≤ denominatorInt model := by
      rcases le_or_gt 0 word.edge.val with edge_pos | edge_neg
      · rwa [abs_of_nonneg edge_pos]
      · rw [abs_of_neg edge_neg]; omega
    let next_j : Fin vertices.length := ⟨i.val + 1, next_in⟩
    have read_next : vertices.index_usize after = ok (vertexAt vertices next_j) := by
      simp [Slice.index_usize, after_value, vertexAt, next_j, List.getElem?_eq_getElem next_in]
    have capacity : model.defect.length ≤ Usize.max := model.defect.length_ineq
    obtain ⟨next, next_call, next_value⟩ :=
      active_index_spec after (vertexAt vertices next_j).swapped (by omega)
    simp only [read_next, next_call, bind_tc_ok] at run
    apply checked_rows next (by simp [next_in, edge_ne, edge_bound]) _ run
    simp [expectedActive, optionalWord, j, word, next_in, edge_ne, next_value, after_value, next_j]
  · have stop : ¬after < Slice.len vertices := by simpa [after_value] using next_in
    simp only [stop, if_false] at run
    split at run
    · exact refused_step run
    rename_i edge_zero
    have terminal : word.edge.val = 0 := by simpa using edge_zero
    apply checked_rows 0#usize (by simp [next_in, terminal]) _ run
    simp [expectedActive, optionalWord, j, word, next_in, terminal]

private theorem bind_vertices_sound (model : ExteriorCancellationModel) (admitted : ModelAdmitted model)
    (vertices : Slice ExteriorPathVertex) (prefixLen : Usize)
    (rows : model.defect.length = 3 * vertices.length)
    (mask_length : model.retained_vertices.length = vertices.length)
    (root : ∀ j : Fin vertices.length, j.val = 0 → (vertexAt vertices j).swapped = false ∧
      (vertexAt vertices j).weak.val = denominatorInt model)
    (run : bind_vertices model vertices prefixLen = ok (.Ok ())) :
    ∀ j : Fin vertices.length, CheckedVertex model vertices prefixLen j := by
  have loop_run : loop (bindBody model vertices prefixLen) 0#usize = ok (.Ok ()) := run
  intro j
  exact scan_success (bindBody model vertices prefixLen) vertices.length
    (CheckedVertex model vertices prefixLen) (.Ok ())
    (by
      intro i inside out run_step
      have checked := bind_vertices_step model admitted vertices prefixLen rows mask_length root
        i inside out run_step
      cases out <;> exact checked) 0#usize loop_run
    j (Nat.zero_le _)

/-- Success of the captured path constructor preserves its inputs and verifies every original row. -/
theorem new_sound {model : ExteriorCancellationModel} {vertices : Slice ExteriorPathVertex}
    {prefixLen : Usize} {path : ExteriorPositivePath} (admitted : ModelAdmitted model)
    (run : ExteriorPositivePath.new model vertices prefixLen = ok (.Ok path)) :
    path = ⟨model, vertices, prefixLen⟩ ∧ PathAdmitted path := by
  unfold ExteriorPositivePath.new at run
  by_cases prefix_zero : prefixLen = 0#usize
  · rw [if_pos prefix_zero] at run
    cases (Result.ok.inj run)
  rw [if_neg prefix_zero] at run
  have prefix_pos : 0 < prefixLen.val := Nat.pos_of_ne_zero (by
    simpa [UScalar.eq_equiv] using prefix_zero)
  by_cases prefix_too_long : prefixLen > MAX_PREFIX
  · rw [if_pos prefix_too_long] at run
    cases (Result.ok.inj run)
  rw [if_neg prefix_too_long] at run
  have max_prefix : MAX_PREFIX.val = 16 := by rw [MAX_PREFIX.eq_1]; rfl
  have prefix_bound : prefixLen.val ≤ 16 := by simpa [max_prefix] using prefix_too_long
  by_cases prefix_inside : prefixLen >= Slice.len vertices
  · rw [if_pos prefix_inside] at run
    cases (Result.ok.inj run)
  rw [if_neg prefix_inside] at run
  have prefix_lt : prefixLen.val < vertices.length := by simpa using prefix_inside
  obtain ⟨multiple, multiple_run, multiple_value⟩ := spec_imp_exists
    (core.num.Usize.is_multiple_of.spec model.state_columns 3#usize)
  cases multiple with
  | false => simp [multiple_run] at run
  | true =>
    simp only [multiple_run, bind_tc_ok, if_true] at run
    have divisible : model.state_columns.val % 3 = 0 := by simpa using multiple_value
    obtain ⟨size, divide, divide_value⟩ := spec_imp_exists
      (Usize.div_spec model.state_columns (y := 3#usize) (by decide))
    simp only [divide, bind_tc_ok] at run
    split at run
    · cases (Result.ok.inj run)
    rename_i size_eq
    have count : model.state_columns.val / 3 = vertices.length := by simpa [divide_value] using size_eq
    have columns : model.state_columns.val = 3 * vertices.length := by omega
    split at run
    · cases (Result.ok.inj run)
    rename_i defect_eq
    have defect_count : model.state_columns.val = model.defect.length := by simpa using defect_eq
    have rows : model.defect.length = 3 * vertices.length := defect_count.symm.trans columns
    split at run
    · cases (Result.ok.inj run)
    rename_i retained_eq
    have mask_length : model.retained_vertices.length = vertices.length := by simpa using retained_eq
    have root_in : (0#usize).val < vertices.length := by change 0 < vertices.length; omega
    let root := vertexAt vertices ⟨0, root_in⟩
    have read_root : vertices.index_usize 0#usize = ok root := read_slot _ _ root_in
    simp only [lift, read_root, bind_tc_ok] at run
    split at run
    · cases (Result.ok.inj run)
    rename_i unswapped
    split at run
    · cases (Result.ok.inj run)
    rename_i root_scale
    have root_checked (j : Fin vertices.length) (is_root : j.val = 0) :
        (vertexAt vertices j).swapped = false ∧
          (vertexAt vertices j).weak.val = denominatorInt model := by
      have same : j = ⟨0, root_in⟩ := Fin.ext is_root
      subst j
      exact ⟨by simpa using unswapped, by simpa [denominatorInt] using root_scale⟩
    split at run
    · cases (Result.ok.inj run)
    rename_i target_eq
    have target_length : model.target.length = 1 := by simpa using target_eq
    have target_in : (0#usize).val < model.target.length := by simp [target_length]
    let term := model.target.val[0]'target_in
    have read_target : model.target.index_usize 0#usize = ok term := read_slot _ _ target_in
    simp only [read_target, bind_tc_ok] at run
    split at run
    · cases (Result.ok.inj run)
    rename_i target_column
    have column_zero : term.column.val = 0 := by simpa using target_column
    obtain ⟨double, multiply, double_value⟩ := double_word term.numerator
    simp only [multiply, bind_tc_ok] at run
    split at run
    · cases (Result.ok.inj run)
    rename_i target_scale
    have half_scale : 2 * term.numerator.val = denominatorInt model := by
      simpa [denominatorInt, double_value] using target_scale
    have singleton : model.target.val = [term] := by
      obtain ⟨word, eq_words⟩ := List.length_eq_one_iff.mp target_length
      have term_eq : term = word := by
        have word_read : model.target.val[0]? = some term := List.getElem?_eq_getElem target_in
        rw [eq_words] at word_read
        exact Option.some.inj word_read.symm
      exact eq_words.trans (congrArg (fun t => [t]) term_eq.symm)
    obtain ⟨reply, bind_run, result_run⟩ := bind_success run
    cases reply with
    | Err error => simp at result_run
    | Ok payload =>
      cases payload
      have identity : (⟨model, vertices, prefixLen⟩ : ExteriorPositivePath) = path := by
        simpa using result_run
      subst path
      have checked := bind_vertices_sound model admitted vertices prefixLen rows mask_length
        root_checked bind_run
      refine ⟨rfl, ⟨admitted, prefix_pos, prefix_bound, prefix_lt, columns, rows, mask_length,
        fun j => (checked j).1, ⟨term.numerator.val, ?_, half_scale⟩, fun j => (checked j).2⟩⟩
      simp [stencilValues, singleton, column_zero]

/-- The model and path constructor successes together register the supplied original directories. -/
theorem constructors_sound {stateColumns : Usize} {denominator : U32} {retained : Slice Bool}
    {defect : Slice ExteriorDefectRow} {entries target : Slice ExteriorStencilTerm}
    {model : ExteriorCancellationModel} {vertices : Slice ExteriorPathVertex}
    {prefixLen : Usize} {path : ExteriorPositivePath}
    (model_run : ExteriorCancellationModel.new stateColumns denominator retained defect entries target =
      ok (.Ok model)) (path_run : ExteriorPositivePath.new model vertices prefixLen = ok (.Ok path)) :
    model = ⟨stateColumns, denominator, retained, defect, entries, target⟩ ∧
      path = ⟨model, vertices, prefixLen⟩ ∧ PathAdmitted path := by
  obtain ⟨preserved, admitted⟩ := Max.ExteriorCancellationAdmission.new_sound model_run
  exact ⟨preserved, new_sound admitted path_run⟩

end Max.ExteriorPositivePathAdmission

/-- info: 'Max.ExteriorPositivePathAdmission.active_index_spec' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathAdmission.active_index_spec

/-- info: 'Max.ExteriorPositivePathAdmission.new_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathAdmission.new_sound

/-- info: 'Max.ExteriorPositivePathAdmission.constructors_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathAdmission.constructors_sound
