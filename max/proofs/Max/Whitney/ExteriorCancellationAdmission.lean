import Max.Generated.ExteriorCancellationSource
import Mathlib.Order.Fin.Basic

/-! Admission and retained row support for the captured exact-cancellation checker. -/

namespace Max.ExteriorCancellationAdmission

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxExteriorCancellationSource.exterior_cancellation

set_option autoImplicit false

/-- Both endpoints of a seam identify distinct vertices in the directory. -/
def OwnerInBounds (vertices : Slice Bool) (owner : ExteriorRowOwner) : Prop :=
  match owner with
  | .Vertex vertex => vertex.val < vertices.length
  | .Seam left right => left.val ≠ right.val ∧
      left.val < vertices.length ∧ right.val < vertices.length

/-- A seam row is retained when both endpoint flags are set. -/
def OwnerRetained (vertices : Slice Bool) (owner : ExteriorRowOwner) : Prop :=
  match owner with
  | .Vertex vertex => vertices.val[vertex.val]? = some true
  | .Seam left right => left.val ≠ right.val ∧
      vertices.val[left.val]? = some true ∧ vertices.val[right.val]? = some true

def stencilColumn (words : List ExteriorStencilTerm) (i : Fin words.length) : Nat :=
  (words[i.val]'i.isLt).column.val

/-- Every admitted stencil uses bounded, strictly increasing columns and nonzero words. -/
structure StencilAdmitted (stateColumns : Usize) (words : List ExteriorStencilTerm) : Prop where
  capacity : words.length ≤ 64
  column_bound : ∀ i, stencilColumn words i < stateColumns.val
  nonzero : ∀ i : Fin words.length, (words[i.val]'i.isLt).numerator.val ≠ 0
  ordered : StrictMono (stencilColumn words)

private def rowStartWord (rows : Slice ExteriorDefectRow) (i : Nat) : Usize :=
  if i = 0 then 0#usize else (rows.val[i - 1]?.map (·.«end»)).getD 0#usize

/-- The first entry of a defect row is just after the preceding row's entries. -/
def rowStart (rows : Slice ExteriorDefectRow) (i : Nat) : Nat :=
  (rowStartWord rows i).val

/-- The original stencil described by the row's half-open range in the flat word pool. -/
def originalRow (model : ExteriorCancellationModel) (i : Nat) : List ExteriorStencilTerm :=
  (model.entries.val.take ((model.defect.val[i]?.map (·.«end».val)).getD 0)).drop
    (rowStart model.defect i)

def stencilWords (terms : Slice ExteriorStencilTerm) (start finish : Usize) :
    List ExteriorStencilTerm :=
  (terms.val.take finish.val).drop start.val

/-- The constructor validates the defect and target against the declared directories. -/
structure ModelAdmitted (model : ExteriorCancellationModel) : Prop where
  denominator_positive : 0 < model.denominator.val
  target : StencilAdmitted model.state_columns model.target.val
  row_range : ∀ i : Fin model.defect.length,
    let row := model.defect.val[i.val]'i.isLt
    rowStart model.defect i.val ≤ row.«end».val ∧ row.«end».val ≤ model.entries.length
  defect : ∀ i : Fin model.defect.length,
    let row := model.defect.val[i.val]'i.isLt
    OwnerInBounds model.retained_vertices row.owner ∧
    StencilAdmitted model.state_columns (originalRow model i.val)
  all_entries_assigned : rowStart model.defect model.defect.length = model.entries.length

def factorRow (factor : Slice ExteriorFactorTerm) (i : Fin factor.length) : Nat :=
  (factor.val[i.val]'i.isLt).row.val

/-- The number of stencil entries inspected for a factor term with a valid row ID. -/
def selectedStencilLength (model : ExteriorCancellationModel) (term : ExteriorFactorTerm) : Nat :=
  (originalRow model term.row.val).length

/-- Every nonzero factor coefficient selects a unique, retained original defect row. -/
structure FactorAdmitted (model : ExteriorCancellationModel) (witness : ExteriorCancellationWitness) :
    Prop where
  denominator_positive : 0 < witness.denominator.val
  capacity : witness.factor.length ≤ 64
  row_bound : ∀ i, factorRow witness.factor i < model.defect.length
  nonzero : ∀ i : Fin witness.factor.length, (witness.factor.val[i.val]'i.isLt).numerator.val ≠ 0
  ordered : StrictMono (factorRow witness.factor)
  retained : ∀ i, OwnerRetained model.retained_vertices
    (model.defect.val[factorRow witness.factor i]'(row_bound i)).owner
  term_budget : model.target.length +
    (witness.factor.val.map (selectedStencilLength model)).sum ≤ 64

private theorem next_index {α : Type} (xs : Slice α) (i : Usize) (hi : i.val < xs.length) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by
    have capacity : xs.length ≤ Usize.max := xs.length_ineq
    change i.val + 1 ≤ Usize.max
    omega))

private theorem slice_read {α : Type} (xs : Slice α) (i : Usize) (hi : i.val < xs.length) :
    xs.index_usize i = ok xs.val[i.val] := by
  simp [Slice.index_usize, hi]

private theorem index_difference (left right : Usize) (ordered : right.val ≤ left.val) :
    ∃ difference : Usize, left - right = ok difference ∧
      difference.val = left.val - right.val := by
  obtain ⟨difference, ran, value, _⟩ := spec_imp_exists (Usize.sub_spec ordered)
  exact ⟨difference, ran, value⟩

private theorem previous_index (i : Usize) (positive : 0 < i.val) :
    ∃ prev : Usize, i - 1#usize = ok prev ∧ prev.val = i.val - 1 :=
  index_difference i 1#usize positive

private theorem rowStartWord_next (rows : Slice ExteriorDefectRow) (i : Nat)
    (inside : i < rows.length) : rowStartWord rows (i + 1) = (rows.val[i]'inside).«end» := by
  simp [rowStartWord, List.getElem?_eq_getElem inside]

private theorem row_words (model : ExteriorCancellationModel) (row : Nat)
    (inside : row < model.defect.length) :
    stencilWords model.entries (rowStartWord model.defect row) (model.defect.val[row]'inside).«end»
      = originalRow model row := by
  simp [stencilWords, originalRow, rowStart, List.getElem?_eq_getElem inside]

/-- The extracted accessor reads exactly the range of the requested original row. -/
theorem defect_bounds_spec (model : ExteriorCancellationModel) (row : Usize)
    (inside : row.val < model.defect.length) :
    ∃ start finish : Usize, model.defect_bounds row = ok (start, finish) ∧
      start.val = rowStart model.defect row.val ∧
      finish.val = (model.defect.val[row.val]'inside).«end».val ∧
      stencilWords model.entries start finish = originalRow model row.val := by
  refine ⟨rowStartWord model.defect row.val, (model.defect.val[row.val]'inside).«end», ?_,
    rfl, rfl, row_words model row.val inside⟩
  by_cases first : row.val = 0
  · simp [ExteriorCancellationModel.defect_bounds, UScalar.eq_equiv, first, rowStartWord,
      slice_read _ _ inside]
  · obtain ⟨before, subtract, value⟩ := previous_index row (Nat.pos_of_ne_zero first)
    have previousInside : row.val - 1 < model.defect.length := by omega
    have priorRead : model.defect.index_usize before = ok (model.defect.val[row.val - 1]) := by
      simp [Slice.index_usize, value, previousInside]
    simp [ExteriorCancellationModel.defect_bounds, first, rowStartWord,
      subtract, priorRead, slice_read _ _ inside, List.getElem?_eq_getElem previousInside]

private theorem stencilWords_length (terms : Slice ExteriorStencilTerm) (start finish : Usize)
    (endIn : finish.val ≤ terms.length) :
    (stencilWords terms start finish).length = finish.val - start.val := by
  simp [stencilWords, Nat.min_eq_left endIn]

private theorem stencil_position_bound (terms : Slice ExteriorStencilTerm) (start finish : Usize)
    (endIn : finish.val ≤ terms.length) (i : Fin (stencilWords terms start finish).length) :
    start.val + i.val < finish.val := by
  have inside := Nat.lt_of_lt_of_eq i.isLt (stencilWords_length terms start finish endIn)
  omega

private theorem stencilWords_get (terms : Slice ExteriorStencilTerm) (start finish : Usize)
    (endIn : finish.val ≤ terms.length) (i : Fin (stencilWords terms start finish).length) :
    (stencilWords terms start finish)[i.val]'i.isLt =
      terms.val[start.val + i.val]'(
        (stencil_position_bound terms start finish endIn i).trans_le endIn) := by
  simp [stencilWords]

private def AscendsAt {n : Nat} (f : Fin n → Nat) (i : Fin n) : Prop :=
  ∀ _ : 0 < i.val, f ⟨i.val - 1, by have hi := i.isLt; omega⟩ < f i

private theorem strict_mono_of_steps {n : Nat} (f : Fin n → Nat)
    (step : ∀ i, AscendsAt f i) : StrictMono f := by
  cases n with
  | zero => exact fun {i} => Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    simpa [Fin.castSucc, Fin.castLE, Fin.castAdd, Fin.succ] using step i.succ (Nat.zero_lt_succ _)

private theorem scan_spec {S O : Type} {size : Nat} (n : Usize) (length : n.val = size)
    (body : S → Result (ControlFlow S O)) (state : Usize → S) (success : O)
    (p : Fin size → Prop)
    (stop : ∃ answer, body (state n) = ok (done answer))
    (step : ∀ (i : Usize) (hi : i.val < size),
      (∃ refusal, refusal ≠ success ∧ body (state i) = ok (done refusal)) ∨
      (p ⟨i.val, hi⟩ ∧ ∃ j : Usize, j.val = i.val + 1 ∧ body (state i) = ok (cont (state j))))
    (i : Usize) (within : i.val ≤ size) :
    ∃ answer, loop body (state i) = ok answer ∧
      (answer = success → (∀ k : Fin size, i.val ≤ k.val → p k) ∧
        body (state n) = ok (done success)) := by
  by_cases hi : i.val < size
  · rcases step i hi with ⟨refusal, different, run⟩ | ⟨good, j, next, run⟩
    · exact ⟨refusal, by rw [loop.eq_1, run], fun same => (different same).elim⟩
    · obtain ⟨answer, rest, spec⟩ := scan_spec n length body state success p stop step j (by omega)
      refine ⟨answer, by rw [loop.eq_1, run]; exact rest, ?_⟩
      intro accepted
      obtain ⟨passed, ended⟩ := spec accepted
      refine ⟨fun k lower => ?_, ended⟩
      by_cases here : k.val = i.val
      · have same : k = ⟨i.val, hi⟩ := Fin.ext here
        exact same ▸ good
      · exact passed k (by omega)
  · obtain ⟨answer, stopped⟩ := stop
    have final : i = n := UScalar.eq_of_val_eq (by omega)
    subst i
    refine ⟨answer, by rw [loop.eq_1, stopped], ?_⟩
    rintro rfl
    exact ⟨fun k lower => (Nat.not_lt_of_ge (length ▸ lower) k.isLt).elim, stopped⟩
termination_by size - i.val
decreasing_by omega

private theorem max_terms_value : MAX_TERMS.val = 64 := by
  rw [MAX_TERMS.eq_1]
  rfl

private def StencilStep (stateColumns : Usize) (terms : Slice ExteriorStencilTerm)
    (start finish : Usize) (endIn : finish.val ≤ terms.length) (i : Fin finish.val) : Prop :=
  let word := terms.val[i.val]'(i.isLt.trans_le endIn)
  word.column.val < stateColumns.val ∧ word.numerator.val ≠ 0 ∧
    ∀ _ : start.val < i.val,
      (terms.val[i.val - 1]'((Nat.sub_le _ _).trans_lt (i.isLt.trans_le endIn))).column.val <
        word.column.val

open scoped Classical in
private theorem stencil_step_run (stateColumns : Usize) (terms : Slice ExteriorStencilTerm)
    (start finish : Usize) (endIn : finish.val ≤ terms.length) (i : Usize) (hi : i.val < finish.val) :
    ∃ j : Usize, j.val = i.val + 1 ∧ stencil_valid_loop.body stateColumns terms start finish i =
      (if StencilStep stateColumns terms start finish endIn ⟨i.val, hi⟩ then ok (cont j)
       else ok (done false)) := by
  classical
  have inside := hi.trans_le endIn
  let word := terms.val[i.val]'inside
  have read : terms.index_usize i = ok word := slice_read terms i inside
  obtain ⟨j, advance, next⟩ := next_index terms i inside
  refine ⟨j, next, ?_⟩
  by_cases col : word.column.val < stateColumns.val
  · by_cases nonzero : word.numerator.val ≠ 0
    · by_cases later : start.val < i.val
      · obtain ⟨prior, subtract, priorVal⟩ := previous_index i (by omega)
        have priorIn : i.val - 1 < terms.length := by omega
        have priorRead : terms.index_usize prior = ok terms.val[i.val - 1] := by
          simp [Slice.index_usize, priorVal, priorIn]
        by_cases rises : terms.val[i.val - 1].column.val < word.column.val
        · simp [stencil_valid_loop.body, StencilStep, UScalar.lt_equiv, UScalar.le_equiv,
            IScalar.eq_equiv, hi, read, word, col, nonzero, later, subtract, priorRead, rises,
            advance, Nat.not_le.mpr col, Nat.not_le.mpr rises]
        · simp [stencil_valid_loop.body, StencilStep, UScalar.lt_equiv, UScalar.le_equiv,
            IScalar.eq_equiv, hi, read, word, col, nonzero, later, subtract, priorRead, rises,
            Nat.not_le.mpr col, Nat.le_of_not_gt rises]
      · simp [stencil_valid_loop.body, StencilStep, UScalar.lt_equiv, UScalar.le_equiv,
          IScalar.eq_equiv, hi, read, word, col, nonzero, later, advance, Nat.not_le.mpr col]
    · have zero : word.numerator.val = 0 := not_not.mp nonzero
      simp [stencil_valid_loop.body, StencilStep, UScalar.lt_equiv, UScalar.le_equiv,
        IScalar.eq_equiv, hi, read, word, zero, Nat.not_le.mpr col]
  · simp [stencil_valid_loop.body, StencilStep, UScalar.lt_equiv, UScalar.le_equiv, hi, read,
      word, col, Nat.le_of_not_gt col]

private theorem stencil_steps_admitted (stateColumns : Usize) (terms : Slice ExteriorStencilTerm)
    (start finish : Usize) (endIn : finish.val ≤ terms.length)
    (capacity : finish.val - start.val ≤ 64)
    (checked : ∀ i : Fin finish.val, start.val ≤ i.val →
      StencilStep stateColumns terms start finish endIn i) :
    StencilAdmitted stateColumns (stencilWords terms start finish) := by
  let index (i : Fin (stencilWords terms start finish).length) : Fin finish.val :=
    ⟨start.val + i.val, stencil_position_bound terms start finish endIn i⟩
  have good (i : Fin (stencilWords terms start finish).length) :=
    checked (index i) (Nat.le_add_right _ _)
  refine ⟨by simpa [stencilWords_length terms start finish endIn] using capacity, ?_, ?_, ?_⟩
  · intro i
    simpa only [stencilColumn, stencilWords_get terms start finish endIn i] using (good i).1
  · intro i
    simpa only [stencilWords_get terms start finish endIn i] using (good i).2.1
  · apply strict_mono_of_steps
    intro i positive
    let prev : Fin (stencilWords terms start finish).length := ⟨i.val - 1, by
      have hi := i.isLt
      omega⟩
    have later : start.val < (index i).val := by dsimp [index]; omega
    have rises := (good i).2.2 later
    have previous : start.val + prev.val = (index i).val - 1 := by dsimp [prev, index]; omega
    change stencilColumn _ prev < stencilColumn _ i
    simp only [stencilColumn, stencilWords_get terms start finish endIn prev,
      stencilWords_get terms start finish endIn i, previous]
    exact rises

private theorem stencil_valid_spec (stateColumns : Usize) (terms : Slice ExteriorStencilTerm)
    (start finish : Usize) :
    ∃ answer, stencil_valid stateColumns terms start finish = ok answer ∧
      (answer = true → start.val ≤ finish.val ∧ finish.val ≤ terms.length ∧
        StencilAdmitted stateColumns (stencilWords terms start finish)) := by
  by_cases ordered : start.val ≤ finish.val
  · by_cases endIn : finish.val ≤ terms.length
    · obtain ⟨width, subtract, widthVal⟩ := index_difference finish start ordered
      by_cases small : width.val ≤ 64
      · classical
        let body := stencil_valid_loop.body stateColumns terms start finish
        let p := StencilStep stateColumns terms start finish endIn
        obtain ⟨answer, ran, spec⟩ := scan_spec finish rfl body id true p
          ⟨true, by simp [body, stencil_valid_loop.body]⟩
          (fun i hi => by
            obtain ⟨j, next, run⟩ := stencil_step_run stateColumns terms start finish endIn i hi
            by_cases good : p ⟨i.val, hi⟩
            · exact Or.inr ⟨good, j, next, by simpa [body, p, good] using run⟩
            · exact Or.inl ⟨false, by decide, by simpa [body, p, good] using run⟩) start ordered
        refine ⟨answer, ?_, fun passed => ⟨ordered, endIn, ?_⟩⟩
        · simpa [stencil_valid, UScalar.lt_equiv, Nat.not_lt.mpr ordered, Nat.not_lt.mpr endIn,
            subtract, max_terms_value, Nat.not_lt.mpr small, stencil_valid_loop, body] using ran
        · exact stencil_steps_admitted stateColumns terms start finish endIn
            (widthVal ▸ small) (spec passed).1
      · exact ⟨false, by simp [stencil_valid, UScalar.lt_equiv, Nat.not_lt.mpr ordered,
          Nat.not_lt.mpr endIn, subtract, max_terms_value, Nat.lt_of_not_ge small], by simp⟩
    · exact ⟨false, by simp [stencil_valid, UScalar.lt_equiv, Nat.not_lt.mpr ordered,
        Nat.lt_of_not_ge endIn], by simp⟩
  · exact ⟨false, by simp [stencil_valid, UScalar.lt_equiv, Nat.lt_of_not_ge ordered], by simp⟩

private theorem owner_valid_spec (owner : ExteriorRowOwner) (vertices : Slice Bool) :
    ∃ answer, owner_valid owner (Slice.len vertices) = ok answer ∧
      (answer = true → OwnerInBounds vertices owner) := by
  cases owner with
  | Vertex vertex =>
    exact ⟨decide (vertex.val < vertices.length), by simp [owner_valid, UScalar.lt_equiv],
      by simp [OwnerInBounds]⟩
  | Seam left right =>
    refine ⟨decide (left.val < vertices.length ∧ right.val < vertices.length ∧
      left.val ≠ right.val), ?_, ?_⟩
    · have compare : (left != right) = decide (left.val ≠ right.val) := by
        apply Bool.eq_iff_iff.mpr
        simp [bne_iff_ne, UScalar.eq_equiv]
      by_cases leftIn : left.val < vertices.length <;>
        by_cases rightIn : right.val < vertices.length <;>
        simp [owner_valid, UScalar.lt_equiv, leftIn, rightIn, compare]
    · simp [OwnerInBounds, and_left_comm, and_comm]

private theorem owner_retained_spec (owner : ExteriorRowOwner) (vertices : Slice Bool)
    (valid : OwnerInBounds vertices owner) :
    ∃ b, owner_retained owner vertices = ok b ∧ (b = true ↔ OwnerRetained vertices owner) := by
  cases owner with
  | Vertex vertex =>
    have inside : vertex.val < vertices.length := valid
    exact ⟨vertices.val[vertex.val], by simp [owner_retained, slice_read _ _ inside],
      by simp [OwnerRetained, List.getElem?_eq_getElem inside]⟩
  | Seam left right =>
    obtain ⟨distinct, leftIn, rightIn⟩ := valid
    refine ⟨vertices.val[left.val] && vertices.val[right.val], ?_, ?_⟩
    · cases flag : vertices.val[left.val] <;>
        simp [owner_retained, slice_read _ _ leftIn, slice_read _ _ rightIn, flag]
    · simp [OwnerRetained, List.getElem?_eq_getElem leftIn, List.getElem?_eq_getElem rightIn,
        distinct]

private def RowAdmitted (model : ExteriorCancellationModel) (i : Fin model.defect.length) : Prop :=
  let row := model.defect.val[i.val]'i.isLt
  (rowStart model.defect i.val ≤ row.«end».val ∧ row.«end».val ≤ model.entries.length) ∧
    OwnerInBounds model.retained_vertices row.owner ∧
    StencilAdmitted model.state_columns (originalRow model i.val)

private theorem admit_rows_spec (model : ExteriorCancellationModel) :
    ∃ answer, admit_rows model.state_columns (Slice.len model.retained_vertices) model.defect
        model.entries = ok answer ∧
      (answer = .Ok () → (∀ i, RowAdmitted model i) ∧
        rowStart model.defect model.defect.length = model.entries.length) := by
  let n := Slice.len model.defect
  let body := fun s : Usize × Usize =>
    admit_rows_loop.body model.state_columns (Slice.len model.retained_vertices) model.defect
      model.entries s.1 s.2
  let state := fun i : Usize => (i, rowStartWord model.defect i.val)
  have stop : ∃ answer, body (state n) = ok (done answer) := by
    by_cases covers :
        (rowStartWord model.defect model.defect.length).val = model.entries.length
    · exact ⟨.Ok (), by simp [body, state, admit_rows_loop.body, n, covers]⟩
    · exact ⟨.Err .UnassignedTerms, by simp [body, state, admit_rows_loop.body, n, covers]⟩
  obtain ⟨answer, loopRun, spec⟩ :=
    scan_spec n (Slice.len_val model.defect) body state (.Ok ()) (RowAdmitted model) stop
      (fun i hi => by
        let row := model.defect.val[i.val]'hi
        obtain ⟨ownerAnswer, ownerRun, ownerSpec⟩ :=
          owner_valid_spec row.owner model.retained_vertices
        dsimp only [row] at ownerRun
        cases ownerAnswer with
        | false =>
          exact Or.inl ⟨.Err (.RowOwner i), by simp, by
            simp [body, state, admit_rows_loop.body, hi, slice_read _ _ hi, ownerRun]⟩
        | true =>
          obtain ⟨stencilAnswer, stencilRun, stencilSpec⟩ :=
            stencil_valid_spec model.state_columns model.entries
              (rowStartWord model.defect i.val) row.«end»
          dsimp only [row] at stencilRun
          cases stencilAnswer with
          | false =>
            exact Or.inl ⟨.Err (.RowStencil i), by simp, by
              simp [body, state, admit_rows_loop.body, hi, slice_read _ _ hi, ownerRun,
                stencilRun]⟩
          | true =>
            obtain ⟨j, advance, next⟩ := next_index model.defect i hi
            have startNext : rowStartWord model.defect j.val = row.«end» := by
              rw [next, rowStartWord_next model.defect i.val hi]
            obtain ⟨rangeStart, rangeEnd, words⟩ := stencilSpec rfl
            refine Or.inr ⟨⟨⟨rangeStart, rangeEnd⟩, ownerSpec rfl, ?_⟩, j, next, ?_⟩
            · simpa only [row, row_words model i.val hi] using words
            · simp [body, state, admit_rows_loop.body, hi, slice_read _ _ hi, ownerRun,
                stencilRun, advance, startNext, row]) 0#usize (Nat.zero_le _)
  refine ⟨answer, by simpa [admit_rows_loop, body, state, rowStartWord] using loopRun, ?_⟩
  intro accepted
  obtain ⟨rows, final⟩ := spec accepted
  exact ⟨fun i => rows i (Nat.zero_le _), by
    simpa [body, state, n, admit_rows_loop.body, rowStart] using final⟩

/-- Constructor success preserves the original inputs and validates the entire sparse model. -/
theorem new_sound {stateColumns : Usize} {denominator : U32} {vertices : Slice Bool}
    {defect : Slice ExteriorDefectRow} {entries target : Slice ExteriorStencilTerm}
    {model : ExteriorCancellationModel}
    (run : ExteriorCancellationModel.new stateColumns denominator vertices defect entries target =
      ok (.Ok model)) :
    model = ⟨stateColumns, denominator, vertices, defect, entries, target⟩ ∧ ModelAdmitted model := by
  by_cases zero : denominator = 0#u32
  · simp [ExteriorCancellationModel.new, zero] at run
  let registered : ExteriorCancellationModel :=
    ⟨stateColumns, denominator, vertices, defect, entries, target⟩
  obtain ⟨targetAnswer, targetRun, targetSpec⟩ :=
    stencil_valid_spec stateColumns target 0#usize (Slice.len target)
  cases targetAnswer with
  | false => simp [ExteriorCancellationModel.new, zero, targetRun] at run
  | true =>
    obtain ⟨rowsAnswer, rowsRun, rowsSpec⟩ := admit_rows_spec registered
    change admit_rows stateColumns (Slice.len vertices) defect entries = ok rowsAnswer at rowsRun
    cases rowsAnswer with
    | Err refusal => simp [ExteriorCancellationModel.new, zero, targetRun, rowsRun] at run
    | Ok payload =>
      cases payload
      have identity : registered = model := by
        simpa [ExteriorCancellationModel.new, zero, targetRun, rowsRun] using run
      subst model
      obtain ⟨rows, covered⟩ := rowsSpec rfl
      have positive : 0 < denominator.val :=
        Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))
      refine ⟨rfl, ⟨positive, ?_, fun i => (rows i).1, fun i => (rows i).2, covered⟩⟩
      simpa [stencilWords] using (targetSpec rfl).2.2

private def FactorStep (model : ExteriorCancellationModel) (factor : Slice ExteriorFactorTerm)
    (i : Fin factor.length) : Prop :=
  ∃ inside : factorRow factor i < model.defect.length,
    (factor.val[i.val]'i.isLt).numerator.val ≠ 0 ∧ AscendsAt (factorRow factor) i ∧
      OwnerRetained model.retained_vertices (model.defect.val[factorRow factor i]'inside).owner

private theorem count_update (model : ExteriorCancellationModel) (admitted : ModelAdmitted model)
    (term : ExteriorFactorTerm) (inside : term.row.val < model.defect.length)
    (count : Usize) (small : count.val ≤ 64) :
    ∃ start finish width next : Usize,
      model.defect_bounds term.row = ok (start, finish) ∧ finish - start = ok width ∧
      count + width = ok next ∧ next.val = count.val + selectedStencilLength model term := by
  obtain ⟨start, finish, bounds, startVal, finishVal, words⟩ :=
    defect_bounds_spec model term.row inside
  let index : Fin model.defect.length := ⟨term.row.val, inside⟩
  have ordered : start.val ≤ finish.val := by
    rw [startVal, finishVal]
    exact (admitted.row_range index).1
  have endIn : finish.val ≤ model.entries.length := by
    rw [finishVal]
    exact (admitted.row_range index).2
  obtain ⟨width, subtract, widthVal⟩ := index_difference finish start ordered
  have widthSpec : width.val = selectedStencilLength model term := by
    rw [widthVal, ← stencilWords_length model.entries start finish endIn, words]
    rfl
  have widthSmall : width.val ≤ 64 := by
    rw [widthSpec]
    exact (admitted.defect index).2.capacity
  have fits : 128 ≤ Usize.max := by
    have bound := (show 128 ≤ UScalar.cMax .Usize by decide).trans (UScalar.cMax_le_rMax .Usize)
    simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using bound
  obtain ⟨next, add, nextVal⟩ := spec_imp_exists
    (Usize.add_spec (x := count) (y := width) (by omega))
  exact ⟨start, finish, width, next, bounds, subtract, add, by rw [nextVal, widthSpec]⟩

private abbrev factorBody (model : ExteriorCancellationModel) (factor : Slice ExteriorFactorTerm)
    (count i : Usize) :=
  ExteriorCancellationModel.check_factor_loop.body model.state_columns model.denominator
    model.retained_vertices model.defect model.entries model.target factor count i

private theorem factor_step_run (model : ExteriorCancellationModel) (admitted : ModelAdmitted model)
    (factor : Slice ExteriorFactorTerm) (count i : Usize) (small : count.val ≤ 64)
    (hi : i.val < factor.length) :
    (∃ refusal, factorBody model factor count i = ok (done (.Err refusal))) ∨
      (FactorStep model factor ⟨i.val, hi⟩ ∧
        ∃ nextCount next : Usize, next.val = i.val + 1 ∧ nextCount.val ≤ 64 ∧
          nextCount.val = count.val + selectedStencilLength model factor.val[i.val] ∧
          factorBody model factor count i = ok (cont (nextCount, next))) := by
  let term := factor.val[i.val]'hi
  have readTerm : factor.index_usize i = ok term := slice_read factor i hi
  let tail : Result (ControlFlow (Usize × Usize) (core.result.Result Unit ExteriorCancellationError)) :=
    do
      if term.numerator = 0#i32 then ok (done (.Err (.ZeroWeight term.row)))
      else
        let row ← model.defect.index_usize term.row
        let kept ← owner_retained row.owner model.retained_vertices
        if kept then
          let (start, finish) ← model.defect_bounds term.row
          let width ← finish - start
          let nextCount ← count + width
          if nextCount > MAX_TERMS then ok (done (.Err .TermLimit))
          else
            let next ← i + 1#usize
            ok (cont (nextCount, next))
        else ok (done (.Err (.OutsideRegion term.row)))
  by_cases inside : term.row.val < model.defect.length
  · have rowCheck := Nat.not_le.mpr inside
    have head (ordered : AscendsAt (factorRow factor) ⟨i.val, hi⟩) :
        factorBody model factor count i = tail := by
      by_cases positive : 0 < i.val
      · obtain ⟨prior, subtract, priorVal⟩ := previous_index i positive
        have priorIn : i.val - 1 < factor.length := (Nat.sub_le _ _).trans_lt hi
        have priorRead : factor.index_usize prior = ok factor.val[i.val - 1] := by
          simp [Slice.index_usize, priorVal, priorIn]
        have rises : factor.val[i.val - 1].row.val < term.row.val := ordered positive
        simp [ExteriorCancellationModel.check_factor_loop.body, UScalar.lt_equiv,
          UScalar.le_equiv, hi, readTerm, rowCheck, positive, subtract, priorRead,
          Nat.not_le.mpr rises, tail]
      · simp [ExteriorCancellationModel.check_factor_loop.body, UScalar.lt_equiv, UScalar.le_equiv,
          hi, readTerm, rowCheck, positive, tail]
    by_cases ordered : AscendsAt (factorRow factor) ⟨i.val, hi⟩
    · rw [head ordered]
      by_cases zero : term.numerator = 0#i32
      · exact Or.inl ⟨.ZeroWeight term.row, by simp [tail, zero]⟩
      · let row := model.defect.val[term.row.val]'inside
        have readRow : model.defect.index_usize term.row = ok row :=
          slice_read model.defect term.row inside
        obtain ⟨kept, readOwner, ownerSpec⟩ :=
          owner_retained_spec row.owner model.retained_vertices
            (admitted.defect ⟨term.row.val, inside⟩).1
        cases kept with
        | false =>
          exact Or.inl ⟨.OutsideRegion term.row, by simp [tail, zero, readRow, readOwner]⟩
        | true =>
          obtain ⟨start, finish, width, nextCount, bounds, subtract, add, countVal⟩ :=
            count_update model admitted term inside count small
          by_cases exceed : 64 < nextCount.val
          · exact Or.inl ⟨.TermLimit, by
              simp [tail, zero, readRow, readOwner, bounds, subtract, add, UScalar.lt_equiv,
                max_terms_value, exceed]⟩
          · obtain ⟨next, increment, nextVal⟩ := next_index factor i hi
            have nonzero : term.numerator.val ≠ 0 := fun same => zero (IScalar.eq_of_val_eq same)
            refine Or.inr ⟨⟨inside, nonzero, ordered, ownerSpec.mp rfl⟩, nextCount, next, nextVal,
              Nat.le_of_not_gt exceed, countVal, ?_⟩
            simp [tail, zero, readRow, readOwner, bounds, subtract, add, UScalar.lt_equiv,
              max_terms_value, exceed, increment]
    · have positive : 0 < i.val := by
        by_contra h
        exact ordered (fun hp => (h hp).elim)
      obtain ⟨prior, subtract, priorVal⟩ := previous_index i positive
      have priorIn : i.val - 1 < factor.length := (Nat.sub_le _ _).trans_lt hi
      have priorRead : factor.index_usize prior = ok factor.val[i.val - 1] := by
        simp [Slice.index_usize, priorVal, priorIn]
      have falls : term.row.val ≤ factor.val[i.val - 1].row.val := Nat.le_of_not_gt <| fun rises =>
        ordered (fun _ => rises)
      exact Or.inl ⟨.RowId term.row, by
        simp [ExteriorCancellationModel.check_factor_loop.body, UScalar.lt_equiv, UScalar.le_equiv,
          hi, readTerm, rowCheck, positive, subtract, priorRead, falls]⟩
  · exact Or.inl ⟨.RowId term.row, by
      simp [ExteriorCancellationModel.check_factor_loop.body, UScalar.lt_equiv, UScalar.le_equiv,
        hi, readTerm, Nat.le_of_not_gt inside]⟩

private theorem factor_loop_sound (model : ExteriorCancellationModel)
    (admitted : ModelAdmitted model) (factor : Slice ExteriorFactorTerm)
    (count i : Usize) (small : count.val ≤ 64)
    (run : loop (fun s : Usize × Usize => factorBody model factor s.1 s.2) (count, i) =
      ok (.Ok ())) :
    (∀ k : Fin factor.length, i.val ≤ k.val → FactorStep model factor k) ∧
      count.val + ((factor.val.drop i.val).map (selectedStencilLength model)).sum ≤ 64 := by
  rw [loop.eq_1] at run
  by_cases hi : i.val < factor.length
  · rcases factor_step_run model admitted factor count i small hi with
      ⟨refusal, rejected⟩ | ⟨good, nextCount, next, indexVal, nextSmall, countVal, advance⟩
    · simp [rejected] at run
    · rw [advance] at run
      obtain ⟨later, budget⟩ :=
        factor_loop_sound model admitted factor nextCount next nextSmall run
      refine ⟨fun k lower => ?_, ?_⟩
      · by_cases here : k.val = i.val
        · have same : k = ⟨i.val, hi⟩ := Fin.ext here
          exact same ▸ good
        · exact later k (by omega)
      · rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]
        rw [indexVal, countVal] at budget
        omega
  · have beyond := Nat.le_of_not_gt hi
    exact ⟨fun k lower => (hi (lower.trans_lt k.isLt)).elim,
      by simpa [List.drop_eq_nil_of_le beyond] using small⟩
termination_by factor.length - i.val
decreasing_by omega

/-- Factor success binds each nonzero word to a retained original row within the checked budget. -/
theorem check_factor_sound {model : ExteriorCancellationModel}
    {witness : ExteriorCancellationWitness} (admitted : ModelAdmitted model)
    (run : model.check_factor witness = ok (.Ok ())) : FactorAdmitted model witness := by
  by_cases zero : witness.denominator = 0#u32
  · simp [ExteriorCancellationModel.check_factor, zero] at run
  by_cases exceed : 64 < witness.factor.length
  · simp [ExteriorCancellationModel.check_factor, zero, UScalar.lt_equiv, max_terms_value,
      exceed] at run
  have loopRun :
      loop (fun s : Usize × Usize => factorBody model witness.factor s.1 s.2)
        (Slice.len model.target, 0#usize) = ok (.Ok ()) := by
    simpa [ExteriorCancellationModel.check_factor, ExteriorCancellationModel.check_factor_loop,
      zero, UScalar.lt_equiv, max_terms_value, exceed] using run
  obtain ⟨selected, budget⟩ := factor_loop_sound model admitted witness.factor
    (Slice.len model.target) 0#usize (by simpa using admitted.target.capacity) loopRun
  have step (i : Fin witness.factor.length) := selected i (Nat.zero_le _)
  have inside (i : Fin witness.factor.length) : factorRow witness.factor i < model.defect.length :=
    (step i).choose
  have positive : 0 < witness.denominator.val :=
    Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))
  exact ⟨positive, Nat.le_of_not_gt exceed, inside, fun i => (step i).choose_spec.1,
    strict_mono_of_steps _ (fun i => (step i).choose_spec.2.1), fun i => (step i).choose_spec.2.2,
    by simpa using budget⟩

end Max.ExteriorCancellationAdmission

/-- info: 'Max.ExteriorCancellationAdmission.defect_bounds_spec' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorCancellationAdmission.defect_bounds_spec

/-- info: 'Max.ExteriorCancellationAdmission.new_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorCancellationAdmission.new_sound

/-- info: 'Max.ExteriorCancellationAdmission.check_factor_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorCancellationAdmission.check_factor_sound
