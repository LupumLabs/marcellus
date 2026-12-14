import Max.Generated.RescanSource.Funs
import Max.Arithmetic.Accumulator

/-! Exact row storage and ordered diagnosis for the native witness rescan. -/

namespace Max.Rescan

open Aeneas Aeneas.Std Result WP ControlFlow Max.CompactBinary64 MaxRescanSource
open MaxRescanSource.heat.forest
open Max.SignedUpdate (capacity)
open scoped max.binary64

abbrev Rows := Slice sum.ExactSum
abbrev CellValues := Nat → Int
abbrev HeatResult := core.result.Result Unit heat.HeatCertificateError

/-- An ordered slice of exact sums represents one signed integer for every
original cell. -/
structure RowsRepresent (rows : Rows) (count : Nat) (values : CellValues) : Prop where
  length : rows.length = count
  row : ∀ cell (bound : cell < rows.length),
    Max.Accumulator.Represents (values cell) rows.val[cell].asAccumulator

def replaceRow (values : CellValues) (cell : Nat) (value : Int) : CellValues :=
  fun i => if i = cell then value else values i

theorem RowsRepresent.replace {rows : Rows} {count : Nat} {values : CellValues}
    (old : RowsRepresent rows count values) (cell : Usize) (state : sum.ExactSum) (value : Int)
    (new : Max.Accumulator.Represents value state.asAccumulator) :
    RowsRepresent (rows.set cell state) count (replaceRow values cell.val value) := by
  have size : (rows.set cell state).length = rows.length := by simp [Slice.length]
  refine ⟨size.trans old.length, ?_⟩
  intro j bound
  have accessible : j < rows.length := size ▸ bound
  by_cases same : j = cell.val
  · subst j
    simpa [replaceRow, Slice.set_val_eq] using new
  · simpa [replaceRow, same, Ne.symm same, Slice.set_val_eq] using old.row j accessible

private theorem successor {index : Usize} {count : Nat} (bound : index.val < count)
    (size : count ≤ Usize.max) : ∃ next : Usize, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  apply WP.spec_imp_exists
  apply Usize.add_spec
  change index.val + 1 ≤ Usize.max
  omega

private theorem zero_word : valueUnits (0#u64 : U64) = 0 := rfl

private theorem clear_row (row : sum.ExactSum) {exact : Int}
    (valid : Max.Accumulator.Represents exact row.asAccumulator) :
    ∃ next, sum.ExactSum.clear row = ok next ∧ Max.Accumulator.Represents 0 next.asAccumulator := by
  obtain ⟨next, ran, zero, _⟩ := Max.Accumulator.clear_execution row.asAccumulator valid
  refine ⟨sum.ExactSum.ofAccumulator next, ?_, by simpa using zero⟩
  simp [sum.ExactSum.clear, ran]

private theorem clear_loop (rows : Rows) (count : Nat) (values : CellValues) (cell : Usize)
    (inRange : cell.val ≤ count)
    (valid : RowsRepresent rows count (fun i => if i < cell.val then 0 else values i)) :
    ∃ next, clear_outflow_loop rows cell = ok next ∧ RowsRepresent next count (fun _ => 0) := by
  by_cases within : cell.val < count
  · have bound : cell.val < rows.length := by rwa [valid.length]
    obtain ⟨⟨row, put⟩, access, rowEq, putEq⟩ :=
      spec_imp_exists (Slice.index_mut_usize_spec rows cell bound)
    obtain ⟨cleared, clear, contents⟩ := clear_row row (rowEq ▸ valid.row cell.val bound)
    obtain ⟨next, step, nextVal⟩ := successor within (valid.length ▸ rows.length_ineq)
    have update := valid.replace cell cleared 0 contents
    rw [← putEq] at update
    have updatedValues : replaceRow (fun i => if i < cell.val then 0 else values i) cell.val 0 =
        fun i => if i < next.val then 0 else values i := by
      funext i
      unfold replaceRow
      by_cases same : i = cell.val
      · simp [same, nextVal]
      · have range : (i < cell.val) ↔ i < next.val := by omega
        simp [same, range]
    rw [updatedValues] at update
    obtain ⟨final, finished, report⟩ := clear_loop (put cleared) count values next (by omega) update
    refine ⟨final, ?_, report⟩
    have condition : cell < Slice.len rows := (UScalar.lt_equiv _ _).mpr bound
    have body : clear_outflow_loop.body rows cell = ok (cont (put cleared, next)) := by
      simp only [UScalar.lt_equiv, Slice.len_val] at condition
      simp [clear_outflow_loop.body, condition, access, clear, step]
    change loop _ _ = _
    rw [loop.eq_1]
    simpa only [clear_outflow_loop, body] using finished
  · have condition : ¬ cell < Slice.len rows := by
      simpa only [UScalar.lt_equiv, Slice.len_val, valid.length] using within
    refine ⟨rows, ?_, valid.length, ?_⟩
    · change loop _ _ = _
      rw [loop.eq_1]
      simp [clear_outflow_loop.body, condition]
    · intro i bound
      have before : i < cell.val := by rw [valid.length] at bound; omega
      simpa [before] using valid.row i bound
termination_by count - cell.val
decreasing_by omega

/-- The native clear pass starts every original row at exact zero, keeping
previously allocated wide storage available to the replay. -/
theorem clear_execution (rows : Rows) (count : Nat) (values : CellValues)
    (valid : RowsRepresent rows count values) :
    ∃ next, clear_outflow rows = ok next ∧ RowsRepresent next count (fun _ => 0) := by
  apply clear_loop rows count values 0#usize (by change 0 ≤ count; omega)
  simpa using valid

private theorem exceeds_zero (row : sum.ExactSum) {exact : Int}
    (valid : Max.Accumulator.Represents exact row.asAccumulator) :
    sum.ExactSum.exceeds row 0#u64 = ok (decide (exact ≠ 0)) := by
  have compare := Max.Accumulator.exceeds_execution row.asAccumulator valid 0#u64 (by decide) (by decide)
  simpa [sum.ExactSum.exceeds, zero_word, abs_pos] using compare

private theorem imbalance_loop (rows : Rows) (count : Nat) (values : CellValues) (start : Usize)
    (accessible : start.val ≤ count) (valid : RowsRepresent rows count values) :
    ∃ found : Usize, first_imbalance_loop rows start = ok found ∧
      start.val ≤ found.val ∧ found.val ≤ count ∧
      (∀ i, start.val ≤ i → i < found.val → values i = 0) ∧
      (found.val < count → values found.val ≠ 0) := by
  by_cases within : start.val < count
  · have bound : start.val < rows.length := by rwa [valid.length]
    have condition : start < Slice.len rows := (UScalar.lt_equiv _ _).mpr bound
    obtain ⟨row, access, rowEq⟩ := spec_imp_exists (Slice.index_usize_spec rows start bound)
    have compared := exceeds_zero row (rowEq ▸ valid.row start.val bound)
    by_cases bad : values start.val ≠ 0
    · refine ⟨start, ?_, le_rfl, within.le, ?_, fun _ => bad⟩
      · change loop _ _ = _
        rw [loop.eq_1]
        simp [first_imbalance_loop.body, condition, access, compared, bad]
      · intro i later earlier
        omega
    · obtain ⟨next, step, nextVal⟩ := successor within (valid.length ▸ rows.length_ineq)
      obtain ⟨found, ran, first, last, earlier, nextBad⟩ :=
        imbalance_loop rows count values next (by omega) valid
      refine ⟨found, ?_, by omega, last, ?_, nextBad⟩
      · have body : first_imbalance_loop.body rows start = ok (cont next) := by
          simp [first_imbalance_loop.body, condition, access, compared, bad, step]
        change loop _ _ = _
        rw [loop.eq_1, body]
        exact ran
      · intro i later before
        by_cases atStart : i = start.val
        · subst i
          exact not_not.mp bad
        · exact earlier i (by omega) before
  · have atEnd : start.val = count := by omega
    have condition : ¬ start < Slice.len rows := by
      simpa only [UScalar.lt_equiv, Slice.len_val, valid.length] using within
    refine ⟨start, ?_, le_rfl, accessible, ?_, ?_⟩
    · change loop _ _ = _
      rw [loop.eq_1]
      simp [first_imbalance_loop.body, condition]
    · intro i later earlier
      omega
    · intro bad
      omega
termination_by count - start.val
decreasing_by omega

/-- Refusal identifies the first original cell with nonzero residual. Success
means that the exact residual at every original cell is zero. -/
def Imbalance (count : Nat) (values : CellValues) : Option Usize → Prop
  | none => ∀ cell, cell < count → values cell = 0
  | some cell => cell.val < count ∧ values cell.val ≠ 0 ∧
      ∀ previous, previous < cell.val → values previous = 0

theorem first_imbalance_execution (rows : Rows) (count : Nat) (values : CellValues)
    (valid : RowsRepresent rows count values) :
    ∃ found, first_imbalance rows = ok found ∧ Imbalance count values found := by
  obtain ⟨index, ran, _, bound, previous, nonzero⟩ :=
    imbalance_loop rows count values 0#usize (by change 0 ≤ count; omega) valid
  have size : rows.val.length = count := valid.length
  by_cases interior : index.val < count
  · refine ⟨some index, ?_, interior, nonzero interior, ?_⟩
    · simp [first_imbalance, ran, size, interior]
    · intro previousIndex earlier
      exact previous _ (by change 0 ≤ previousIndex; omega) earlier
  · have atEnd : index.val = count := by omega
    refine ⟨none, ?_, ?_⟩
    · simp [first_imbalance, ran, size, atEnd]
    · intro cell bound
      exact previous _ (by change 0 ≤ cell; omega) (by omega)

end Max.Rescan
