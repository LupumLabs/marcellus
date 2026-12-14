import Max.Arithmetic.LedgerStepCaptureEntries

/-!
# Residual rows, dominance and the row loop of the captured replay

The extracted residual row, slack loop and row loop agree with `residualRow`, `dominant` and
`checkRows` of the model.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource

set_option autoImplicit false

/-- Entry `k` of the first `n` values of an array of words. -/
theorem getD_take_map (a : Std.Array ledger_step.word.Word 8#usize) {n k : ℕ} (small : n ≤ 8)
    (inside : k < n) :
    ((a.val.take n).map Word.val).getD k 0 = Word.val (a.val[k]'(by
      rw [a.property]; change k < 8; omega)) := by
  have length : k < a.val.length := by rw [a.property]; change k < 8; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt inside,
    List.getElem?_eq_getElem length]
  rfl

private theorem dominant_loop_spec (a : Std.Array ledger_step.word.Word 8#usize) (n row : Usize)
    (small : n.val ≤ 8) (canonical : ∀ w ∈ a.val, Word.Canonical w)
    (slack : ledger_step.word.Word) (slackCanonical : Word.Canonical slack) (column : Usize)
    (h : column.val ≤ n.val) :
    ledger_step.kernel.dominant_loop a n row slack column =
      ok (Max.LedgerStepReplay.dominantFrom ((a.val.take n.val).map Word.val) row.val
        (List.range' column.val (n.val - column.val)) (Word.val slack)) := by
  by_cases more : column.val < n.val
  · obtain ⟨j, inc, jv⟩ := usize_succ column 8 (by omega)
    have range : List.range' column.val (n.val - column.val) =
        column.val :: List.range' j.val (n.val - j.val) := by
      rw [show n.val - column.val = (n.val - j.val) + 1 by omega, List.range'_succ, jv]
    rw [range]
    by_cases same : column = row
    · subst same
      have body : ledger_step.kernel.dominant_loop.body a n column slack column =
          ok (cont (slack, j)) := by
        simp [ledger_step.kernel.dominant_loop.body, UScalar.le_equiv,
          show ¬n.val ≤ column.val by omega, inc]
      change loop _ (slack, column) = _
      rw [loop.eq_1]
      simp only [body]
      change ledger_step.kernel.dominant_loop a n column slack j = _
      rw [dominant_loop_spec a n column small canonical slack slackCanonical j (by omega)]
      simp [Max.LedgerStepReplay.dominantFrom]
    · have distinct : column.val ≠ row.val := fun hv => same (UScalar.eq_of_val_eq hv)
      have inside : column.val < 8 := by omega
      have position : column.val < a.val.length := by rw [a.property]; exact inside
      have past : ¬n.val ≤ column.val := by omega
      have wCanonical : Word.Canonical (a.val[column.val]'position) :=
        canonical _ (List.getElem_mem _)
      obtain ⟨v, absRun, absVal, absCanonical⟩ := abs_spec (a.val[column.val]'position)
      obtain ⟨r, subRun, subVal, subCanonical⟩ := sub_spec slack v
      have entry := getD_take_map a small more
      cases r with
      | none =>
        have body : ledger_step.kernel.dominant_loop.body a n row slack column =
            ok (done none) := by
          simp [ledger_step.kernel.dominant_loop.body, UScalar.le_equiv, past, same,
            array_read a column inside, absRun, subRun]
        change loop _ (slack, column) = _
        rw [loop.eq_1]
        simp only [body]
        simp only [Option.map_none] at subVal
        simp only [Max.LedgerStepReplay.dominantFrom, if_neg distinct, Max.LedgerStepReplay.sub,
          entry, ← absVal, ← subVal]
      | some next =>
        have nextCanonical := subCanonical next rfl
        simp only [Option.map_some] at subVal
        by_cases negative : Word.val next < 0
        · have body : ledger_step.kernel.dominant_loop.body a n row slack column =
              ok (done (some false)) := by
            simp [ledger_step.kernel.dominant_loop.body, UScalar.le_equiv, past, same,
              array_read a column inside, absRun, subRun, is_negative_spec next nextCanonical,
              negative]
          change loop _ (slack, column) = _
          rw [loop.eq_1]
          simp only [body]
          simp only [Max.LedgerStepReplay.dominantFrom, if_neg distinct, Max.LedgerStepReplay.sub,
            entry, ← absVal, ← subVal, if_pos negative]
        · have body : ledger_step.kernel.dominant_loop.body a n row slack column =
              ok (cont (next, j)) := by
            simp [ledger_step.kernel.dominant_loop.body, UScalar.le_equiv, past, same,
              array_read a column inside, absRun, subRun, is_negative_spec next nextCanonical,
              negative, inc]
          change loop _ (slack, column) = _
          rw [loop.eq_1]
          simp only [body]
          change ledger_step.kernel.dominant_loop a n row next j = _
          rw [dominant_loop_spec a n row small canonical next nextCanonical j (by omega)]
          simp only [Max.LedgerStepReplay.dominantFrom, if_neg distinct, Max.LedgerStepReplay.sub,
            entry, ← absVal, ← subVal, if_neg negative]
  · have finish : n.val - column.val = 0 := by omega
    rw [finish]
    change loop _ (slack, column) = _
    rw [loop.eq_1]
    simp [ledger_step.kernel.dominant_loop.body, UScalar.le_equiv, show n.val ≤ column.val by omega,
      Max.LedgerStepReplay.dominantFrom]
termination_by n.val - column.val
decreasing_by all_goals omega

theorem dominant_spec (a : Std.Array ledger_step.word.Word 8#usize) (n row : Usize)
    (small : n.val ≤ 8) (inside : row.val < n.val) (canonical : ∀ w ∈ a.val, Word.Canonical w) :
    ledger_step.kernel.dominant a n row =
      ok (Max.LedgerStepReplay.dominant ((a.val.take n.val).map Word.val) n.val row.val) := by
  have rowInside : row.val < 8 := by omega
  have position : row.val < a.val.length := by rw [a.property]; exact rowInside
  have slackCanonical : Word.Canonical (a.val[row.val]'position) :=
    canonical _ (List.getElem_mem _)
  have entry := getD_take_map a small inside
  simp only [ledger_step.kernel.dominant, array_read a row rowInside, bind_tc_ok,
    is_negative_spec _ slackCanonical, Max.LedgerStepReplay.dominant, entry]
  by_cases negative : Word.val (a.val[row.val]'position) < 0
  · simp [negative]
  · simp only [negative, decide_false, Bool.false_eq_true, if_false]
    rw [dominant_loop_spec a n row small canonical _ slackCanonical 0#usize (by simp)]
    simp [List.range_eq_range']

private theorem take_set_succ {α : Type} (l : List α) (c : ℕ) (x : α) (inside : c < l.length) :
    (l.set c x).take (c + 1) = l.take c ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using inside), List.take_set_of_le (Nat.le_refl _),
    List.getElem_set_self]

private theorem row_loop (t : ledger_step.kernel.Tables) (s : ledger_step.kernel.Scales)
    (shaped : Shaped t) (row : Usize) (inside : row.val < t.dimension.val)
    (entries : Std.Array ledger_step.word.Word 8#usize)
    (canonical : ∀ w ∈ entries.val, Word.Canonical w) (column : Usize)
    (h : column.val ≤ t.dimension.val) :
    ∃ r, ledger_step.kernel.residual_row_loop t.dimension t.gram t.gram_denominator t.residual
        t.residual_denominator t.read t.read_denominator t.weight_numerator t.weight_denominator
        t.coefficient_numerator t.coefficient_denominator t.lower t.lower_denominator t.pivots
        t.pivot_denominator s row entries column = ok r ∧
      r.map (fun a => (a.val.take t.dimension.val).map Word.val) =
        ((List.range' column.val (t.dimension.val - column.val)).mapM
          (Max.LedgerStepReplay.residualEntry (decode t) (Scales.val s) row.val)).map
          (fun ys => (entries.val.take column.val).map Word.val ++ ys) ∧
      ∀ a ∈ r, ∀ w ∈ a.val, Word.Canonical w := by
  have small : t.dimension.val ≤ 8 := shaped.2.1
  by_cases more : column.val < t.dimension.val
  · obtain ⟨j, inc, jv⟩ := usize_succ column 8 (by omega)
    have range : List.range' column.val (t.dimension.val - column.val) =
        column.val :: List.range' j.val (t.dimension.val - j.val) := by
      rw [show t.dimension.val - column.val = (t.dimension.val - j.val) + 1 by omega,
        List.range'_succ, jv]
    have past : ¬t.dimension.val ≤ column.val := by omega
    obtain ⟨o, entryRun, entryVal, entryCanonical⟩ :=
      residual_entry_spec t s shaped row column inside more
    rw [range, List.mapM_cons]
    cases o with
    | none =>
      refine ⟨none, ?_, ?_, by simp⟩
      · change loop _ (entries, column) = _
        rw [loop.eq_1]
        cases t
        simp [ledger_step.kernel.residual_row_loop.body, UScalar.le_equiv, past, entryRun]
      · simp only [Option.map_none] at entryVal
        simp [← entryVal]
    | some e =>
      have eCanonical := entryCanonical e rfl
      simp only [Option.map_some] at entryVal
      have position : column.val < entries.length := by
        rw [Std.Array.length, entries.property]; change column.val < 8; omega
      obtain ⟨updated, writeRun, rfl⟩ :=
        spec_imp_exists (Std.Array.update_spec entries column e position)
      have updatedCanonical : ∀ w ∈ (entries.set column e).val, Word.Canonical w := by
        intro w hw
        rw [Std.Array.set_val_eq] at hw
        rcases List.mem_or_eq_of_mem_set hw with old | rfl
        · exact canonical w old
        · exact eCanonical
      obtain ⟨r, run, value, rCanonical⟩ :=
        row_loop t s shaped row inside (entries.set column e) updatedCanonical j (by omega)
      refine ⟨r, ?_, ?_, rCanonical⟩
      · change loop _ (entries, column) = _
        rw [loop.eq_1]
        have body : ledger_step.kernel.residual_row_loop.body t.dimension t.gram
            t.gram_denominator t.residual t.residual_denominator t.read t.read_denominator
            t.weight_numerator t.weight_denominator t.coefficient_numerator
            t.coefficient_denominator t.lower t.lower_denominator t.pivots t.pivot_denominator
            s row entries column = ok (cont (entries.set column e, j)) := by
          cases t
          simp [ledger_step.kernel.residual_row_loop.body, UScalar.le_equiv, past, entryRun,
            writeRun, inc]
        simp only [body]
        exact run
      · rw [value, jv, Std.Array.set_val_eq,
          take_set_succ entries.val column.val e (by simpa [Std.Array.length] using position)]
        rw [← entryVal]
        cases (List.range' (column.val + 1) (t.dimension.val - (column.val + 1))).mapM
          (Max.LedgerStepReplay.residualEntry (decode t) (Scales.val s) row.val) <;> simp
  · have finish : t.dimension.val - column.val = 0 := by omega
    refine ⟨some entries, ?_, ?_, by simpa using canonical⟩
    · have stop : t.dimension.val ≤ column.val := by omega
      change loop _ (entries, column) = _
      rw [loop.eq_1]
      cases t
      simp [ledger_step.kernel.residual_row_loop.body, UScalar.le_equiv, stop]
    · rw [finish, show column.val = t.dimension.val by omega]
      simp
termination_by t.dimension.val - column.val
decreasing_by all_goals omega

theorem residual_row_spec (t : ledger_step.kernel.Tables) (s : ledger_step.kernel.Scales)
    (shaped : Shaped t) (row : Usize) (inside : row.val < t.dimension.val) :
    ∃ r, ledger_step.kernel.residual_row t s row = ok r ∧
      r.map (fun a => (a.val.take t.dimension.val).map Word.val) =
        Max.LedgerStepReplay.residualRow (decode t) (Scales.val s) row.val ∧
      ∀ a ∈ r, ∀ w ∈ a.val, Word.Canonical w := by
  have zeros : ∀ w ∈ (Std.Array.repeat 8#usize ledger_step.word.Word.ZERO).val,
      Word.Canonical w := by
    intro w hw
    rw [Std.Array.repeat_val] at hw
    rw [List.eq_of_mem_replicate hw]
    exact zero_spec.2
  obtain ⟨r, run, value, canonical⟩ :=
    row_loop t s shaped row inside _ zeros 0#usize (by simp)
  refine ⟨r, run, ?_, canonical⟩
  rw [value]
  simp [Max.LedgerStepReplay.residualRow, List.range_eq_range']

/-- One iteration of the model's row loop. -/
private def rowCheck (s : Max.LedgerStepReplay.Step) (sc : Max.LedgerStepReplay.Scales)
    (row : ℕ) : Except Max.LedgerStepReplay.Error Unit :=
  match Max.LedgerStepReplay.residualRow s sc row with
  | none => .error .overflow
  | some entries =>
    match Max.LedgerStepReplay.dominant entries s.dimension row with
    | some true => .ok ()
    | some false => .error (.notDominant row)
    | none => .error .overflow

private theorem checkRows_eq (s : Max.LedgerStepReplay.Step) (sc : Max.LedgerStepReplay.Scales) :
    Max.LedgerStepReplay.checkRows s sc = (List.range s.dimension).forM (rowCheck s sc) := rfl

private theorem rows_loop (t : ledger_step.kernel.Tables) (s : ledger_step.kernel.Scales)
    (shaped : Shaped t) (row : Usize) (h : row.val ≤ t.dimension.val) :
    verdict (ledger_step.kernel.check_rows_loop t.dimension t.gram t.gram_denominator t.residual
        t.residual_denominator t.read t.read_denominator t.weight_numerator t.weight_denominator
        t.coefficient_numerator t.coefficient_denominator t.lower t.lower_denominator t.pivots
        t.pivot_denominator s row) =
      some ((List.range' row.val (t.dimension.val - row.val)).forM
        (rowCheck (decode t) (Scales.val s))) := by
  have small : t.dimension.val ≤ 8 := shaped.2.1
  by_cases more : row.val < t.dimension.val
  · obtain ⟨j, inc, jv⟩ := usize_succ row 8 (by omega)
    have range : List.range' row.val (t.dimension.val - row.val) =
        row.val :: List.range' j.val (t.dimension.val - j.val) := by
      rw [show t.dimension.val - row.val = (t.dimension.val - j.val) + 1 by omega,
        List.range'_succ, jv]
    have past : ¬t.dimension.val ≤ row.val := by omega
    obtain ⟨r, rowRun, rowVal, rowCanonical⟩ := residual_row_spec t s shaped row more
    rw [range]
    change verdict (loop _ row) = _
    rw [loop.eq_1]
    cases r with
    | none =>
      have body : ledger_step.kernel.check_rows_loop.body t.dimension t.gram t.gram_denominator
          t.residual t.residual_denominator t.read t.read_denominator t.weight_numerator
          t.weight_denominator t.coefficient_numerator t.coefficient_denominator t.lower
          t.lower_denominator t.pivots t.pivot_denominator s row =
          ok (done (.Err .Overflow)) := by
        cases t
        simp [ledger_step.kernel.check_rows_loop.body, UScalar.le_equiv, past, rowRun]
      simp only [body]
      simp only [Option.map_none] at rowVal
      simp only [List.forM, rowCheck, ← rowVal]
      rfl
    | some a =>
      simp only [Option.map_some] at rowVal
      have dominance := dominant_spec a t.dimension row small more (rowCanonical a rfl)
      cases hd : Max.LedgerStepReplay.dominant ((a.val.take t.dimension.val).map Word.val)
          t.dimension.val row.val with
      | none =>
        have body : ledger_step.kernel.check_rows_loop.body t.dimension t.gram t.gram_denominator
            t.residual t.residual_denominator t.read t.read_denominator t.weight_numerator
            t.weight_denominator t.coefficient_numerator t.coefficient_denominator t.lower
            t.lower_denominator t.pivots t.pivot_denominator s row =
            ok (done (.Err .Overflow)) := by
          rw [hd] at dominance
          cases t
          simp [ledger_step.kernel.check_rows_loop.body, UScalar.le_equiv, past, rowRun, dominance]
        simp only [body]
        simp only [List.forM, rowCheck, ← rowVal, decode_dimension, hd]
        rfl
      | some b =>
        cases b with
        | false =>
          have body : ledger_step.kernel.check_rows_loop.body t.dimension t.gram
              t.gram_denominator t.residual t.residual_denominator t.read t.read_denominator
              t.weight_numerator t.weight_denominator t.coefficient_numerator
              t.coefficient_denominator t.lower t.lower_denominator t.pivots t.pivot_denominator
              s row = ok (done (.Err (.NotDominant row))) := by
            rw [hd] at dominance
            cases t
            simp [ledger_step.kernel.check_rows_loop.body, UScalar.le_equiv, past, rowRun,
              dominance]
          simp only [body]
          simp only [List.forM, rowCheck, ← rowVal, decode_dimension, hd]
          rfl
        | true =>
          have body : ledger_step.kernel.check_rows_loop.body t.dimension t.gram
              t.gram_denominator t.residual t.residual_denominator t.read t.read_denominator
              t.weight_numerator t.weight_denominator t.coefficient_numerator
              t.coefficient_denominator t.lower t.lower_denominator t.pivots t.pivot_denominator
              s row = ok (cont j) := by
            rw [hd] at dominance
            cases t
            simp [ledger_step.kernel.check_rows_loop.body, UScalar.le_equiv, past, rowRun,
              dominance, inc]
          simp only [body]
          change verdict (ledger_step.kernel.check_rows_loop t.dimension t.gram
            t.gram_denominator t.residual t.residual_denominator t.read t.read_denominator
            t.weight_numerator t.weight_denominator t.coefficient_numerator
            t.coefficient_denominator t.lower t.lower_denominator t.pivots t.pivot_denominator
            s j) = _
          rw [rows_loop t s shaped j (by omega)]
          simp only [List.forM, rowCheck, ← rowVal, decode_dimension, hd]
          rfl
  · have stop : t.dimension.val ≤ row.val := by omega
    rw [show t.dimension.val - row.val = 0 by omega]
    change verdict (loop _ row) = _
    rw [loop.eq_1]
    cases t
    simp [ledger_step.kernel.check_rows_loop.body, UScalar.le_equiv, stop, verdict]
    rfl
termination_by t.dimension.val - row.val
decreasing_by all_goals omega

theorem check_rows_spec (t : ledger_step.kernel.Tables) (s : ledger_step.kernel.Scales)
    (shaped : Shaped t) :
    verdict (ledger_step.kernel.check_rows t s) =
      some (Max.LedgerStepReplay.checkRows (decode t) (Scales.val s)) := by
  rw [checkRows_eq]
  simp only [ledger_step.kernel.check_rows]
  rw [rows_loop t s shaped 0#usize (by simp)]
  simp [List.range_eq_range']

end Max.LedgerStepCapture
