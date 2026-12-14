import Max.Arithmetic.LedgerStepCaptureWordsAdd
import Max.Arithmetic.LedgerStepCaptureWordsMul

/-!
# Capture of the products and entries of the remesh step kernel

The extracted `product`, `scales`, `factor_entry` and `residual_entry` agree with the model
`Max.LedgerStepReplay.product`, `scales`, `factorEntry` and `residualEntry`: they return `none`
if and only if the model does, otherwise canonical words for the model values. `scales` assumes
`Positive`; the entries assume `Shaped` and a row and column below the dimension.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource
open Max.LedgerStepReplay (product scales factorEntry residualEntry)

set_option autoImplicit false

/-! ## Private helpers -/

section Helpers

/-- An in-bounds read of a numerator table is its model entry. -/
private theorem table_read (l : Slice I128) (d : U64) (i : Usize) (h : i.val < l.length) :
    ∃ x, l.index_usize i = ok x ∧ x.val = (decodeTable l d).at i.val := by
  refine ⟨l.val[i.val], slice_read l i h, ?_⟩
  simp [Max.LedgerStepReplay.Table.at, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]

end Helpers

/-! ## `product` -/

/-- The product loop from index `i` with running product `p`. -/
private theorem product_loop_spec (factors : Slice U64) (p : ledger_step.word.Word) (i : Usize)
    (canonical : Word.Canonical p) :
    ∃ r, ledger_step.kernel.product_loop factors p i = ok r ∧
      r.map Word.val =
        Max.LedgerStepReplay.productFrom (Word.val p)
          ((factors.val.drop i.val).map UScalar.val) ∧
      ∀ w ∈ r, Word.Canonical w := by
  by_cases more : i.val < factors.length
  · obtain ⟨j, inc, jv⟩ := usize_succ i factors.length more factors.property
    obtain ⟨w, from_run, wv, -⟩ := from_u64_spec factors.val[i.val]
    obtain ⟨o, mul_run, ov, oc⟩ := mul_spec p w
    have drop : (factors.val.drop i.val).map UScalar.val =
        factors.val[i.val].val :: (factors.val.drop j.val).map UScalar.val := by
      rw [List.drop_eq_getElem_cons more, jv, List.map_cons]
    rw [wv] at ov
    rw [drop, Max.LedgerStepReplay.productFrom, List.foldlM_cons]
    rcases o with _ | next
    · have body : ledger_step.kernel.product_loop.body factors p i = ok (done none) := by
        simp only [ledger_step.kernel.product_loop.body, ge_iff_le, UScalar.le_equiv,
          Slice.len_val, not_le.mpr more, if_false, slice_read factors i more, from_run,
          mul_run, bind_tc_ok]
      refine ⟨none, loop_done body, ?_, by simp⟩
      simp only [Option.map_none] at ov
      simp [Max.LedgerStepReplay.mul, ← ov]
    · have body : ledger_step.kernel.product_loop.body factors p i = ok (cont (next, j)) := by
        simp only [ledger_step.kernel.product_loop.body, ge_iff_le, UScalar.le_equiv,
          Slice.len_val, not_le.mpr more, if_false, slice_read factors i more, from_run,
          mul_run, bind_tc_ok, inc]
      simp only [Option.map_some] at ov
      obtain ⟨r, run, rv, rc⟩ := product_loop_spec factors next j (oc next rfl)
      refine ⟨r, (loop_cont body).trans run, ?_, rc⟩
      simp only [Max.LedgerStepReplay.mul, ← ov, Option.bind_eq_bind, Option.bind_some]
      exact rv
  · have body : ledger_step.kernel.product_loop.body factors p i = ok (done (some p)) := by
      simp only [ledger_step.kernel.product_loop.body, ge_iff_le, UScalar.le_equiv,
        Slice.len_val, not_lt.mp more, if_true]
    refine ⟨some p, loop_done body, ?_, by simpa using canonical⟩
    rw [List.drop_of_length_le (not_lt.mp more)]
    rfl
termination_by factors.length - i.val
decreasing_by omega

/-- `product` is the model product, or `none` on overflow. -/
theorem product_spec (factors : Slice U64) :
    ∃ r, ledger_step.kernel.product factors = ok r ∧
      r.map Word.val = product (factors.val.map UScalar.val) ∧ ∀ w ∈ r, Word.Canonical w := by
  obtain ⟨one, one_run, one_val, one_canonical⟩ := from_u64_spec 1#u64
  obtain ⟨r, run, rv, rc⟩ := product_loop_spec factors one 0#usize one_canonical
  refine ⟨r, ?_, ?_, rc⟩
  · simp only [ledger_step.kernel.product, one_run, bind_tc_ok]
    exact run
  · rw [rv, one_val]
    rfl

/-! ## `scales` -/

/-- The model multipliers of the raw `U64` fields: the model `scales` without decoding a zero
denominator as one. -/
def rawScales (t : ledger_step.kernel.Tables) : Option Max.LedgerStepReplay.Scales := do
  let spread ← product ([2#u64, t.coefficient_numerator, t.weight_denominator,
    t.read_denominator, t.read_denominator, t.weight_numerator,
    t.gram_denominator].map UScalar.val)
  let read ← product ([t.weight_numerator, t.weight_numerator, t.coefficient_denominator,
    t.residual_denominator, t.gram_denominator].map UScalar.val)
  let gram ← product ([t.weight_denominator, t.weight_denominator,
    t.coefficient_denominator, t.residual_denominator, t.read_denominator,
    t.read_denominator].map UScalar.val)
  let factor ← product ([t.lower_denominator, t.lower_denominator,
    t.pivot_denominator].map UScalar.val)
  let clear ← product ([t.coefficient_denominator, t.residual_denominator,
    t.weight_denominator, t.read_denominator, t.read_denominator, t.weight_numerator,
    t.gram_denominator].map UScalar.val)
  pure ⟨spread, read, gram, factor, clear⟩

/-- For positive tables the model multipliers of the decoded step are the raw multipliers. -/
theorem scales_decode (t : ledger_step.kernel.Tables) (positive : Positive t) :
    scales (decode t) = rawScales t := by
  obtain ⟨g, d, h, an, ad, cd, l, p⟩ := positive
  simp only [Max.LedgerStepReplay.scales, decode, decodeTable, decode_pnat g, decode_pnat d,
    decode_pnat h, decode_pnat an, decode_pnat ad, decode_pnat cd, decode_pnat l, decode_pnat p]
  rfl

/-- `scales` returns canonical words for the raw multipliers, for every table. -/
theorem scales_raw_spec (t : ledger_step.kernel.Tables) :
    ∃ r, ledger_step.kernel.scales t = ok r ∧ r.map Scales.val = rawScales t ∧
      ∀ s ∈ r, Scales.Canonical s := by
  obtain ⟨r₁, run₁, val₁, can₁⟩ := product_spec (Array.to_slice (Array.make 7#usize
    [2#u64, t.coefficient_numerator, t.weight_denominator, t.read_denominator,
      t.read_denominator, t.weight_numerator, t.gram_denominator]))
  obtain ⟨r₂, run₂, val₂, can₂⟩ := product_spec (Array.to_slice (Array.make 5#usize
    [t.weight_numerator, t.weight_numerator, t.coefficient_denominator,
      t.residual_denominator, t.gram_denominator]))
  obtain ⟨r₃, run₃, val₃, can₃⟩ := product_spec (Array.to_slice (Array.make 6#usize
    [t.weight_denominator, t.weight_denominator, t.coefficient_denominator,
      t.residual_denominator, t.read_denominator, t.read_denominator]))
  obtain ⟨r₄, run₄, val₄, can₄⟩ := product_spec (Array.to_slice (Array.make 3#usize
    [t.lower_denominator, t.lower_denominator, t.pivot_denominator]))
  obtain ⟨r₅, run₅, val₅, can₅⟩ := product_spec (Array.to_slice (Array.make 7#usize
    [t.coefficient_denominator, t.residual_denominator, t.weight_denominator,
      t.read_denominator, t.read_denominator, t.weight_numerator, t.gram_denominator]))
  simp only [Array.val_to_slice, Array.make] at val₁ val₂ val₃ val₄ val₅
  rw [rawScales, ← val₁, ← val₂, ← val₃, ← val₄, ← val₅]
  simp only [ledger_step.kernel.scales, lift, bind_tc_ok, run₁]
  rcases r₁ with _ | spread
  · exact ⟨none, rfl, rfl, by simp⟩
  simp only [run₂, bind_tc_ok]
  rcases r₂ with _ | read
  · exact ⟨none, rfl, rfl, by simp⟩
  simp only [run₃, bind_tc_ok]
  rcases r₃ with _ | gram
  · exact ⟨none, rfl, rfl, by simp⟩
  simp only [run₄, bind_tc_ok]
  rcases r₄ with _ | factor
  · exact ⟨none, rfl, rfl, by simp⟩
  simp only [run₅, bind_tc_ok]
  rcases r₅ with _ | clear
  · exact ⟨none, rfl, rfl, by simp⟩
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  exact ⟨can₁ _ rfl, can₂ _ rfl, can₃ _ rfl, can₄ _ rfl, can₅ _ rfl⟩

/-- `scales` is the model `scales` of positive tables. -/
theorem scales_spec (t : ledger_step.kernel.Tables) (positive : Positive t) :
    ∃ r, ledger_step.kernel.scales t = ok r ∧ r.map Scales.val = scales (decode t) ∧
      ∀ s ∈ r, Scales.Canonical s := by
  rw [scales_decode t positive]
  exact scales_raw_spec t

/-! ## `factor_entry` -/

/-- The factor loop from index `k` with running sum `sum`. -/
private theorem factor_entry_loop_spec (t : ledger_step.kernel.Tables)
    (small : t.dimension.val ≤ 8) (lower_len : t.lower.length = t.dimension.val * t.dimension.val)
    (pivots_len : t.pivots.length = t.dimension.val) (row column : Usize)
    (row_inside : row.val < t.dimension.val) (column_inside : column.val < t.dimension.val)
    (sum : ledger_step.word.Word) (k : Usize) (canonical : Word.Canonical sum) :
    ∃ r, ledger_step.kernel.factor_entry_loop t.dimension t.lower t.pivots row column sum k =
        ok r ∧
      r.map Word.val = (List.range' k.val (t.dimension.val - k.val)).foldlM
        (Max.LedgerStepReplay.factorStep (decode t) row.val column.val) (Word.val sum) ∧
      ∀ w ∈ r, Word.Canonical w := by
  by_cases more : k.val < t.dimension.val
  · obtain ⟨j, inc, jv⟩ := usize_succ k t.dimension.val more (by scalar_tac)
    obtain ⟨i, e, mul_run, add_run, ev, e_lt⟩ :=
      entry_index t.dimension row k small row_inside more
    obtain ⟨i', e', mul_run', add_run', ev', e_lt'⟩ :=
      entry_index t.dimension column k small column_inside more
    obtain ⟨a, read_a, av⟩ := table_read t.lower t.lower_denominator e (by omega)
    obtain ⟨b, read_b, bv⟩ := table_read t.pivots t.pivot_denominator k (by omega)
    obtain ⟨c, read_c, cv⟩ := table_read t.lower t.lower_denominator e' (by omega)
    obtain ⟨wa, run_a, wav, -⟩ := from_i128_spec a
    obtain ⟨wb, run_b, wbv, -⟩ := from_i128_spec b
    obtain ⟨wc, run_c, wcv, -⟩ := from_i128_spec c
    obtain ⟨o₁, mul₁, val₁, can₁⟩ := mul_spec wa wb
    rw [wav, wbv, av, bv, ev] at val₁
    have range : List.range' k.val (t.dimension.val - k.val) =
        k.val :: List.range' j.val (t.dimension.val - j.val) := by
      rw [jv, show t.dimension.val - k.val = (t.dimension.val - (k.val + 1)) + 1 by omega,
        List.range'_succ]
    rw [range, List.foldlM_cons]
    simp only [Max.LedgerStepReplay.factorStep, Max.LedgerStepReplay.mul,
      Max.LedgerStepReplay.add, decode_dimension, decode_lower, decode_pivots,
      Option.bind_eq_bind]
    rw [← val₁]
    rcases o₁ with _ | term
    · have body : ledger_step.kernel.factor_entry_loop.body t.dimension t.lower t.pivots row
          column sum k = ok (done none) := by
        simp only [ledger_step.kernel.factor_entry_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, if_false, mul_run, add_run, read_a, run_a, read_b, run_b, mul₁,
          bind_tc_ok]
      exact ⟨none, loop_done body, rfl, by simp⟩
    obtain ⟨o₂, mul₂, val₂, can₂⟩ := mul_spec term wc
    rw [wcv, cv, ev'] at val₂
    simp only [Option.map_some, Option.bind_some]
    rw [← val₂]
    rcases o₂ with _ | term'
    · have body : ledger_step.kernel.factor_entry_loop.body t.dimension t.lower t.pivots row
          column sum k = ok (done none) := by
        simp only [ledger_step.kernel.factor_entry_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, if_false, mul_run, add_run, read_a, run_a, read_b, run_b, mul₁,
          mul_run', add_run', read_c, run_c, mul₂, bind_tc_ok]
      exact ⟨none, loop_done body, rfl, by simp⟩
    obtain ⟨o₃, add₃, val₃, can₃⟩ := add_spec sum term'
    simp only [Option.map_some, Option.bind_some, ← val₃]
    rcases o₃ with _ | next
    · have body : ledger_step.kernel.factor_entry_loop.body t.dimension t.lower t.pivots row
          column sum k = ok (done none) := by
        simp only [ledger_step.kernel.factor_entry_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, if_false, mul_run, add_run, read_a, run_a, read_b, run_b, mul₁,
          mul_run', add_run', read_c, run_c, mul₂, add₃, bind_tc_ok]
      exact ⟨none, loop_done body, rfl, by simp⟩
    have body : ledger_step.kernel.factor_entry_loop.body t.dimension t.lower t.pivots row
        column sum k = ok (cont (next, j)) := by
      simp only [ledger_step.kernel.factor_entry_loop.body, ge_iff_le, UScalar.le_equiv,
        not_le.mpr more, if_false, mul_run, add_run, read_a, run_a, read_b, run_b, mul₁,
        mul_run', add_run', read_c, run_c, mul₂, add₃, inc, bind_tc_ok]
    obtain ⟨r, run, rv, rc⟩ := factor_entry_loop_spec t small lower_len pivots_len row column
      row_inside column_inside next j (can₃ next rfl)
    exact ⟨r, (loop_cont body).trans run, by simpa using rv, rc⟩
  · have body : ledger_step.kernel.factor_entry_loop.body t.dimension t.lower t.pivots row column
        sum k = ok (done (some sum)) := by
      simp only [ledger_step.kernel.factor_entry_loop.body, ge_iff_le, UScalar.le_equiv,
        not_lt.mp more, if_true]
    refine ⟨some sum, loop_done body, ?_, by simpa using canonical⟩
    rw [show t.dimension.val - k.val = 0 by omega]
    rfl
termination_by t.dimension.val - k.val
decreasing_by omega

/-- `factor_entry` is the model `factorEntry` of shaped tables. -/
theorem factor_entry_spec (t : ledger_step.kernel.Tables) (shaped : Shaped t) (row column : Usize)
    (row_inside : row.val < t.dimension.val) (column_inside : column.val < t.dimension.val) :
    ∃ r, ledger_step.kernel.factor_entry t row column = ok r ∧
      r.map Word.val = factorEntry (decode t) row.val column.val ∧ ∀ w ∈ r, Word.Canonical w := by
  obtain ⟨-, small, -, -, -, lower_len, pivots_len⟩ := shaped
  obtain ⟨zero_val, zero_canonical⟩ := zero_spec
  obtain ⟨r, run, rv, rc⟩ := factor_entry_loop_spec t small lower_len pivots_len row column
    row_inside column_inside ledger_step.word.Word.ZERO 0#usize zero_canonical
  refine ⟨r, run, ?_, rc⟩
  rw [rv, zero_val]
  simp [factorEntry, List.range_eq_range']

/-! ## `residual_entry` -/

/-- `residual_entry` is the model `residualEntry` of shaped tables. -/
theorem residual_entry_spec (t : ledger_step.kernel.Tables) (s : ledger_step.kernel.Scales)
    (shaped : Shaped t) (row column : Usize) (row_inside : row.val < t.dimension.val)
    (column_inside : column.val < t.dimension.val) :
    ∃ r, ledger_step.kernel.residual_entry t s row column = ok r ∧
      r.map Word.val = residualEntry (decode t) (Scales.val s) row.val column.val ∧
      ∀ w ∈ r, Word.Canonical w := by
  obtain ⟨sq, run_sq, val_sq, can_sq⟩ :=
    factor_entry_spec t shaped row column row_inside column_inside
  obtain ⟨-, small, gram_len, residual_len, read_len, -, -⟩ := shaped
  obtain ⟨i, e, mul_run, add_run, ev, e_lt⟩ :=
    entry_index t.dimension row column small row_inside column_inside
  obtain ⟨x₁, read₁, xv₁⟩ := table_read t.residual t.residual_denominator e (by omega)
  obtain ⟨x₂, read₂, xv₂⟩ := table_read t.read t.read_denominator row (by omega)
  obtain ⟨x₃, read₃, xv₃⟩ := table_read t.read t.read_denominator column (by omega)
  obtain ⟨x₄, read₄, xv₄⟩ := table_read t.gram t.gram_denominator e (by omega)
  obtain ⟨w₁, from₁, wv₁, -⟩ := from_i128_spec x₁
  obtain ⟨w₂, from₂, wv₂, -⟩ := from_i128_spec x₂
  obtain ⟨w₃, from₃, wv₃, -⟩ := from_i128_spec x₃
  obtain ⟨w₄, from₄, wv₄, -⟩ := from_i128_spec x₄
  obtain ⟨o₁, run₁, val₁, can₁⟩ := mul_spec s.spread w₁
  obtain ⟨o₂, run₂, val₂, can₂⟩ := mul_spec s.read w₂
  obtain ⟨o₄, run₄, val₄, can₄⟩ := mul_spec s.gram w₄
  rw [wv₁, xv₁, ev] at val₁
  rw [wv₂, xv₂] at val₂
  rw [wv₄, xv₄, ev] at val₄
  rw [residualEntry, ← val_sq]
  simp only [Scales.val, Max.LedgerStepReplay.mul, Max.LedgerStepReplay.sub, decode_dimension,
    decode_residual, decode_read, decode_gram, Option.bind_eq_bind]
  rw [← val₁, ← val₂, ← val₄]
  simp only [ledger_step.kernel.residual_entry, mul_run, add_run, read₁, from₁, run₁, bind_tc_ok]
  rcases o₁ with _ | spread
  · exact ⟨none, rfl, rfl, by simp⟩
  simp only [read₂, from₂, run₂, bind_tc_ok, Option.map_some, Option.bind_some]
  rcases o₂ with _ | read
  · exact ⟨none, rfl, rfl, by simp⟩
  obtain ⟨o₃, run₃, val₃, can₃⟩ := mul_spec read w₃
  rw [wv₃, xv₃] at val₃
  simp only [read₃, from₃, run₃, bind_tc_ok, Option.map_some, Option.bind_some, ← val₃]
  rcases o₃ with _ | read'
  · exact ⟨none, rfl, rfl, by simp⟩
  simp only [read₄, from₄, run₄, bind_tc_ok, Option.map_some, Option.bind_some]
  rcases o₄ with _ | gram
  · exact ⟨none, rfl, rfl, by simp⟩
  obtain ⟨o₅, run₅, val₅, can₅⟩ := sub_spec spread read'
  simp only [run₅, bind_tc_ok, Option.map_some, Option.bind_some, ← val₅]
  rcases o₅ with _ | form
  · exact ⟨none, rfl, rfl, by simp⟩
  obtain ⟨o₆, run₆, val₆, can₆⟩ := sub_spec form gram
  simp only [run₆, bind_tc_ok, Option.map_some, Option.bind_some, ← val₆]
  rcases o₆ with _ | form'
  · exact ⟨none, rfl, rfl, by simp⟩
  obtain ⟨o₇, run₇, val₇, can₇⟩ := mul_spec s.factor form'
  simp only [run₇, bind_tc_ok, Option.map_some, Option.bind_some, ← val₇]
  rcases o₇ with _ | form''
  · exact ⟨none, rfl, rfl, by simp⟩
  simp only [run_sq, bind_tc_ok, Option.map_some, Option.bind_some]
  rcases sq with _ | square
  · exact ⟨none, rfl, rfl, by simp⟩
  obtain ⟨o₈, run₈, val₈, can₈⟩ := mul_spec s.clear square
  simp only [run₈, bind_tc_ok, Option.map_some, Option.bind_some, ← val₈]
  rcases o₈ with _ | square'
  · exact ⟨none, rfl, rfl, by simp⟩
  obtain ⟨o₉, run₉, val₉, can₉⟩ := sub_spec form'' square'
  simp only [Option.map_some, Option.bind_some]
  exact ⟨o₉, run₉, val₉, can₉⟩

end Max.LedgerStepCapture
