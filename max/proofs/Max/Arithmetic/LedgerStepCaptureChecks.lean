import Max.Arithmetic.LedgerStepCaptureIndex

/-!
# Table checks of the remesh step capture

Verdict equalities between the extracted table checks of `max::ledger_step::kernel` and the model
checks of `Max.LedgerStepModel`: dimension, lengths, shapes, symmetry, unit lower factor and
pivots, errors and the first reported indices included. The two scans and the symmetry and
unit-lower checks assume a side of at most eight and square table lengths, the unit-lower check
also a nonzero denominator, and the shape check a dimension of at most eight.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource
open Max.LedgerStepReplay (checkDimension checkLength checkShapes asymmetricColumn checkSymmetric
  upperDefect checkUnitLower checkPivots)

set_option autoImplicit false

/-! ## Private helpers -/

private theorem bne_val (a b : I128) : (a != b) = (a.val != b.val) := by
  by_cases same : a = b
  · subst same
    simp only [bne_self_eq_false]
  · have distinct : a.val ≠ b.val := fun h => same (IScalar.eq_of_val_eq h)
    rw [bne_iff_ne.mpr same, bne_iff_ne.mpr distinct]

/-! ## Loop schemes -/

/-- A scan that stops at the first index satisfying `p`. -/
private theorem scan_loop (body : Usize → Result (ControlFlow Usize (Option Usize))) (n : Usize)
    (p : ℕ → Bool) (stop : ∀ c : Usize, n.val ≤ c.val → body c = ok (done none))
    (step : ∀ c : Usize, c.val < n.val → ∃ c' : Usize, c'.val = c.val + 1 ∧
      body c = ok (if p c.val then done (some c) else cont c')) (c : Usize) :
    ∃ r, loop body c = ok r ∧
      r.map UScalar.val = (List.range' c.val (n.val - c.val)).find? p := by
  by_cases more : c.val < n.val
  · obtain ⟨c', next, run⟩ := step c more
    have split : List.range' c.val (n.val - c.val) =
        c.val :: List.range' c'.val (n.val - c'.val) := by
      rw [next, show n.val - c.val = (n.val - (c.val + 1)) + 1 by omega, List.range'_succ]
    rw [loop.eq_1, run, split, List.find?_cons]
    cases hp : p c.val
    · simpa using scan_loop body n p stop step c'
    · exact ⟨some c, by simp, rfl⟩
  · rw [loop.eq_1, stop c (by omega), show n.val - c.val = 0 by omega]
    exact ⟨none, rfl, rfl⟩
termination_by n.val - c.val
decreasing_by omega

/-- A row loop that stops at the first row whose check fails. -/
private theorem rows_loop
    (body : Usize → Result (ControlFlow Usize (core.result.Result Unit ledger_step.Error)))
    (n : Usize) (f : ℕ → Except Max.LedgerStepReplay.Error Unit)
    (stop : ∀ c : Usize, n.val ≤ c.val → body c = ok (done (.Ok ())))
    (step : ∀ c : Usize, c.val < n.val →
      (f c.val = .ok () ∧ ∃ c' : Usize, c'.val = c.val + 1 ∧ body c = ok (cont c')) ∨
        ∃ e, body c = ok (done (.Err e)) ∧ f c.val = .error (decodeError e)) (c : Usize) :
    verdict (loop body c) = some ((List.range' c.val (n.val - c.val)).forM f) := by
  by_cases more : c.val < n.val
  · have split : List.range' c.val (n.val - c.val) =
        c.val :: List.range' (c.val + 1) (n.val - (c.val + 1)) := by
      rw [show n.val - c.val = (n.val - (c.val + 1)) + 1 by omega, List.range'_succ]
    rcases step c more with ⟨pass, c', next, run⟩ | ⟨e, run, fail⟩
    · have tail : List.forM (c.val :: List.range' (c.val + 1) (n.val - (c.val + 1))) f =
          List.forM (List.range' c'.val (n.val - c'.val)) f := by
        rw [next]
        show (f c.val >>= fun _ => _) = _
        rw [pass]
        rfl
      rw [loop.eq_1, run, split, tail]
      exact rows_loop body n f stop step c'
    · rw [loop.eq_1, run, split]
      show _ = some (f c.val >>= fun _ => _)
      rw [fail]
      rfl
  · rw [loop.eq_1, stop c (by omega), show n.val - c.val = 0 by omega]
    rfl
termination_by n.val - c.val
decreasing_by omega

/-- `rows_loop` from row zero. -/
private theorem rows_loop_zero
    (body : Usize → Result (ControlFlow Usize (core.result.Result Unit ledger_step.Error)))
    (n : Usize) (f : ℕ → Except Max.LedgerStepReplay.Error Unit)
    (stop : ∀ c : Usize, n.val ≤ c.val → body c = ok (done (.Ok ())))
    (step : ∀ c : Usize, c.val < n.val →
      (f c.val = .ok () ∧ ∃ c' : Usize, c'.val = c.val + 1 ∧ body c = ok (cont c')) ∨
        ∃ e, body c = ok (done (.Err e)) ∧ f c.val = .error (decodeError e)) :
    verdict (loop body 0#usize) = some ((List.range n.val).forM f) := by
  simpa [List.range_eq_range'] using rows_loop body n f stop step 0#usize

/-! ## Dimension and shapes -/

theorem check_dimension_spec (d : Usize) :
    verdict (ledger_step.kernel.check_dimension d) = some (checkDimension d.val) := by
  have limit : ledger_step.MAX_DIMENSION.val = 8 := by rw [ledger_step.MAX_DIMENSION]; rfl
  unfold ledger_step.kernel.check_dimension checkDimension
  by_cases zero : d.val = 0
  · have empty : d = 0#usize := UScalar.eq_of_val_eq (by simp [zero])
    simp [empty, decodeError]
  · have nonempty : d ≠ 0#usize := fun h => zero (by simp [h])
    by_cases big : 8 < d.val
    · simp [nonempty, zero, big, limit, Max.LedgerStepReplay.maxDimension, decodeError]
    · simp [nonempty, zero, big, limit, Max.LedgerStepReplay.maxDimension]

private theorem check_length_eq (table : ledger_step.Table) (actual expected : Usize) :
    ledger_step.kernel.check_length table actual expected =
      ok (if actual.val = expected.val then .Ok () else .Err (.Shape table expected actual)) := by
  unfold ledger_step.kernel.check_length
  by_cases same : actual = expected
  · simp [same]
  · have distinct : actual.val ≠ expected.val := fun h => same (UScalar.eq_of_val_eq h)
    simp [same, distinct]

theorem check_length_spec (table : ledger_step.Table) (actual expected : Usize) :
    verdict (ledger_step.kernel.check_length table actual expected) =
      some (checkLength (decodeName table) actual.val expected.val) := by
  rw [check_length_eq, checkLength]
  split_ifs <;> rfl

theorem check_shapes_spec (t : ledger_step.kernel.Tables) (small : t.dimension.val ≤ 8) :
    verdict (ledger_step.kernel.check_shapes t) = some (checkShapes (decode t)) := by
  have square : t.dimension.val * t.dimension.val ≤ 64 := Nat.mul_le_mul small small
  obtain ⟨m, mul, mv⟩ := spec_imp_exists
    (UScalar.mul_spec (x := t.dimension) (y := t.dimension) (by have := usize_wide; scalar_tac))
  simp only [ledger_step.kernel.check_shapes, mul, bind_tc_ok, check_length_eq, Slice.len_val, mv]
  simp only [checkShapes, checkLength, decode, decodeTable_numerators, List.length_map]
  by_cases h1 : t.gram.length = t.dimension.val * t.dimension.val
  · by_cases h2 : t.residual.length = t.dimension.val * t.dimension.val
    · by_cases h3 : t.read.length = t.dimension.val
      · by_cases h4 : t.lower.length = t.dimension.val * t.dimension.val
        · by_cases h5 : t.pivots.length = t.dimension.val
          · simp [h1, h2, h3, h4, h5]
            rfl
          · simp [h1, h2, h3, h4, h5, decodeError, decodeName]
            rfl
        · simp [h1, h2, h3, h4, decodeError, decodeName, mv]
          rfl
      · simp [h1, h2, h3, decodeError, decodeName]
        rfl
    · simp [h1, h2, decodeError, decodeName, mv]
      rfl
  · simp [h1, decodeError, decodeName, mv]
    rfl

/-! ## Symmetry -/

theorem asymmetric_column_spec (e : Slice I128) (d : U64) (n row : Usize) (small : n.val ≤ 8)
    (length : e.length = n.val * n.val) (inside : row.val < n.val) :
    ∃ r, ledger_step.kernel.asymmetric_column e n row = ok r ∧
      r.map UScalar.val = asymmetricColumn (decodeTable e d) n.val row.val := by
  obtain ⟨start, inc, sv⟩ := usize_succ row n.val inside
  have stop : ∀ c : Usize, n.val ≤ c.val →
      ledger_step.kernel.asymmetric_column_loop.body e n row c = ok (done none) := by
    intro c h
    simp [ledger_step.kernel.asymmetric_column_loop.body, h]
  have step : ∀ c : Usize, c.val < n.val → ∃ c' : Usize, c'.val = c.val + 1 ∧
      ledger_step.kernel.asymmetric_column_loop.body e n row c =
        ok (if (decodeTable e d).at (row.val * n.val + c.val) !=
            (decodeTable e d).at (c.val * n.val + row.val)
          then done (some c) else cont c') := by
    intro c more
    obtain ⟨m, k, mul, add, kv, kb⟩ := entry_index n row c small inside more
    obtain ⟨m', k', mul', add', kv', kb'⟩ := entry_index n c row small more inside
    obtain ⟨c', inc', cv'⟩ := usize_succ c n.val more
    have hk : k.val < e.length := by rw [length]; exact kb
    have hk' : k'.val < e.length := by rw [length]; exact kb'
    refine ⟨c', cv', ?_⟩
    simp only [ledger_step.kernel.asymmetric_column_loop.body, ge_iff_le, UScalar.le_equiv,
      not_le.mpr more, ↓reduceIte, mul, add, slice_read e k hk, mul', add', slice_read e k' hk',
      bind_tc_ok, inc']
    rw [← kv, ← kv', decodeTable_at e d hk, decodeTable_at e d hk', ← bne_val]
    split <;> rfl
  obtain ⟨r, run, value⟩ := scan_loop
    (fun c => ledger_step.kernel.asymmetric_column_loop.body e n row c) n
    (fun column => (decodeTable e d).at (row.val * n.val + column) !=
      (decodeTable e d).at (column * n.val + row.val)) stop step start
  refine ⟨r, ?_, ?_⟩
  · simp only [ledger_step.kernel.asymmetric_column, inc, bind_tc_ok]
    exact run
  · rw [value, sv]
    rfl

theorem check_symmetric_spec (table : ledger_step.Table) (e : Slice I128) (d : U64) (n : Usize)
    (small : n.val ≤ 8) (length : e.length = n.val * n.val) :
    verdict (ledger_step.kernel.check_symmetric table e n) =
      some (checkSymmetric (decodeName table) (decodeTable e d) n.val) := by
  unfold checkSymmetric
  apply rows_loop_zero
  · intro c h
    simp [ledger_step.kernel.check_symmetric_loop.body, h]
  · intro c more
    obtain ⟨r, run, value⟩ := asymmetric_column_spec e d n c small length more
    obtain ⟨c', inc, cv⟩ := usize_succ c n.val more
    cases r with
    | none =>
      refine Or.inl ⟨?_, c', cv, ?_⟩
      · rw [← value]
        rfl
      · simp only [ledger_step.kernel.check_symmetric_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, ↓reduceIte, run, bind_tc_ok, inc]
    | some column =>
      refine Or.inr ⟨.Asymmetric table c column, ?_, ?_⟩
      · simp only [ledger_step.kernel.check_symmetric_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, ↓reduceIte, run, bind_tc_ok]
      · rw [← value]
        rfl

/-! ## Unit lower factor and pivots -/

theorem upper_defect_spec (l : Slice I128) (unit : I128) (d : U64) (n row : Usize)
    (small : n.val ≤ 8) (length : l.length = n.val * n.val) (inside : row.val < n.val) :
    ∃ r, ledger_step.kernel.upper_defect l unit n row = ok r ∧
      r.map UScalar.val = upperDefect (decodeTable l d) unit.val n.val row.val := by
  have stop : ∀ c : Usize, n.val ≤ c.val →
      ledger_step.kernel.upper_defect_loop.body l unit n row c = ok (done none) := by
    intro c h
    simp [ledger_step.kernel.upper_defect_loop.body, h]
  have step : ∀ c : Usize, c.val < n.val → ∃ c' : Usize, c'.val = c.val + 1 ∧
      ledger_step.kernel.upper_defect_loop.body l unit n row c =
        ok (if (decodeTable l d).at (row.val * n.val + c.val) !=
            (if c.val = row.val then unit.val else 0)
          then done (some c) else cont c') := by
    intro c more
    obtain ⟨m, k, mul, add, kv, kb⟩ := entry_index n row c small inside more
    obtain ⟨c', inc, cv⟩ := usize_succ c n.val more
    have hk : k.val < l.length := by rw [length]; exact kb
    refine ⟨c', cv, ?_⟩
    by_cases diag : c = row
    · simp only [ledger_step.kernel.upper_defect_loop.body, ge_iff_le, UScalar.le_equiv,
        not_le.mpr more, ↓reduceIte, if_pos diag, mul, add, slice_read l k hk, bind_tc_ok, inc]
      rw [← kv, decodeTable_at l d hk, if_pos (congrArg UScalar.val diag), ← bne_val]
      split <;> rfl
    · have distinct : c.val ≠ row.val := fun h => diag (UScalar.eq_of_val_eq h)
      simp only [ledger_step.kernel.upper_defect_loop.body, ge_iff_le, UScalar.le_equiv,
        not_le.mpr more, ↓reduceIte, if_neg diag, mul, add, slice_read l k hk, bind_tc_ok, inc]
      have zero : (0#i128 : I128).val = 0 := by simp
      rw [← kv, decodeTable_at l d hk, if_neg distinct, bne_val, zero]
      split <;> rfl
  exact scan_loop (fun c => ledger_step.kernel.upper_defect_loop.body l unit n row c) n
    (fun column => (decodeTable l d).at (row.val * n.val + column) !=
      (if column = row.val then unit.val else 0)) stop step row

theorem check_unit_lower_spec (l : Slice I128) (denominator : U64) (n : Usize)
    (positive : denominator.val ≠ 0) (small : n.val ≤ 8) (length : l.length = n.val * n.val) :
    verdict (ledger_step.kernel.check_unit_lower l denominator n) =
      some (checkUnitLower (decodeTable l denominator) n.val) := by
  obtain ⟨unit, cast, uv⟩ := spec_imp_exists
    (UScalar.hcast_inBounds_spec .I128 denominator (by scalar_tac))
  have unit_eq : (((decodeTable l denominator).denominator : ℕ) : ℤ) = unit.val := by
    rw [uv, decodeTable, Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero positive)]
  unfold ledger_step.kernel.check_unit_lower checkUnitLower
  rw [cast, bind_tc_ok, unit_eq]
  apply rows_loop_zero
  · intro c h
    simp [ledger_step.kernel.check_unit_lower_loop.body, h]
  · intro c more
    obtain ⟨r, run, value⟩ := upper_defect_spec l unit denominator n c small length more
    obtain ⟨c', inc, cv⟩ := usize_succ c n.val more
    cases r with
    | none =>
      refine Or.inl ⟨?_, c', cv, ?_⟩
      · rw [← value]
        rfl
      · simp only [ledger_step.kernel.check_unit_lower_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, ↓reduceIte, run, bind_tc_ok, inc]
    | some column =>
      refine Or.inr ⟨.NotUnitLower c column, ?_, ?_⟩
      · simp only [ledger_step.kernel.check_unit_lower_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, ↓reduceIte, run, bind_tc_ok]
      · rw [← value]
        rfl

theorem check_pivots_spec (p : Slice I128) (d : U64) (n : Usize) (length : p.length = n.val) :
    verdict (ledger_step.kernel.check_pivots p n) = some (checkPivots (decodeTable p d) n.val) := by
  unfold checkPivots
  apply rows_loop_zero
  · intro c h
    simp [ledger_step.kernel.check_pivots_loop.body, h]
  · intro c more
    have hc : c.val < p.length := by rw [length]; exact more
    obtain ⟨c', inc, cv⟩ := usize_succ c n.val more
    by_cases negative : (p.val[c.val]'hc).val < 0
    · refine Or.inr ⟨.NegativePivot c, ?_, ?_⟩
      · simp [ledger_step.kernel.check_pivots_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, slice_read p c hc, negative]
      · simp [decodeTable_at p d hc, negative, decodeError]
    · refine Or.inl ⟨?_, c', cv, ?_⟩
      · simp [decodeTable_at p d hc, negative]
      · simp [ledger_step.kernel.check_pivots_loop.body, ge_iff_le, UScalar.le_equiv,
          not_le.mpr more, slice_read p c hc, negative, inc]

end Max.LedgerStepCapture
