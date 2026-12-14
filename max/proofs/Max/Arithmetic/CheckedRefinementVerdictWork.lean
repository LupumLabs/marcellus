import Max.Arithmetic.CheckedRefinementVerdictInputs

/-! Work and energy in the extracted traversal of registered patch and witness arrays. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

private theorem zip_length {S : System} {fields : List (Slice Rational)}
    (count : fields.length = S.patches.length) : (S.patches.zip fields).length = fields.length := by
  simp [List.length_zip, count]

theorem total_energy_eq {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (mode : BlockMode) :
    verdict.total_energy (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) = totalEnergy S fields := by
  have len := zip_length count
  have fit : fields.length ≤ Usize.max := count ▸ patchBound hS
  let body := fun s : Rational × Usize => verdict.total_energy_loop.body
    (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) s.1 s.2
  let step := fun a (b : Patch × Slice Rational) => energy_from a b.1.gram.entries b.2
  apply foldSuffix (S.patches.zip fields) step body Prod.mk _ _ Rational.ZERO 0#usize (by simp)
  · intro s i hi
    have stop : ¬ i < (fieldsOf fields).len := by change ¬ i.val < _; rw [Slice.len_val, fieldsOf_len fit]; omega
    simp only [body, verdict.total_energy_loop.body, if_neg stop]
  · intro s i hi
    have hf : i.val < fields.length := by omega
    have hp : i.val < S.patches.length := by omega
    have test : i < (fieldsOf fields).len := by change i.val < _; rwa [Slice.len_val, fieldsOf_len fit]
    obtain ⟨j, next, jval⟩ := nextIndex i hf fit
    refine ⟨j, jval, ?_⟩
    simp only [body, verdict.total_energy_loop.body, test, if_true, block_at_eq hS mode i hp,
      bind_tc_ok, fieldsOf_read fit i hf, deref_asVec, step, List.getElem_zip]
    change (do let result ← energy_from s S.patches[i.val].gram.entries fields[i.val]
               match result with
               | none => ok (done none)
               | some t => do let k ← i + 1#usize; ok (cont (t, k))) = _
    simp only [next, bind_tc_ok]
    cases energy_from s S.patches[i.val].gram.entries fields[i.val] with
    | fail | div => rfl
    | ok o => cases o <;> rfl

/-- The row accumulator before the comparison against the receipt. -/
def workCarry (S : System) (fields : List (Slice Rational)) (row : ℕ) : Checked Rational :=
  carryC (fun total (b : Patch × Slice Rational) =>
    bindC (rowAction b.1.work row b.2) fun w => total.add w) Rational.ZERO (S.patches.zip fields)

theorem work_row_eq {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (shapes : FieldShapes S fields) (mode : BlockMode)
    (row : Usize) (hr : row.val < S.target.length) :
    verdict.work_row (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) row = workCarry S fields row.val := by
  have len := zip_length count
  have fit : fields.length ≤ Usize.max := count ▸ patchBound hS
  let body := fun s : Rational × Usize => verdict.work_row_loop.body
    (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) row s.1 s.2
  let step := fun a (b : Patch × Slice Rational) => bindC (rowAction b.1.work row.val b.2) fun w => Rational.add a w
  apply foldSuffix (S.patches.zip fields) step body Prod.mk _ _ Rational.ZERO 0#usize (by simp)
  · intro s i hi
    have stop : ¬ i < (fieldsOf fields).len := by change ¬ i.val < _; rw [Slice.len_val, fieldsOf_len fit]; omega
    simp only [body, verdict.work_row_loop.body, if_neg stop]
  · intro s i hi
    have hf : i.val < fields.length := by omega
    have hp : i.val < S.patches.length := by omega
    have test : i < (fieldsOf fields).len := by change i.val < _; rwa [Slice.len_val, fieldsOf_len fit]
    obtain ⟨j, next, jval⟩ := nextIndex i hf fit
    refine ⟨j, jval, ?_⟩
    set P := S.patches[i.val]
    set u := fields[i.val]
    have hP : S.patches[i.val]? = some P := List.getElem?_eq_getElem hp
    have hu : fields[i.val]? = some u := List.getElem?_eq_getElem hf
    have mem := List.mem_of_getElem? hP
    obtain ⟨rows, cols, entries⟩ := hS.work P mem
    have shape := shapes i.val P u hP hu
    have width : P.work.columns ≤ UScalar.cMax .Usize := cols ▸ hS.shaped.width P mem
    have bound : row.val * P.work.columns + P.work.columns ≤ P.work.entries.length := by
      rw [← Nat.succ_mul, entries, rows]
      exact Nat.mul_le_mul_right _ hr
    have act := row_action_eq P.work row u width (shape.trans cols.symm) bound
    simp only [body, verdict.work_row_loop.body, test, if_true, block_at_eq hS mode i hp,
      bind_tc_ok, fieldsOf_read fit i hf, deref_asVec, step, List.getElem_zip, next]
    change (do let work ← verdict.row_action (matrixOf P.work) row u
               match work with
               | none => ok (done none)
               | some w => do let sum ← s.add w
                              match sum with
                              | none => ok (done none)
                              | some t => ok (cont (t, j))) = _
    rw [act]
    cases h : rowAction P.work row.val u with
    | fail | div => simp [bindC]
    | ok o =>
      cases o with
      | none => simp [bindC]
      | some w => simp [bindC]; intro v _; cases v <;> rfl

def workCheck (S : System) (fields : List (Slice Rational)) (n : ℕ) :=
  checkedFailure verdict.PrimalFailure.Arithmetic (.WorkMismatch (indexWord n)) (workRow S fields n)

/-- The first mismatching work row is reported in receipt order. A refusal at any preceding
addition stops the scan before the mismatch. -/
theorem work_stage_eq {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (shapes : FieldShapes S fields) (mode : BlockMode)
    (raw : RawMoments) (receipt : raw.Encodes S.target) :
    verdict.work_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) raw.numerators raw.denominator =
      firstFailure (workCheck S fields) (List.range S.target.length) := by
  let body := verdict.work_stage_loop.body (fieldsOf fields) (patchesOf S mode) (chartsOf S mode)
    raw.numerators raw.denominator
  apply scanSuffix (List.range S.target.length) (workCheck S fields) body _ _ 0#usize (by simp)
  · intro i hi
    have stop : ¬ i < raw.numerators.len := by
      change ¬ i.val < _
      rw [Slice.len_val, receipt.count]
      simp [hi]
    simp only [body, verdict.work_stage_loop.body, if_neg stop]
  · intro i hi
    rw [List.length_range] at hi
    have hnum : i.val < raw.numerators.length := hi.trans_eq receipt.count.symm
    have test : i < raw.numerators.len := by change i.val < _; rwa [Slice.len_val]
    obtain ⟨j, next, hv⟩ := nextIndex i hnum raw.numerators.property
    refine ⟨j, hv, ?_⟩
    have idx := word_of_index (i := i) (hi.le.trans (hS.target.1.trans (by decide)))
    have get : lookupC S.target.val i.val = ret S.target.val[i.val] := by
      simp [lookupC, List.getElem?_eq_getElem hi]
    simp only [body, verdict.work_stage_loop.body, if_pos test, List.getElem_range,
      work_row_eq hS fields count shapes mode i hi, read_slice raw.numerators i hnum,
      bind_tc_ok, receipt.word i.val hi, next, workCheck, idx, workRow, get]
    rw [← workCarry]
    simp only [bindC, ret, liftC, checkedFailure, bind_tc_ok]
    cases workCarry S fields i.val with
    | fail | div => rfl
    | ok o => cases o with
      | none => rfl
      | some t =>
        simp only [bind_tc_ok]
        cases t.same S.target.val[i.val] with
        | fail | div => rfl
        | ok b => cases b <;> rfl

theorem project_work_stage {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (shapes : FieldShapes S fields) (mode : BlockMode)
    (raw : RawMoments) (receipt : raw.Encodes S.target) :
    projectPrimal (verdict.work_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode)
      raw.numerators raw.denominator) = workStage S fields := by
  rw [work_stage_eq hS fields count shapes mode raw receipt, projectPrimal, project_firstFailure _ primalCode_terminal]
  apply allC_congr
  intro row _
  exact project_checkedFailure primalCode .Arithmetic (.WorkMismatch (indexWord row)) rfl rfl _

theorem project_primal_tail {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (mode : BlockMode) (budget : Rational) :
    projectPrimal (verdict.primal_tail (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) budget) =
      primalTail S budget fields := by
  unfold verdict.primal_tail primalTail
  rw [total_energy_eq hS fields count mode]
  cases totalEnergy S fields with
  | fail | div => rfl
  | ok o => cases o with
    | none => rfl
    | some e =>
      simp only [bind_tc_ok, bindC]
      cases e.at_most budget with
      | fail | div => rfl
      | ok o => cases o with
        | none => rfl
        | some b => cases b <;> rfl

end Max.CheckedRefinementVerdict
