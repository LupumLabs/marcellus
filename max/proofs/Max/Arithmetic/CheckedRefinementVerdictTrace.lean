import Max.Arithmetic.CheckedRefinementVerdictInputs
import Max.Arithmetic.CheckedRefinementVerdictSearch

/-! The extracted primal trace scan runs in seam and edge order. Its typed result retains the
first trace mismatch or arithmetic refusal. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain.verdict
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

private theorem edgeValues (xs : List ℕ) (fits : xs.length ≤ Usize.max)
    (bound : ∀ e ∈ xs, e ≤ UScalar.cMax .Usize) :
    (edgesOf xs).val.map UScalar.val = xs := by
  rw [edgesOf_val fits, List.map_map]
  conv_rhs => rw [← List.map_id xs]
  apply List.map_congr_left
  intro e mem
  exact indexWord_val (bound e mem)

private theorem trace_at_eq {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (shapes : FieldShapes S fields) {p : ℕ} {P : Patch} {u : Slice Rational}
    (hp : S.patches[p]? = some P) (hu : fields[p]? = some u) (edge : Usize) :
    trace_at (blockOf P) u (edgesOf P.traceEdges) edge = traceAt S fields p edge.val := by
  have mem := List.mem_of_getElem? hp
  have fit := pointerBound _ ((hS.traceWidth hp).trans (by decide))
  have words := edgeValues P.traceEdges fit (fun e he => by
    rw [hS.traceEdges p P hp] at he
    exact (Nat.le_of_lt ((hS.edges P mem).2 e (List.mem_of_mem_filter he))).trans (by decide))
  obtain ⟨r, search, index⟩ :=
    edge_index_eq (edgesOf P.traceEdges) edge (by rw [words]; exact hS.traceEdges_sorted hp)
  rw [words] at index
  simp only [trace_at, search, bind_tc_ok, traceAt, lookupC, hp, hu, ret, bindC]
  cases r with
  | none => rw [← index]; rfl
  | some row =>
    have found : P.traceEdges.idxOf? edge.val = some row.val := index.symm
    rw [found]
    have hr := (List.idxOf?_eq_some_iff.mp found).1
    obtain ⟨rc, cols, size⟩ := hS.trace P mem
    have hc : P.trace.columns ≤ UScalar.cMax .Usize := by rw [cols]; exact hS.shaped.width P mem
    have n : u.length = P.trace.columns := (shapes p P u hp hu).trans cols.symm
    have bounds : row.val * P.trace.columns + P.trace.columns ≤ P.trace.entries.length := by
      rw [← Nat.succ_mul, size, rc]
      exact Nat.mul_le_mul_right _ hr
    exact row_action_eq P.trace row u hc n bounds

/-- A checked trace comparison keeps the seam and edge indices of a mismatch. -/
def edgeCheck (S : System) (fields : List (Slice Rational)) (seam : Seam)
    (j : Usize) (e : ℕ) : Result (Option PrimalFailure) :=
  checkedFailure .Arithmetic (.TraceMismatch j (indexWord e))
    (bindC (traceAt S fields seam.lower e) fun a =>
      bindC (traceAt S fields seam.higher e) fun b => liftC (a.same b))

private theorem trace_seam_eq {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (shapes : FieldShapes S fields) (count : fields.length = S.patches.length) (j : Usize)
    {seam : Seam} (hs : S.seams[j.val]? = some seam) (mode : BlockMode) :
    trace_seam (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) (seamOf seam) j =
      firstFailure (edgeCheck S fields seam j) seam.edges := by
  obtain ⟨order, hi⟩ := hS.seamEndpoints j.val seam hs
  have lo := order.trans hi
  have leftFit : seam.lower ≤ UScalar.cMax .Usize := by
    have := hS.patchCount.2
    exact (Nat.le_of_lt (lo.trans_le this)).trans (by decide)
  have rightFit : seam.higher ≤ UScalar.cMax .Usize := by
    have := hS.patchCount.2
    exact (Nat.le_of_lt (hi.trans_le this)).trans (by decide)
  let left := indexWord seam.lower
  let right := indexWord seam.higher
  have lv : left.val = seam.lower := indexWord_val leftFit
  have rv : right.val = seam.higher := indexWord_val rightFit
  have hL : left.val < S.patches.length := lv ▸ lo
  have hR : right.val < S.patches.length := rv ▸ hi
  have fL : left.val < fields.length := count ▸ hL
  have fR : right.val < fields.length := count ▸ hR
  have fBound : fields.length ≤ Usize.max := count ▸ patchBound hS
  have leftLookup : S.patches[seam.lower]? = some S.patches[left.val] := by
    rw [← lv]
    exact List.getElem?_eq_getElem hL
  have rightLookup : S.patches[seam.higher]? = some S.patches[right.val] := by
    rw [← rv]
    exact List.getElem?_eq_getElem hR
  have sEdges := hS.seamEdges _ seam _ _ hs leftLookup rightLookup
  have edgeCount : seam.edges.length ≤ 64 := by
    rw [sEdges]
    exact (List.length_filter_le _ _).trans (hS.width (List.getElem_mem hL))
  have fits := pointerBound _ (edgeCount.trans (by decide))
  have edgesLen : (edgesOf seam.edges).len.val = seam.edges.length := by
    rw [Slice.len_val]
    change (edgesOf seam.edges).val.length = _
    rw [edgesOf_val fits, List.length_map]
  let body := trace_seam_loop.body (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) j
    left right (edgesOf seam.edges)
  change loop body 0#usize = firstFailure (edgeCheck S fields seam j) (seam.edges.drop (0#usize).val)
  apply scanSuffix seam.edges (edgeCheck S fields seam j) body
  · intro i endAt
    simp [body, trace_seam_loop.body, UScalar.lt_equiv, edgesLen, endAt]
  · intro i inside
    obtain ⟨next, inc, nextVal⟩ := nextIndex i inside fits
    refine ⟨next, nextVal, ?_⟩
    let e := seam.edges[i.val]
    have read : (edgesOf seam.edges).index_usize i = ok (indexWord e) :=
      read_sliceOf_map seam.edges indexWord i fits inside
    have emem : e ∈ S.patches[left.val].edges := by
      have he : e ∈ seam.edges := List.getElem_mem inside
      rw [sEdges] at he
      exact List.mem_of_mem_filter he
    have ev : (indexWord e).val = e := indexWord_val
      ((Nat.le_of_lt ((hS.edges _ (List.getElem_mem hL)).2 e emem)).trans (by decide))
    have leftField : fields[seam.lower]? = some fields[left.val] := by
      rw [← lv]
      exact List.getElem?_eq_getElem fL
    have rightField : fields[seam.higher]? = some fields[right.val] := by
      rw [← rv]
      exact List.getElem?_eq_getElem fR
    have tl := trace_at_eq hS shapes leftLookup leftField (indexWord e)
    have tr := trace_at_eq hS shapes rightLookup rightField (indexWord e)
    rw [ev] at tl tr
    rw [show seam.edges[i.val] = e from rfl]
    simp only [body, trace_seam_loop.body, UScalar.lt_equiv, edgesLen, inside, if_true,
      read, block_at_eq hS mode left hL, block_at_eq hS mode right hR,
      fieldsOf_read fBound left fL, fieldsOf_read fBound right fR, patchesOf_read hS mode left hL,
      patchesOf_read hS mode right hR, bind_tc_ok, deref_asVec, patchOf]
    rw [tl, tr]
    unfold edgeCheck checkedFailure
    cases traceAt S fields seam.lower e with
    | fail | div => rfl
    | ok l =>
      cases l with
      | none => rfl
      | some a =>
        cases traceAt S fields seam.higher e with
        | fail | div => rfl
        | ok r =>
          cases r with
          | none => rfl
          | some b =>
            cases same : a.same b with
            | fail | div => simp [bindC, liftC, same]
            | ok agree => cases agree <;> simp [bindC, liftC, same, inc]
  · simp

/-- A seam scan keeps the indices of the first mismatch. -/
def seamCheck (S : System) (fields : List (Slice Rational)) (j : ℕ) : Result (Option PrimalFailure) :=
  match S.seams[j]? with
  | none => fail .arrayOutOfBounds
  | some seam => firstFailure (edgeCheck S fields seam (indexWord j)) seam.edges

theorem trace_stage_eq_scan {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (shape : primalShapes S fields = true) (mode : BlockMode) :
    trace_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) (seamsOf S) =
      firstFailure (seamCheck S fields) (List.range S.seams.length) := by
  obtain ⟨fs, -, count⟩ := primal_shapes_of shape
  let body := trace_stage_loop.body (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) (seamsOf S)
  have size : (seamsOf S).len.val = S.seams.length := by
    rw [Slice.len_val]
    change (seamsOf S).val.length = _
    rw [seamsOf_val hS, List.length_map]
  change loop body 0#usize = firstFailure (seamCheck S fields)
    ((List.range S.seams.length).drop (0#usize).val)
  apply scanSuffix (List.range S.seams.length) (seamCheck S fields) body
  · intro i endAt
    simp [body, trace_stage_loop.body, UScalar.lt_equiv, size, endAt]
  · intro i inside
    have hi : i.val < S.seams.length := by simpa using inside
    obtain ⟨next, inc, nextVal⟩ := nextIndex i hi (seamBound hS)
    refine ⟨next, nextVal, ?_⟩
    have iFit := (Nat.le_of_lt (hi.trans_le hS.seamCount)).trans
      (by decide : 2016 ≤ UScalar.cMax .Usize)
    have word : indexWord i.val = i := (UScalar.eq_equiv _ _).mpr (indexWord_val iFit)
    have step := trace_seam_eq hS fs count i (List.getElem?_eq_getElem hi) mode
    simp only [body, trace_stage_loop.body, UScalar.lt_equiv, size, hi, if_true,
      seamsOf_read hS i hi, bind_tc_ok, step, inc, List.getElem_range, seamCheck,
      List.getElem?_eq_getElem hi, word]
    cases firstFailure (edgeCheck S fields S.seams[i.val] i) S.seams[i.val].edges with
    | fail | div => rfl
    | ok o => cases o <;> rfl
  · simp

theorem trace_stage_eq {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (shape : primalShapes S fields = true) (mode : BlockMode) :
    projectPrimal (trace_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) (seamsOf S)) =
      traceAgreement S fields := by
  unfold projectPrimal
  rw [trace_stage_eq_scan hS shape mode, project_firstFailure _ primalCode_terminal]
  unfold traceAgreement
  apply allC_congr
  intro j mem
  have hj := List.mem_range.mp mem
  simp only [Function.comp_apply, seamCheck, List.getElem?_eq_getElem hj, lookupC, ret, bindC,
    bind_tc_ok]
  rw [project_firstFailure _ primalCode_terminal]
  apply allC_congr
  intro e _
  exact project_checkedFailure primalCode .Arithmetic (.TraceMismatch (indexWord j) (indexWord e))
    rfl rfl _

end Max.CheckedRefinementVerdict

/-- info: 'Max.CheckedRefinementVerdict.trace_stage_eq_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.trace_stage_eq_scan

/-- info: 'Max.CheckedRefinementVerdict.trace_stage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.trace_stage_eq
