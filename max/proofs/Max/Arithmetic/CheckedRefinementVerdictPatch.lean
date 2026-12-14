import Max.Arithmetic.CheckedRefinementVerdictBalance
import Max.Arithmetic.CheckedRefinementVerdictForce
import Max.Arithmetic.CheckedRefinementVerdictTopology

/-! Each extracted adjoint patch reads its incident seams, builds a signed force buffer,
and checks the columns in order. The typed result retains the patch and column of a rejection. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

private theorem read_vec {α : Type} (xs : Slice α) (i : Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) (asVec xs) i =
      xs.index_usize i := rfl

private theorem slice_vec (xs : Slice Usize) (r : core.ops.range.Range Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Usize) (asVec xs) r =
      core.slice.index.SliceIndexRangeUsizeSlice.index r xs := rfl

/-- The extracted patch check returns the typed outcome of the ordered force and column stages. -/
theorem patch_equilibrium_eq {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)}
    (shape : witnessShapes S fields y reactions = true) (p : Usize) (hp : p.val < fields.length)
    (mode : BlockMode) :
    verdict.patch_equilibrium (blockOf (S.patches[p.val]'(hp.trans_eq (counts_of shape).1)))
      fields[p.val] p (topologyOf S mode) y (fieldsOf reactions) = patchCheck S fields y reactions p.val := by
  obtain ⟨fieldCount, reactionCount, reactionShape⟩ := counts_of shape
  obtain ⟨fieldShape, _, covectorShape⟩ := shapes_of shape
  have patchBound' := hp.trans_eq fieldCount
  let P := S.patches[p.val]'patchBound'
  let u := fields[p.val]
  have hP : S.patches[p.val]? = some P := List.getElem?_eq_getElem patchBound'
  have hu : fields[p.val]? = some u := List.getElem?_eq_getElem hp
  have width := hS.traceWidth hP
  have fieldWidth := fieldShape p.val P u hP hu
  have pWord : indexWord p.val = p :=
    word_of_index (patchBound'.le.trans (hS.patchCount.2.trans (by decide)))
  obtain ⟨next, advance, nextVal⟩ := nextIndex p patchBound' (patchBound hS)
  have nextBound : next.val ≤ S.patches.length := by omega
  have offset (inc : System → ℕ → List ℕ) (i : Usize) (inside : i.val ≤ S.patches.length) :
      (offsetsOf (incidenceRows S inc)).index_usize i =
        ok (indexWord (incidenceStart (incidenceRows S inc) i.val)) := by
    have fits : (incidenceRows S inc).length + 1 ≤ Usize.max := by
      rw [incidenceRows, List.length_map, List.length_range]
      exact pointerBound _ ((Nat.add_le_add_right hS.patchCount.2 1).trans (by decide))
    exact offset_read _ (by simpa [incidenceRows] using inside) fits
  have lowerSub (k : ℕ) : (lowerSeams S k).Sublist (List.range S.seams.length) := by
    unfold lowerSeams
    exact List.filter_sublist
  have higherSub (k : ℕ) : (higherSeams S k).Sublist (List.range S.seams.length) := by
    unfold higherSeams
    exact List.filter_sublist
  let trace := edgesOf P.traceEdges
  let lower := edgesOf (lowerSeams S p.val)
  let higher := edgesOf (higherSeams S p.val)
  have getPatch : (patchesOf S mode).index_usize p = ok (patchOf mode p.val P) :=
    patchesOf_read hS mode p patchBound'
  have getTrace : (patchOf mode p.val P).trace_edges.deref = trace := rfl
  have traceLen : trace.len.val = P.traceEdges.length := by
    simpa only [Slice.len_val, Slice.length, List.length_map] using congrArg List.length (trace_repr hS hP)
  simp only [verdict.patch_equilibrium, topologyOf, read_vec, slice_vec, getPatch, bind_tc_ok,
    getTrace, offset _ p patchBound'.le, advance, offset _ next nextBound, nextVal,
    incidence_slice hS lowerSeams lowerSub p patchBound',
    incidence_slice hS higherSeams higherSub p patchBound', deref_asVec, patchCheck, hP, hu, pWord]
  let buf := verdict.force_vector trace (seamsOf S) lower higher (fieldsOf reactions)
  have forceEq : bindC buf (fun a => ret (sliceOf (a.val.take P.traceEdges.length))) =
      forceVector S reactions p.val P := by
    apply force_vector_eq hS hP trace (seamsOf S) lower higher (fieldsOf reactions) (seams_repr hS)
    · exact fields_repr reactions (by rw [reactionCount]; exact seamBound hS)
    · exact reactionCount
    · exact reactionShape
    · exact trace_repr hS hP
    · exact incidence_repr hS lowerSeams lowerSub p.val
    · exact incidence_repr hS higherSeams higherSub p.val
  have prefixWidth (a : Std.Array Rational 64#usize) :
      (sliceOf (a.val.take P.traceEdges.length)).length = P.traceEdges.length := by
    have fit := width.trans (pointerBound 64 (by decide))
    have len : a.val.length = 64 := a.property
    simp only [Slice.length, sliceOf_val ((List.length_take_le _ _).trans fit), List.length_take,
      len, Nat.min_eq_left width]
  have readPrefix (a : Std.Array Rational 64#usize) :
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Rational)) a { «end» := trace.len } =
        ok (sliceOf (a.val.take P.traceEdges.length)) := by
    have fit : trace.len.val ≤ 64 := by rw [traceLen]; exact width
    rw [force_array_prefix a trace.len fit, traceLen]
  change (do let result ← buf
             match result with
             | none => ok (some verdict.AdjointFailure.Arithmetic)
             | some a =>
               let force ← core.array.Array.index (core.ops.index.IndexSlice
                 (core.slice.index.SliceIndexRangeToUsizeSlice Rational)) a { «end» := trace.len }
               verdict.equilibrium (blockOf P) u p y force) = _
  rw [← forceEq]
  cases buf with
  | fail | div => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some a =>
      simp only [afterWord, bindC, ret, bind_tc_ok, readPrefix]
      exact equilibrium_eq hS P (List.mem_of_getElem? hP) u y _ fieldWidth covectorShape
        (prefixWidth a) p

/-- The block and field reads in the outer adjoint loop select the exact patch inputs in
both full-frame and chart coordinates. -/
theorem selected_patch_equilibrium_eq {S : System} (hS : Registered S)
    {fields : List (Slice Rational)} {y : Slice Rational} {reactions : List (Slice Rational)}
    (shape : witnessShapes S fields y reactions = true) (p : Usize) (hp : p.val < fields.length)
    (mode : BlockMode) :
    (do let block ← verdict.block_at (topologyOf S mode).patches.deref (chartsOf S mode) p
        let field ← (fieldsOf fields).index_usize p
        verdict.patch_equilibrium block field.deref p (topologyOf S mode) y (fieldsOf reactions)) =
      patchCheck S fields y reactions p.val := by
  have count := (counts_of shape).1
  have fits : fields.length ≤ Usize.max := by rw [count]; exact patchBound hS
  have patches : (topologyOf S mode).patches.deref = patchesOf S mode := rfl
  rw [patches, block_at_eq hS mode p (hp.trans_eq count), bind_tc_ok,
    fieldsOf_read fits p hp, bind_tc_ok, deref_asVec, patch_equilibrium_eq hS shape p hp mode]

end Max.CheckedRefinementVerdict

/-- info: 'Max.CheckedRefinementVerdict.patch_equilibrium_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.patch_equilibrium_eq

/-- info: 'Max.CheckedRefinementVerdict.selected_patch_equilibrium_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.selected_patch_equilibrium_eq
