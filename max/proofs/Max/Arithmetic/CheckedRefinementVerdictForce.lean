import Max.Arithmetic.CheckedRefinementVerdictEncoding
import Max.Arithmetic.CheckedRefinementVerdictSearch

/-! The extracted reaction fold and force buffer implement the ordered signed reaction
stages on registered tables. The equations preserve the first checked arithmetic refusal. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain.verdict
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

private abbrev RustSeam := MaxWhitneyVerdictSource.patch_curl.chain.Seam
private abbrev ReactionWords := Slice (alloc.vec.Vec Rational)

private structure ReactionTables (S : System) (words : List (Slice Rational))
    (seams : Slice RustSeam) (reactions : ReactionWords) : Prop where
  registered : Registered S
  edges : seams.val.map (fun s => s.edges.val.map UScalar.val) = S.seams.map Seam.edges
  reactions : reactions.val.map (fun r => r.val) = words.map (fun r => r.val)
  count : words.length = S.seams.length
  shape : ∀ (j : ℕ) (seam : Seam) (r : Slice Rational), S.seams[j]? = some seam →
    words[j]? = some r → r.length = seam.edges.length

private theorem reaction_at_eq {S : System} {words : List (Slice Rational)}
    {seams : Slice RustSeam} {reactions : ReactionWords}
    (h : ReactionTables S words seams reactions) (seam edge : Usize) :
    ∃ word, reaction_at seams seam edge reactions = ok word ∧
      reactionAt S words seam.val edge.val = ret word := by
  have seamCount : seams.length = S.seams.length := by
    simpa only [Slice.length, List.length_map] using congrArg List.length h.edges
  by_cases inside : seam.val < S.seams.length
  · have rustIn : seam.val < seams.length := seamCount ▸ inside
    let rustSeam := seams.val[seam.val]
    let specSeam := S.seams[seam.val]
    have hs : S.seams[seam.val]? = some specSeam := List.getElem?_eq_getElem inside
    have edges : rustSeam.edges.val.map UScalar.val = specSeam.edges := by
      have eq := congrArg (fun xs : List (List ℕ) => xs[seam.val]?) h.edges
      simpa only [List.getElem?_map, List.getElem?_eq_getElem rustIn, hs, Option.map_some,
        Option.some.injEq] using eq
    obtain ⟨result, search, index⟩ := edge_index_eq (alloc.vec.Vec.deref rustSeam.edges) edge
      (by simpa only [alloc.vec.Vec.deref, edges] using h.registered.seamEdges_sorted hs)
    simp only [alloc.vec.Vec.deref, edges] at index
    simp only [reaction_at, UScalar.lt_equiv, Slice.len_val, rustIn, if_true,
      read_slice seams seam rustIn, bind_tc_ok, ← show rustSeam = seams.val[seam.val] by rfl,
      search, reactionAt, hs]
    cases result with
    | none =>
      simp only [Option.map_none] at index
      rw [← index]
      exact ⟨Rational.ZERO, rfl, rfl⟩
    | some i =>
      simp only [Option.map_some] at index
      rw [← index]
      have specIn : seam.val < words.length := h.count ▸ inside
      have reactionCount : reactions.length = words.length := by
        simpa only [Slice.length, List.length_map] using congrArg List.length h.reactions
      have reactionIn : seam.val < reactions.length := reactionCount ▸ specIn
      let values := alloc.vec.Vec.deref reactions.val[seam.val]
      let specValues := words[seam.val]
      have hr : words[seam.val]? = some specValues := List.getElem?_eq_getElem specIn
      have equalWords : values.val = specValues.val := by
        have eq := congrArg (fun xs : List (List Rational) => xs[seam.val]?) h.reactions
        simpa only [values, alloc.vec.Vec.deref, List.getElem?_map, List.getElem?_eq_getElem reactionIn, hr,
          Option.map_some, Option.some.injEq] using eq
      have specPos : i.val < specValues.length := by
        rw [h.shape seam.val specSeam specValues hs hr]
        exact (List.idxOf?_eq_some_iff.mp index.symm).1
      have wordGet : values.val[i.val]? = some specValues.val[i.val] := by
        rw [equalWords, List.getElem?_eq_getElem specPos]
      refine ⟨specValues.val[i.val], ?_, ?_⟩
      · simp only [read_slice reactions seam reactionIn, bind_tc_ok]
        change Slice.index_usize values i = _
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, wordGet]
      · simp only [lookupC, hr, bindC, ret, bind_tc_ok, List.getElem?_eq_getElem specPos]
  · have rustOut : ¬seam.val < seams.length := by simpa only [seamCount] using inside
    have hs := List.getElem?_eq_none (Nat.le_of_not_gt inside)
    exact ⟨Rational.ZERO, by simp [reaction_at, UScalar.lt_equiv, rustOut],
      by simp [reactionAt, hs]⟩

private theorem carryC_map {α β σ : Type} (f : α → β) (step : σ → β → Checked σ)
    (items : List α) (s : σ) :
    carryC (fun acc item => step acc (f item)) s items = carryC step s (items.map f) := by
  induction items generalizing s with
  | nil => rfl
  | cons item rest ih =>
    simp only [carryC, List.map_cons, ih]

private theorem reaction_sum_eq {S : System} {words : List (Slice Rational)}
    {seams : Slice RustSeam} {reactions : ReactionWords}
    (h : ReactionTables S words seams reactions) (incident : Slice Usize) (edge : Usize) :
    reaction_sum seams incident edge reactions =
      reactionSum S words (incident.val.map UScalar.val) edge.val := by
  let step (total : Rational) (seam : Usize) :=
    bindC (reactionAt S words seam.val edge.val) fun word => total.add word
  have fold (total : Rational) (i : Usize) (within : i.val ≤ incident.length) :
      reaction_sum_loop seams incident edge reactions total i =
        carryC step total (incident.val.drop i.val) := by
    unfold reaction_sum_loop
    apply foldSuffix (state := fun total i => (total, i)) (hi := within)
    · intro total i atEnd
      change i.val = incident.length at atEnd
      have outside : ¬i.val < incident.length := by omega
      simp [reaction_sum_loop.body, UScalar.lt_equiv, outside]
    · intro total i inside
      obtain ⟨next, advance, index⟩ := nextIndex i inside incident.property
      obtain ⟨word, rust, spec⟩ := reaction_at_eq h incident.val[i.val] edge
      refine ⟨next, index, ?_⟩
      simp [reaction_sum_loop.body, UScalar.lt_equiv, inside, read_slice incident i inside,
        rust, step, spec, bindC, ret, advance]
      intro result _
      cases result <;> rfl
  unfold reaction_sum
  cases hi : incident.val with
  | nil => simp [core.slice.Slice.is_empty, Slice.length, hi, reactionSum, ret]
  | cons first rest =>
    have length : 1 ≤ incident.length := by simp [Slice.length, hi]
    have nonempty : incident.length ≠ 0 := by omega
    have head : Slice.index_usize incident 0#usize = ok first := by
      simp [Slice.index_usize, hi]
    obtain ⟨word, rust, spec⟩ := reaction_at_eq h first edge
    simp only [core.slice.Slice.is_empty, nonempty, decide_false, bind_tc_ok, Bool.false_eq_true,
      if_false, head, rust, fold word 1#usize length, hi, List.map_cons, reactionSum, spec,
      bindC, ret]
    change carryC step word rest = _
    exact carryC_map UScalar.val (fun acc s =>
      bindC (reactionAt S words s edge.val) fun r => acc.add r) rest word

private theorem take_set_next {α : Type} {xs : List α} {i : ℕ} (h : i < xs.length)
    (x : α) : (xs.set i x).take (i + 1) = xs.take i ++ [x] := by
  rw [List.take_add_one, List.take_set, List.getElem?_set, if_pos rfl, if_pos h,
    Option.toList_some, List.set_eq_of_length_le (by simp)]

private theorem force_vector_loop_eq {S : System} {words : List (Slice Rational)}
    {seams : Slice RustSeam} {reactions : ReactionWords}
    (h : ReactionTables S words seams reactions) (trace lower higher : Slice Usize)
    (p : ℕ) (P : Patch) (htrace : trace.val.map UScalar.val = P.traceEdges)
    (hlower : lower.val.map UScalar.val = lowerSeams S p)
    (hhigher : higher.val.map UScalar.val = higherSeams S p)
    (width : P.traceEdges.length ≤ 64) (force : Std.Array Rational 64#usize) (i : Usize)
    (within : i.val ≤ P.traceEdges.length) :
    bindC (force_vector_loop trace seams lower higher reactions force i)
      (fun array => ret (sliceOf (array.val.take P.traceEdges.length))) =
    bindC (carryC (fun acc e => bindC (forceAt S words p e) fun word => ret (acc ++ [word]))
      (force.val.take i.val) (P.traceEdges.drop i.val)) (fun ws => ret (sliceOf ws)) := by
  have traceLength : trace.length = P.traceEdges.length := by
    simpa only [Slice.length, List.length_map] using congrArg List.length htrace
  rw [force_vector_loop, loop.eq_1]
  dsimp only
  by_cases inside : i.val < P.traceEdges.length
  · have rustIn : i.val < trace.length := traceLength ▸ inside
    have bound : i.val < force.length := by
      have len : force.val.length = 64 := force.property
      change i.val < force.val.length
      omega
    let edge := trace.val[i.val]
    have edgeEq : edge.val = P.traceEdges[i.val] := by
      have eq := congrArg (fun xs : List ℕ => xs[i.val]?) htrace
      simpa only [List.getElem?_map, List.getElem?_eq_getElem rustIn,
        List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] using eq
    obtain ⟨next, advance, index⟩ := nextIndex i rustIn trace.property
    have write (word : Rational) : Array.update force i word = ok (force.set i word) := by
      obtain ⟨out, run, set⟩ := WP.spec_imp_exists (Array.update_spec force i word bound)
      rw [run, set]
    have body : force_vector_loop.body trace seams lower higher reactions force i = (do
        let word ← forceAt S words p edge.val
        match word with
        | none => ok (done none)
        | some word => ok (cont (force.set i word, next))) := by
      simp only [force_vector_loop.body, UScalar.lt_equiv, Slice.len_val, rustIn,
        if_true, read_slice trace i rustIn, bind_tc_ok, ← show edge = trace.val[i.val] by rfl,
        reaction_sum_eq h lower edge, reaction_sum_eq h higher edge, hlower, hhigher,
        forceAt]
      cases reactionSum S words (lowerSeams S p) edge.val with
      | fail | div => rfl
      | ok l =>
        cases l with
        | none => rfl
        | some l =>
          cases reactionSum S words (higherSeams S p) edge.val with
          | fail | div => rfl
          | ok r =>
            cases r with
            | none => rfl
            | some r =>
              simp only [bindC, bind_tc_ok]
              cases l.sub r with
              | fail | div => rfl
              | ok signed =>
                cases signed with
                | none => rfl
                | some signed => simp only [bind_tc_ok, write, advance]
    rw [body, List.drop_eq_getElem_cons inside, ← edgeEq, carryC]
    cases step : forceAt S words p edge.val with
    | fail | div => simp [bindC]
    | ok out =>
      cases out with
      | none => simp [bindC]
      | some word =>
        have rest := force_vector_loop_eq h trace lower higher p P htrace hlower hhigher
          width (force.set i word) next (by omega)
        rw [index, Array.set_val_eq, take_set_next bound] at rest
        simpa [bindC, ret, step, force_vector_loop] using rest
  · have atEnd : i.val = P.traceEdges.length := by omega
    have rustOut : ¬i.val < trace.length := by simpa only [traceLength] using inside
    have body : force_vector_loop.body trace seams lower higher reactions force i =
        ok (done (some force)) := by
      simp only [force_vector_loop.body, UScalar.lt_equiv, Slice.len_val, if_neg rustOut]
    simp [body, atEnd, carryC, bindC, ret]
termination_by P.traceEdges.length - i.val
decreasing_by omega

/-- The extracted signed reaction stage produces the checked force words in trace edge order.
The prefix is the part of the fixed buffer passed to equilibrium. -/
theorem force_vector_eq {S : System} {words : List (Slice Rational)} {p : ℕ} {P : Patch}
    (hS : Registered S) (hP : S.patches[p]? = some P)
    (trace : Slice Usize) (seams : Slice RustSeam) (lower higher : Slice Usize)
    (reactions : ReactionWords)
    (hedges : seams.val.map (fun s => s.edges.val.map UScalar.val) = S.seams.map Seam.edges)
    (hwords : reactions.val.map (fun r => r.val) = words.map (fun r => r.val))
    (count : words.length = S.seams.length)
    (shape : ∀ (j : ℕ) (seam : Seam) (r : Slice Rational), S.seams[j]? = some seam →
      words[j]? = some r → r.length = seam.edges.length)
    (htrace : trace.val.map UScalar.val = P.traceEdges)
    (hlower : lower.val.map UScalar.val = lowerSeams S p)
    (hhigher : higher.val.map UScalar.val = higherSeams S p) :
    bindC (force_vector trace seams lower higher reactions)
      (fun array => ret (sliceOf (array.val.take P.traceEdges.length))) =
    forceVector S words p P := by
  have width := hS.traceWidth hP
  have tables : ReactionTables S words seams reactions := ⟨hS, hedges, hwords, count, shape⟩
  rw [force_vector, force_vector_loop_eq tables trace lower higher p P htrace hlower hhigher
    width _ 0#usize (Nat.zero_le _)]
  unfold forceVector
  rw [List.take_of_length_le width]
  simp only [show (0#usize : Usize).val = 0 by rfl, List.take_zero, List.drop_zero]
  generalize hb : carryC (fun acc e => bindC (forceAt S words p e) fun word => ret (acc ++ [word]))
    [] P.traceEdges = build
  cases build with
  | fail | div => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some ws =>
      have run : carryC (fun acc e => bindC (forceAt S words p e) fun word => ret (acc ++ [word]))
          [] (P.traceEdges.take 64) = ok (some ws) := by
        simpa only [List.take_of_length_le width] using hb
      obtain ⟨b1, b2⟩ := forceVector_guard hS hP words ws run
      have size : ws.length ≤ Usize.max := b1.trans (pointerBound 64 (by decide))
      have guard : ws.length ≤ 64 ∧ P.traceEdges.length ≤ 64 := ⟨b1, b2⟩
      simp only [bindC, bind_tc_ok, dif_pos guard, ret, Result.ok.injEq, Option.some.injEq]
      exact (Slice.eq_iff ..).mpr (sliceOf_val size)

/-- Slicing the extracted force buffer as in `patch_equilibrium` gives its trace prefix. -/
theorem force_array_prefix (force : Std.Array Rational 64#usize) (n : Usize)
    (bound : n.val ≤ 64) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Rational)) force { «end» := n } =
    ok (sliceOf (force.val.take n.val)) := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have len : n.val ≤ (Array.to_slice force).length := by
    change n.val ≤ force.val.length
    rwa [Array.length_eq]
  obtain ⟨read, run, val, _⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ (Array.to_slice force) len)
  rw [run, Result.ok.injEq]
  apply (Slice.eq_iff ..).mpr
  rw [val, List.slice_zero_j]
  exact (sliceOf_val ((List.length_take_le _ _).trans (len.trans (Array.to_slice force).property))).symm

end Max.CheckedRefinementVerdict

/-- info: 'Max.CheckedRefinementVerdict.force_vector_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.force_vector_eq

/-- info: 'Max.CheckedRefinementVerdict.force_array_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.force_array_prefix
