import Max.Arithmetic.CheckedRefinementVerdictTopology

/-! The Rust incidence producer fills the two already reserved vectors for one endpoint
side. Its patch and seam loops construct the CSR layout used by the verdict. -/

namespace Max.WhitneyIncidence

open Aeneas Aeneas.Std Result ControlFlow
open CheckedRefinementAdjoint CheckedRefinementVerdict
open MaxWhitneyVerdictSource.patch_curl.chain.incidence

set_option autoImplicit false

/-- The verdict's incident seam list for the endpoint side chosen by Rust. -/
def incident : Side → System → ℕ → List ℕ
  | .Lower => lowerSeams
  | .Higher => higherSeams

private def endpoint : Side → Seam → ℕ
  | .Lower => Seam.lower
  | .Higher => Seam.higher

private abbrev rows (S : System) (side : Side) := incidenceRows S (incident side)

private def matchesPatch (S : System) (side : Side) (p s : ℕ) : Bool :=
  S.seams[s]?.map (endpoint side) == some p

private theorem incident_eq_filter (S : System) (side : Side) (p : ℕ) :
    incident side S p = (List.range S.seams.length).filter (matchesPatch S side p) := by
  cases side <;> rfl

private theorem mem_incident {S : System} {side : Side} {p s : ℕ} :
    s ∈ incident side S p ↔ s < S.seams.length ∧ S.seams[s]?.map (endpoint side) = some p := by
  rw [incident_eq_filter]
  simp [matchesPatch]

private theorem endpoint_lt {S : System} (hS : Registered S) (side : Side)
    {i : ℕ} (hi : i < S.seams.length) : endpoint side S.seams[i] < S.patches.length := by
  have ⟨order, upper⟩ := hS.seamEndpoints i S.seams[i] (List.getElem?_eq_getElem hi)
  cases side
  · exact order.trans upper
  · exact upper

private theorem rows_length (S : System) (side : Side) : (rows S side).length = S.patches.length := by
  simp [incidenceRows]

/-- Exactly one row contains each seam, even when endpoints are shared by multiple seams. -/
theorem seam_ids_perm {S : System} (hS : Registered S) (side : Side) :
    List.Perm (incidenceRows S (incident side)).flatten (List.range S.seams.length) := by
  change List.Perm ((List.range S.patches.length).flatMap (incident side S)) _
  refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_flatMap.mpr ⟨?_, ?_⟩)
    List.nodup_range ?_
  · intro p _
    rw [incident_eq_filter]
    exact List.nodup_range.sublist List.filter_sublist
  · apply List.nodup_range.imp
    intro p q different s hp hq
    exact different (Option.some.inj ((mem_incident.mp hp).2.symm.trans (mem_incident.mp hq).2))
  · ext s
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨p, _, hs⟩
      exact (mem_incident.mp hs).1
    · intro hs
      exact ⟨endpoint side S.seams[s], endpoint_lt hS side hs,
        mem_incident.mpr ⟨hs, by rw [List.getElem?_eq_getElem hs]; rfl⟩⟩

private theorem flat_length {S : System} (hS : Registered S) (side : Side) :
    (rows S side).flatten.length = S.seams.length := by
  simpa only [List.length_range] using (seam_ids_perm hS side).length_eq

private theorem offsets_fit {S : System} (hS : Registered S) : S.patches.length + 1 ≤ Usize.max :=
  pointerBound _ ((Nat.add_le_add_right hS.patchCount.2 1).trans (by decide))

private theorem seam_word_bound {S : System} (hS : Registered S) {n : ℕ}
    (hn : n ≤ S.seams.length) : n ≤ UScalar.cMax .Usize :=
  hn.trans (hS.seamCount.trans (by decide))

private def offsetPrefix (rs : List (List ℕ)) (p : ℕ) : List Usize :=
  ((List.range (p + 1)).map (incidenceStart rs)).map indexWord

private theorem offsets_val {S : System} (hS : Registered S) (side : Side) :
    (offsetsOf (rows S side)).val = offsetPrefix (rows S side) S.patches.length := by
  unfold offsetsOf
  rw [rows_length, edgesOf_val (by simpa using offsets_fit hS)]
  rfl

private theorem ids_val {S : System} (hS : Registered S) (side : Side) :
    (idsOf (rows S side)).val = (rows S side).flatten.map indexWord :=
  edgesOf_val (by rw [flat_length hS side]; exact seamBound hS)

/-- The completed vectors use exactly the caller's two reservation lengths. -/
theorem reserved_lengths {S : System} (hS : Registered S) (side : Side) :
    (offsetsOf (incidenceRows S (incident side))).length = S.patches.length + 1 ∧
    (idsOf (incidenceRows S (incident side))).length = S.seams.length := by
  simp only [Slice.length, offsets_val hS, ids_val hS, offsetPrefix, List.length_map,
    List.length_range, flat_length hS, and_self]

private abbrev Words := alloc.vec.Vec Usize

private def sideWord : Side → Usize
  | .Lower => 0#usize
  | .Higher => 1#usize

private theorem side_index (side : Side) : Side.index side = ok (sideWord side) := by
  cases side <;> rfl

private theorem read_endpoint (side : Side) (s : Seam) :
    (seamOf s).ends.index_usize (sideWord side) = ok (indexWord (endpoint side s)) := by
  cases side <;> rfl

private theorem endpoint_word_eq {S : System} (hS : Registered S) (side : Side)
    (p i : Usize) (hi : i.val < S.seams.length) :
    indexWord (endpoint side S.seams[i.val]) = p ↔ endpoint side S.seams[i.val] = p.val := by
  have small : endpoint side S.seams[i.val] ≤ UScalar.cMax .Usize :=
    (endpoint_lt hS side hi).le.trans (hS.patchCount.2.trans (by decide))
  exact ⟨fun same => (indexWord_val small).symm.trans (congrArg UScalar.val same),
    fun same => UScalar.eq_of_val_eq ((indexWord_val small).trans same)⟩

private theorem seam_count_word {S : System} (hS : Registered S) :
    (seamsOf S).len.val = S.seams.length := by
  simp [seamsOf_val hS]

private def seamSuffix (S : System) (side : Side) (patch seam : ℕ) : List ℕ :=
  ((List.range S.seams.length).drop seam).filter (matchesPatch S side patch)

private theorem append_patch_loop_execution {S : System} (hS : Registered S) (side : Side)
    (p i : Usize) (ids : Words)
    (room : ids.length + (seamSuffix S side p.val i.val).length ≤ S.seams.length) :
    ∃ out : Words, append_patch_loop (seamsOf S) p (sideWord side) ids i = ok out ∧
      out.val = ids.val ++ (seamSuffix S side p.val i.val).map indexWord := by
  have guard : i < (seamsOf S).len ↔ i.val < S.seams.length := by
    change i.val < (seamsOf S).len.val ↔ _
    rw [seam_count_word hS]
  by_cases active : i.val < S.seams.length
  · obtain ⟨next, nextRun, nextVal⟩ := nextIndex i active (seamBound hS)
    have rangeSplit : (List.range S.seams.length).drop i.val =
        i.val :: (List.range S.seams.length).drop next.val := by
      rw [List.drop_eq_getElem_cons (by simpa using active), List.getElem_range, nextVal]
    let selected := if endpoint side S.seams[i.val] = p.val then [i.val] else []
    have suffixSplit : seamSuffix S side p.val i.val =
        selected ++ seamSuffix S side p.val next.val := by
      unfold seamSuffix
      rw [rangeSplit]
      by_cases found : endpoint side S.seams[i.val] = p.val <;>
        simp [selected, matchesPatch, List.getElem?_eq_getElem active, found]
    rw [suffixSplit, List.length_append] at room
    obtain ⟨pushed, pushRun, pushVal⟩ : ∃ out : Words,
        (if indexWord (endpoint side S.seams[i.val]) = p then ids.push i else ok ids) = ok out ∧
        out.val = ids.val ++ selected.map indexWord := by
      simp only [endpoint_word_eq hS side p i active]
      by_cases found : endpoint side S.seams[i.val] = p.val
      · have grow : ids.val.length < Usize.max := by
          have fits := seamBound hS
          have nonempty : 0 < selected.length := by simp [selected, found]
          change ids.length < Usize.max
          omega
        obtain ⟨out, run, value⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec ids i grow)
        exact ⟨out, by simpa only [if_pos found] using run,
          by simpa [selected, found, word_of_index (seam_word_bound hS active.le)] using value⟩
      · exact ⟨ids, by simp [found], by simp [selected, found]⟩
    have pushedLength : pushed.length = ids.length + selected.length := by
      simpa only [List.length_append, List.length_map] using congrArg List.length pushVal
    obtain ⟨out, ran, value⟩ := append_patch_loop_execution hS side p next pushed (by
      rw [pushedLength, Nat.add_assoc]
      exact room)
    have step : append_patch_loop.body (seamsOf S) p (sideWord side) ids i =
        ok (cont (pushed, next)) := by
      simp only [append_patch_loop.body, if_pos (guard.mpr active), seamsOf_read hS i active,
        read_endpoint, bind_tc_ok, pushRun, nextRun]
    refine ⟨out, ?_, by rw [value, pushVal, List.append_assoc, suffixSplit, List.map_append]⟩
    change loop _ (ids, i) = _
    rw [loop.eq_1]
    dsimp only
    rw [step]
    exact ran
  · have stop : seamSuffix S side p.val i.val = [] := by
      unfold seamSuffix
      rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt active), List.filter_nil]
    refine ⟨ids, ?_, by simp [stop]⟩
    change loop _ (ids, i) = _
    rw [loop.eq_1]
    simp [append_patch_loop.body, guard, active]
termination_by S.seams.length - i.val
decreasing_by omega

private theorem append_patch_execution {S : System} (hS : Registered S) (side : Side)
    (p : Usize) (ids : Words) (room : ids.length + (incident side S p.val).length ≤ S.seams.length) :
    ∃ out : Words, append_patch (seamsOf S) p (sideWord side) ids = ok out ∧
      out.val = ids.val ++ (incident side S p.val).map indexWord := by
  have start : seamSuffix S side p.val (0#usize).val = incident side S p.val := by
    simp [seamSuffix, incident_eq_filter]
  simpa only [start] using
    append_patch_loop_execution hS side p 0#usize ids (by simpa only [start] using room)

private theorem populate_loop_execution {S : System} (hS : Registered S) (side : Side)
    (patches p : Usize) (patchCount : patches.val = S.patches.length) (offsets ids : Words)
    (hp : p.val ≤ S.patches.length)
    (idsPrefix : ids.val = ((rows S side).take p.val).flatten.map indexWord)
    (offsetsPrefix : offsets.val = offsetPrefix (rows S side) p.val) :
    populate_loop (seamsOf S) patches offsets ids (sideWord side) p =
      ok (asVec (offsetsOf (rows S side)), asVec (idsOf (rows S side))) := by
  have guard : p < patches ↔ p.val < S.patches.length := by
    change p.val < patches.val ↔ _
    rw [patchCount]
  by_cases active : p.val < S.patches.length
  · obtain ⟨next, nextRun, nextVal⟩ := nextIndex p active (patchBound hS)
    have rowLt : p.val < (rows S side).length := by rwa [rows_length]
    have rowEq : (rows S side)[p.val] = incident side S p.val := by
      simp [incidenceRows]
    have idLen : ids.length = incidenceStart (rows S side) p.val := by
      simpa only [List.length_map, incidenceStart] using congrArg List.length idsPrefix
    have stepLen := incidenceStart_succ (rows S side) rowLt
    rw [rowEq, ← idLen, ← nextVal] at stepLen
    have room : ids.length + (incident side S p.val).length ≤ S.seams.length := by
      rw [← stepLen, ← flat_length hS side]
      exact incidenceStart_le _ _
    obtain ⟨rowIds, rowRun, rowVal⟩ := append_patch_execution hS side p ids room
    have idsNext : rowIds.val = ((rows S side).take next.val).flatten.map indexWord := by
      rw [rowVal, idsPrefix, nextVal, List.take_add_one, List.getElem?_eq_getElem rowLt,
        Option.toList_some, List.flatten_append, List.flatten_singleton, List.map_append, rowEq]
    have endWord : rowIds.len = indexWord (incidenceStart (rows S side) next.val) := by
      apply UScalar.eq_of_val_eq
      have bound : incidenceStart (rows S side) next.val ≤ S.seams.length := by
        rw [← flat_length hS side]
        exact incidenceStart_le _ _
      rw [alloc.vec.Vec.len_val, indexWord_val (seam_word_bound hS bound)]
      simpa only [List.length_map, incidenceStart] using congrArg List.length idsNext
    have offsetLen : offsets.length = p.val + 1 := by
      simpa only [offsetPrefix, List.length_map, List.length_range] using congrArg List.length offsetsPrefix
    have offsetRoom : offsets.length < S.patches.length + 1 := by omega
    obtain ⟨outOffsets, pushRun, pushVal⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.push_spec offsets rowIds.len (offsetRoom.trans_le (offsets_fit hS)))
    have offsetsNext : outOffsets.val = offsetPrefix (rows S side) next.val := by
      rw [pushVal, offsetsPrefix, endWord, nextVal]
      simp only [offsetPrefix, List.range_succ (n := p.val + 1), List.map_append,
        List.map_cons, List.map_nil]
    have loopRun := populate_loop_execution hS side patches next patchCount outOffsets rowIds
      (by omega) idsNext offsetsNext
    have step : populate_loop.body (seamsOf S) patches (sideWord side) offsets ids p =
        ok (cont (outOffsets, rowIds, next)) := by
      simp only [populate_loop.body, if_pos (guard.mpr active), rowRun, bind_tc_ok, pushRun, nextRun]
    change loop _ (offsets, ids, p) = _
    rw [loop.eq_1]
    dsimp only
    rw [step]
    exact loopRun
  · have atEnd : p.val = S.patches.length := by omega
    have offsetsEq : offsets = asVec (offsetsOf (rows S side)) := by
      apply Subtype.ext
      change offsets.val = (offsetsOf (rows S side)).val
      rw [offsetsPrefix, offsets_val hS, atEnd]
    have idsEq : ids = asVec (idsOf (rows S side)) := by
      apply Subtype.ext
      change ids.val = (idsOf (rows S side)).val
      rw [idsPrefix, ids_val hS, List.take_of_length_le (by rw [rows_length, atEnd])]
    change loop _ (offsets, ids, p) = _
    rw [loop.eq_1]
    simp [populate_loop.body, guard, active, offsetsEq, idsEq]
termination_by S.patches.length - p.val
decreasing_by omega

/-- The actual producer, started with the empty reserved vectors, returns the exact
ordered CSR layout of the selected endpoint side. -/
theorem populate_eq {S : System} (hS : Registered S) (side : Side) (patches : Usize)
    (patchCount : patches.val = S.patches.length) (offsets ids : alloc.vec.Vec Usize)
    (emptyOffsets : offsets.val = []) (emptyIds : ids.val = []) :
    populate (seamsOf S) patches side offsets ids =
      ok (asVec (offsetsOf (incidenceRows S (incident side))),
        asVec (idsOf (incidenceRows S (incident side)))) := by
  have room : offsets.length < S.patches.length + 1 := by simp [emptyOffsets]
  obtain ⟨initial, initialRun, initialVal⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.push_spec offsets 0#usize (room.trans_le (offsets_fit hS)))
  have startOffset : initial.val = offsetPrefix (rows S side) (0#usize).val := by
    rw [initialVal, emptyOffsets]
    rfl
  have startIds : ids.val = ((rows S side).take (0#usize).val).flatten.map indexWord := emptyIds
  simpa only [populate, side_index, initialRun, bind_tc_ok] using
    populate_loop_execution hS side patches 0#usize patchCount initial ids (Nat.zero_le _)
      startIds startOffset

/-- Installing the two produced sides yields the topology used by the extracted
verdict theorems. The patch and seam vectors are the registered inputs. -/
theorem topologyOf_produced {S : System} (hS : Registered S) (mode : BlockMode)
    (lowerOffsets lowerIds higherOffsets higherIds : alloc.vec.Vec Usize)
    (emptyLowerOffsets : lowerOffsets.val = []) (emptyLowerIds : lowerIds.val = [])
    (emptyHigherOffsets : higherOffsets.val = []) (emptyHigherIds : higherIds.val = []) :
    let patches := asVec (patchesOf S mode)
    let seams := asVec (seamsOf S)
    (do
      let (lo, li) ← populate seams.deref patches.len .Lower lowerOffsets lowerIds
      let (ho, hi) ← populate seams.deref patches.len .Higher higherOffsets higherIds
      ok (⟨patches, seams, lo, li, ho, hi⟩ : RawTopology)) = ok (topologyOf S mode) := by
  have count : (asVec (patchesOf S mode)).len.val = S.patches.length := by
    simp [asVec, patchesOf_val hS]
  simp only [deref_asVec, populate_eq hS .Lower _ count _ _ emptyLowerOffsets emptyLowerIds,
    populate_eq hS .Higher _ count _ _ emptyHigherOffsets emptyHigherIds, bind_tc_ok]
  rfl

end Max.WhitneyIncidence

/-- info: 'Max.WhitneyIncidence.seam_ids_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WhitneyIncidence.seam_ids_perm

/-- info: 'Max.WhitneyIncidence.reserved_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WhitneyIncidence.reserved_lengths

/-- info: 'Max.WhitneyIncidence.populate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WhitneyIncidence.populate_eq

/-- info: 'Max.WhitneyIncidence.topologyOf_produced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WhitneyIncidence.topologyOf_produced
