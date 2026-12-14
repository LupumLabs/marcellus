import Navier.GuardedRunPublicSource.Funs

namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid.reference_episode.guarded.run

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The copied replacement has the range length before the callback is applied. -/
theorem copy_instructions_total (instructions : Slice GuardedRunInstruction) (count : Std.Usize)
    (same : count.val = instructions.val.length) (bounded : count.val ≤ 256) :
    ∃ copied, copy_instructions instructions count = ok copied ∧
      copied.val = instructions.val ++ List.replicate (256 - count.val) .Resume := by
  let initial := Array.repeat 256#usize GuardedRunInstruction.Resume
  obtain ⟨⟨destination, back⟩, selected, destinationVal, destinationLength, backVal⟩ :=
    spec_imp_exists (Array.index_mut_SliceIndexRangeToUsizeSlice initial
      { «end» := count } (by scalar_tac))
  dsimp only at destinationLength
  have sameLength : destination.length = instructions.length := by
    change destination.length = instructions.val.length
    omega
  obtain ⟨replacement, copied, replacementEq⟩ := spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec GuardedRunInstruction.Insts.CoreMarkerCopy
      destination instructions sameLength)
  have replacementLength : replacement.length = count.val := by
    rw [replacementEq]
    exact same.symm
  subst replacement
  refine ⟨back instructions, ?_, ?_⟩
  · simp only [copy_instructions]
    change (do
      let (s, index_mut_back) ← core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice GuardedRunInstruction))
        initial { «end» := count }
      let s1 ← core.slice.Slice.copy_from_slice GuardedRunInstruction.Insts.CoreMarkerCopy s instructions
      ok (index_mut_back s1)) = ok (back instructions)
    simp only [selected, bind_tc_ok]
    dsimp! only
    simp only [copied, bind_tc_ok]
  · rw [backVal]
    simp only [initial, Array.repeat_val, show (256#usize).val = 256 from rfl,
      List.setSlice!, List.take_zero, List.nil_append, List.length_replicate,
      Nat.sub_zero, ← same, Nat.min_eq_left bounded, Nat.zero_add, List.drop_replicate]
    rw [same, List.take_length]

theorem copy_instructions_contents (instructions : Slice GuardedRunInstruction) (count : Std.Usize)
    (array : Array GuardedRunInstruction 256#usize)
    (same : count.val = instructions.val.length) (bounded : count.val ≤ 256)
    (actual : copy_instructions instructions count = ok array) :
    array.val = instructions.val ++ List.replicate (256 - count.val) .Resume := by
  obtain ⟨copied, called, contents⟩ := copy_instructions_total instructions count same bounded
  rw [actual] at called
  cases called
  exact contents

theorem copied_prefix (instructions : Slice GuardedRunInstruction) (count : Std.Usize)
    (array : Array GuardedRunInstruction 256#usize)
    (same : count.val = instructions.val.length) (bounded : count.val ≤ 256)
    (actual : copy_instructions instructions count = ok array) :
    array.val.take count.val = instructions.val := by
  rw [copy_instructions_contents instructions count array same bounded actual, same]
  exact List.take_append_length

theorem copied_suffix (instructions : Slice GuardedRunInstruction) (count : Std.Usize)
    (array : Array GuardedRunInstruction 256#usize)
    (same : count.val = instructions.val.length) (bounded : count.val ≤ 256)
    (actual : copy_instructions instructions count = ok array) :
    array.val.drop count.val = List.replicate (256 - count.val) .Resume := by
  rw [copy_instructions_contents instructions count array same bounded actual, same]
  exact List.drop_append_length

theorem copied_index (instructions : Slice GuardedRunInstruction) (count : Std.Usize)
    (array : Array GuardedRunInstruction 256#usize)
    (same : count.val = instructions.val.length) (bounded : count.val ≤ 256)
    (actual : copy_instructions instructions count = ok array)
    (index : Std.Usize) (inside : index.val < instructions.val.length) :
    Array.index_usize array index = Slice.index_usize instructions index := by
  simp only [Array.index_usize, Slice.index_usize, Array.getElem?_Usize_eq, Slice.getElem?_Usize_eq]
  rw [copy_instructions_contents instructions count array same bounded actual,
    List.getElem?_append_left inside]
  rfl

theorem copied_length (array : Array GuardedRunInstruction 256#usize) : array.val.length = 256 := by
  exact array.property

theorem copy_instructions_mismatch (instructions : Slice GuardedRunInstruction) (count : Std.Usize)
    (bounded : count.val ≤ 256) (mismatch : count.val ≠ instructions.val.length) :
    copy_instructions instructions count = fail .panic := by
  let initial := Array.repeat 256#usize GuardedRunInstruction.Resume
  obtain ⟨⟨destination, back⟩, selected, destinationVal, destinationLength, backVal⟩ :=
    spec_imp_exists (Array.index_mut_SliceIndexRangeToUsizeSlice initial
      { «end» := count } (by scalar_tac))
  dsimp only at destinationLength
  have unequal : destination.len ≠ instructions.len := by
    intro same
    have sameVal := congrArg UScalar.val same
    simp only [Slice.len_val] at sameVal
    exact mismatch (destinationLength.symm.trans sameVal)
  simp only [copy_instructions]
  change (do
    let (s, index_mut_back) ← core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice GuardedRunInstruction))
      initial { «end» := count }
    let s1 ← core.slice.Slice.copy_from_slice GuardedRunInstruction.Insts.CoreMarkerCopy s instructions
    ok (index_mut_back s1)) = fail .panic
  simp only [selected, bind_tc_ok]
  dsimp! only
  simp only [core.slice.Slice.copy_from_slice, unequal, ↓reduceIte, bind_tc_fail]

theorem copy_instructions_range_failure (instructions : Slice GuardedRunInstruction) (count : Std.Usize)
    (oversized : 256 < count.val) : copy_instructions instructions count = fail .panic := by
  have outside : ¬ count ≤ (Array.repeat 256#usize GuardedRunInstruction.Resume).to_slice.length := by
    simp only [Array.to_slice, Array.repeat_val, Slice.length, List.length_replicate]
    exact Nat.not_le.mpr oversized
  simp only [copy_instructions, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    outside, ↓reduceIte, bind_tc_fail]

end Navier.Verification.GuardedRunExecution
