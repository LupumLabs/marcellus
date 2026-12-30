import Navier.StaggeredCapture.GradientRow

/-! The last-axis periodic gradient joins the last and first cells, then writes the tail. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace GradientRow

def previous (n i : ℕ) := if i = 0 then n - 1 else i - 1

variable {T : Type} [Inhabited T]

private theorem restore (out tail : Slice T) (v : T)
    (nonempty : 0 < out.val.length) (size : tail.val.length = out.val.length - 1) :
    let first := out.set 0#usize v
    let result := first.val.setSlice! 1 tail.val
    result.length = out.val.length ∧ result[0]! = v ∧
      ∀ j < tail.val.length, result[j+1]! = tail.val[j]! ∧ first.val[j+1]! = out.val[j+1]! := by
  dsimp only
  rw [Slice.set_val_eq, show (0#usize).val = 0 by rfl]
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by decide)]
    simp [getElem!_pos, nonempty]
  · intro j hj
    have inside : j+1 < out.val.length := by omega
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by rw [List.length_set]; omega)]
    simp [getElem!_pos, inside]

theorem periodic (copy : core.marker.Copy T) (sub mul : T → T → T) (g : T)
    (own out : Slice T) (nonempty : 0 < out.val.length)
    (covers : out.val.length ≤ own.val.length) :
    stencil.subtract_periodic copy (minus sub) (times mul) g own out ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = lane sub mul g own.val[previous out.val.length i]! out.val[i]! own.val[i]! ⦄ := by
  obtain ⟨p, rp, data, count⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨out.len⟩ own covers)
  change p.val = own.val.slice 0 out.val.length at data
  change p.val.length = out.val.length at count
  have at_p (i : ℕ) (hi : i < out.val.length) : p.val[i]! = own.val[i]! := by
    rw [data, List.getElem!_slice 0 _ i _ ⟨covers, by simpa using hi⟩, zero_add]
  obtain ⟨last, dec, lastIndex, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := out.len) (y := 1#usize) (by scalar_tac))
  change last.val = out.val.length - 1 at lastIndex
  let v := lane sub mul g p.val[last.val]! out.val[0]! p.val[0]!
  let first := out.set 0#usize v
  have len : first.val.length = out.val.length := by simp [first, Slice.set_val_eq]
  obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec out 0#usize v nonempty)
  obtain ⟨high, get, highData, highLen⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ p
      (show 1 ≤ p.val.length by omega))
  obtain ⟨⟨tail, back⟩, take, tailData, tailLen, put⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨1#usize⟩ first
      (show 1 ≤ first.val.length by omega))
  change high.val = p.val.drop 1 at highData
  change tail.val = first.val.drop 1 at tailData
  change high.val.length = p.val.length - 1 at highLen
  change tail.val.length = first.val.length - 1 at tailLen
  obtain ⟨updated, call, size, words⟩ := spec_imp_exists
    (map copy sub mul g p high tail (by omega) (by omega))
  have filled : (back updated).val = first.val.setSlice! 1 updated.val := put updated
  obtain ⟨length, head, rest⟩ := restore out updated v nonempty (by omega)
  have diff : stencil.difference (minus sub) (times mul) g p.val[last.val]! p.val[0]! =
      ok (mul g (sub p.val[0]! p.val[last.val]!)) := rfl
  have applyHead : (minus sub).sub out.val[0]! (mul g (sub p.val[0]! p.val[last.val]!)) = ok v := rfl
  change Slice.update out 0#usize v = ok first at write
  simp! only [stencil.subtract_periodic, core.slice.index.Slice.index,
    core.slice.index.Slice.index_mut, rp, RowUpdate.read out 0#usize nonempty, dec,
    RowUpdate.read p last (by omega), RowUpdate.read p 0#usize (show 0 < p.val.length by omega),
    show (0#usize).val = 0 by rfl, diff, applyHead, write, get, take, call, bind_tc_ok, spec_ok]
  rw [filled]
  unfold first
  refine ⟨length, ?_⟩
  rintro (_ | j) hi
  · rw [head]
    unfold v
    rw [at_p _ (by omega), at_p 0 nonempty, lastIndex]
    rfl
  · obtain ⟨result, old⟩ := rest j (by omega)
    change first.val[j+1]! = _ at old
    rw [result, words j (by omega), highData, tailData, List.getElem!_drop,
      List.getElem!_drop, add_comm 1 j, old, at_p j (by omega), at_p _ hi]
    simp [previous]

end GradientRow

/-- info: 'Navier.StaggeredCapture.GradientRow.periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GradientRow.periodic

end
end Navier.StaggeredCapture
