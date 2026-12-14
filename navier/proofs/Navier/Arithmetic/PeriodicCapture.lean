import Navier.Arithmetic.PeriodicAdmission

/-! The finite-word snapshot preserves every active stored bit. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations reference.transport.periodic.audit

namespace Navier.SourceProofs.Arithmetic.PeriodicCapture

private abbrev CaptureState := Array Std.U64 64#usize × Array Std.U64 64#usize × Std.Usize

def bits (input : Slice FiniteBinary64) : Slice Std.U64 :=
  ⟨input.val.map FiniteBinary64.bits, by simpa using input.property⟩

def Copied (input : Slice FiniteBinary64) (output : Array Std.U64 64#usize) (count : Nat) : Prop :=
  ∀ index < count, output.val[index]! = (bits input).val[index]!

theorem bit_at (input : Slice FiniteBinary64) (index : Nat) (inside : index < input.val.length) :
    (bits input).val[index]! = input.val[index].bits := by
  unfold bits
  rw [getElem!_pos (input.val.map FiniteBinary64.bits) index (by simpa using inside)]
  simp only [List.getElem_map]

private theorem copied_set (input : Slice FiniteBinary64) (output : Array Std.U64 64#usize) (cell : Std.Usize)
    (bounded : cell.val < 64) (prior : Copied input output cell.val) :
    Copied input (output.set cell (bits input).val[cell.val]!) (cell.val + 1) := by
  intro index inside
  by_cases before : index < cell.val
  · have unchanged := Array.getElem!_Nat_set_ne output cell index (bits input).val[cell.val]! (by omega)
    simp only [Array.getElem!_Nat_eq] at unchanged
    exact unchanged.trans (prior index before)
  · have same : index = cell.val := by omega
    subst index
    simpa only [Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq output cell cell.val (bits input).val[cell.val]! ⟨rfl, by simpa using bounded⟩

theorem capture_spec (source derivative : Slice FiniteBinary64)
    (shape : derivative.val.length = source.val.length) (bounded : source.val.length ≤ 64) :
    capture source derivative ⦃ returned =>
      Copied source returned.1 source.val.length ∧ Copied derivative returned.2 source.val.length ⦄ := by
  unfold capture capture_loop
  dsimp only
  apply loop.spec_decr_nat
    (measure := fun (state : CaptureState) => source.val.length - state.2.2.val)
    (inv := fun (state : CaptureState) => state.2.2.val ≤ source.val.length ∧ Copied source state.1 state.2.2.val ∧ Copied derivative state.2.1 state.2.2.val)
    (post := fun (returned : Array Std.U64 64#usize × Array Std.U64 64#usize) => Copied source returned.1 source.val.length ∧ Copied derivative returned.2 source.val.length)
    (body := fun (state : CaptureState) => capture_loop.body source derivative state.1 state.2.1 state.2.2)
    (x := (Array.repeat 64#usize 0#u64, Array.repeat 64#usize 0#u64, 0#usize))
  · rintro ⟨left, right, cell⟩ ⟨count, left_prior, right_prior⟩
    dsimp only at count left_prior right_prior
    dsimp only
    by_cases inside : cell.val < source.val.length
    · have active : cell < Slice.len source := by scalar_tac
      obtain ⟨lv, read_left, left_at⟩ := spec_imp_exists (Slice.index_usize_spec source cell inside)
      obtain ⟨rv, read_right, right_at⟩ := spec_imp_exists (Slice.index_usize_spec derivative cell (by simpa [shape] using inside))
      obtain ⟨left_next, left_call, left_eq⟩ := spec_imp_exists (Array.update_spec left cell lv.bits (by scalar_tac))
      obtain ⟨right_next, right_call, right_eq⟩ := spec_imp_exists (Array.update_spec right cell rv.bits (by scalar_tac))
      subst left_next right_next
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = cell.val + 1 := by scalar_tac
      simp only [capture_loop.body, if_pos active, read_left, read_right, FiniteBinary64.to_bits,
        bind_tc_ok, left_call, right_call, advanced, spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [next_count, left_at, ← bit_at source cell.val inside]
        exact copied_set source left cell (by omega) left_prior
      · rw [next_count, right_at, ← bit_at derivative cell.val (by omega)]
        exact copied_set derivative right cell (by omega) right_prior
    · have finished : ¬cell < Slice.len source := by scalar_tac
      have final_count : cell.val = source.val.length := by omega
      simp only [capture_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using And.intro left_prior right_prior
  · simp [Copied]

theorem copied_prefix (input : Slice FiniteBinary64) (output : Array Std.U64 64#usize) (cells : Std.Usize)
    (shape : input.val.length = cells.val) (bounded : cells.val ≤ 64) (copied : Copied input output cells.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
      output ⟨cells⟩ = ok (bits input) := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨result, actual, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨cells⟩ output.to_slice (by simpa using bounded))
  have exact_bits : result = bits input := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [bits, shape] using length
    · intro index in_result in_input
      have inside : index < cells.val := by simpa [Slice.length, length] using in_result
      have digit := copied index inside
      simp only [values, Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero] at *
      simpa only [List.getElem_take, getElem!_pos output.val index (by simp; omega),
        getElem!_pos (bits input).val index in_input] using digit
  rw [exact_bits] at actual
  exact actual

end Navier.SourceProofs.Arithmetic.PeriodicCapture

/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicCapture.bits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicCapture.bits
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicCapture.Copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicCapture.Copied
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicCapture.bit_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicCapture.bit_at
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicCapture.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicCapture.capture_spec
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicCapture.copied_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicCapture.copied_prefix
