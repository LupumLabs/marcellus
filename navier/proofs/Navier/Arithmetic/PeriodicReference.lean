import Navier.Arithmetic.TransportFace
import Navier.Semantics.PeriodicReference

/-! The bounded Rust loop refines sequential rounded periodic assembly. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations reference.transport reference.transport.periodic
open Navier.SourceProofs.Arithmetic.FiniteOperand

namespace Navier.SourceProofs.Arithmetic.PeriodicReference


abbrev Buffer := Array FiniteBinary64 64#usize
abbrev Returned := core.result.Result Derivative Overflow

def words (values : List FiniteBinary64) (index : Nat) : Nat :=
  if h : index < values.length then values[index].bits.val else 0

def ValidValues (values : List FiniteBinary64) : Prop :=
  ∀ index, (bound : index < values.length) → Valid values[index]

def input (source : Slice FiniteBinary64) (right left : FiniteBinary64) : Navier.Semantics.PeriodicReference.Input :=
  ⟨source.val.length, right.bits.val, left.bits.val, words source.val⟩

def outcome : Returned → Navier.Semantics.PeriodicReference.Outcome
  | .Ok derivative => .success (words derivative.values.val)
  | .Err error => .overflow error.face.val (TransportFace.stage error.stage)

def ValidReturn (cells : Nat) : Returned → Prop
  | .Ok derivative => derivative.cells.val = cells ∧ cells ≤ 64 ∧ ValidValues derivative.values.val
  | .Err _ => True

theorem zero_valid : Valid FiniteBinary64.ZERO ∧ FiniteBinary64.ZERO.bits.val = 0 := by
  norm_num [Valid, FiniteDecoding.FiniteDecoded, FiniteBinary64.ZERO, binary64.Finite.ZERO,
    Word.Decoded, Word.Admitted, FiniteDecoding.unsigned,
    Word.magnitude, Word.exponent, Word.fraction]

private theorem valid_set (values : Buffer) (cell : Std.Usize) (value : FiniteBinary64)
    (prior : ValidValues values.val) (valid : Valid value) : ValidValues (values.set cell value).val := by
  intro index bound
  by_cases same : cell.val = index
  · have equal := Array.getElem_Nat_set_eq values cell index value (by simpa using bound) same
    change (values.set cell value).val[index] = value at equal
    rw [equal]
    exact valid
  · have prior_bound : index < values.val.length := by simpa using bound
    have equal := Array.getElem_Nat_set_ne values cell index value (by simpa using bound) same
    change (values.set cell value).val[index] = values.val[index] at equal
    rw [equal]
    exact prior index (by simpa using bound)

private theorem words_set (values : Buffer) (cell : Std.Usize) (value : FiniteBinary64)
    (within : cell.val < 64) :
    words (values.set cell value).val = fun index => if index = cell.val then value.bits.val else words values.val index := by
  funext index
  by_cases bound : index < 64
  · have at_bound : index < values.val.length := by simpa using bound
    have set_bound : index < (values.set cell value).val.length := by simpa using bound
    simp only [words, dif_pos at_bound, dif_pos set_bound]
    by_cases same : index = cell.val
    · rw [if_pos same]
      have equal := Array.getElem_Nat_set_eq values cell index value (by simpa using bound) same.symm
      change (values.set cell value).val[index] = value at equal
      rw [equal]
    · rw [if_neg same]
      have equal := Array.getElem_Nat_set_ne values cell index value (by simpa using bound) (Ne.symm same)
      change (values.set cell value).val[index] = values.val[index] at equal
      rw [equal]
  · have at_bound : ¬index < values.val.length := by simpa using bound
    have set_bound : ¬index < (values.set cell value).val.length := by simpa using bound
    have different : index ≠ cell.val := by omega
    simp only [words, dif_neg at_bound, dif_neg set_bound, if_neg different]

private theorem words_update (values : Buffer) (cell next : Std.Usize) (result : FaceUpdate)
    (cell_bound : cell.val < 64) (next_bound : next.val < 64) :
    words ((values.set cell result.left).set next result.right).val =
      Navier.Semantics.PeriodicReference.update (words values.val) cell.val next.val
        ⟨result.flux.bits.val, result.left.bits.val, result.right.bits.val⟩ := by
  rw [words_set _ _ _ next_bound, words_set _ _ _ cell_bound]
  rfl

theorem loop_spec (source : Slice FiniteBinary64) (right left : FiniteBinary64) (cells : Std.Usize)
    (shape : source.val.length = cells.val) (minimum : 3 ≤ cells.val) (maximum : cells.val ≤ 64)
    (source_valid : ValidValues source.val) (right_valid : Valid right) (left_valid : Valid left)
    (initial : Buffer) (initial_valid : ValidValues initial.val)
    (initial_words : words initial.val = fun _ => 0) :
    assemble_loop source right left cells initial 0#usize ⦃ returned =>
      ValidReturn cells.val returned ∧ Navier.Semantics.PeriodicReference.Evaluates (input source right left) (outcome returned) ⦄ := by
  unfold assemble_loop
  apply loop.spec_decr_nat
    (measure := fun (_, cell) => cells.val - cell.val)
    (inv := fun (values, cell) => cell.val ≤ cells.val ∧ ValidValues values.val ∧
      Navier.Semantics.PeriodicReference.Prefix (input source right left) cell.val (words values.val))
    (post := fun returned => ValidReturn cells.val returned ∧ Navier.Semantics.PeriodicReference.Evaluates (input source right left) (outcome returned))
    (body := fun (values, cell) => assemble_loop.body source right left cells values cell)
    (x := (initial, 0#usize))
  · rintro ⟨values, cell⟩ ⟨count, values_valid, prior⟩
    dsimp only
    by_cases inside : cell.val < cells.val
    · have active : cell < cells := by scalar_tac
      have within : cell.val < 64 := by omega
      obtain ⟨successor, advanced, successor_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have successor_count : successor.val = cell.val + 1 := by scalar_tac
      obtain ⟨next, wrapped, next_value⟩ := spec_imp_exists
        (Std.Usize.rem_spec (x := successor) (y := cells) (by scalar_tac))
      have next_count : next.val = (cell.val + 1) % cells.val := by scalar_tac
      have next_inside : next.val < cells.val := by rw [next_count]; exact Nat.mod_lt _ (by omega)
      have next_within : next.val < 64 := by omega
      obtain ⟨lv, read_lv, lv_at⟩ := spec_imp_exists (Slice.index_usize_spec source cell (by simpa [Slice.length, shape] using inside))
      obtain ⟨rv, read_rv, rv_at⟩ := spec_imp_exists (Slice.index_usize_spec source next (by simpa [Slice.length, shape] using next_inside))
      obtain ⟨la, read_la, la_at⟩ := spec_imp_exists (Array.index_usize_spec values cell (by simpa using within))
      obtain ⟨ra, read_ra, ra_at⟩ := spec_imp_exists (Array.index_usize_spec values next (by simpa using next_within))
      obtain ⟨returned, face_called, valid_return, meaning⟩ := TransportFace.face_spec right left lv rv la ra
        right_valid left_valid (lv_at ▸ source_valid cell.val (by omega))
        (rv_at ▸ source_valid next.val (by omega)) (la_at ▸ values_valid cell.val (by simpa using within))
        (ra_at ▸ values_valid next.val (by simpa using next_within))
      have meaning_at : Navier.Semantics.TransportFace.Evaluates
          (Navier.Semantics.PeriodicReference.faceInput (input source right left) (words values.val) cell.val) (TransportFace.outcome returned) := by
        have ring_next : Navier.Semantics.PeriodicReference.nextCell (input source right left) cell.val = next.val := by simp only [Navier.Semantics.PeriodicReference.nextCell, input, shape, next_count]
        unfold Navier.Semantics.PeriodicReference.faceInput
        rw [ring_next]
        simpa only [input, words, dif_pos (show cell.val < source.val.length by omega),
          dif_pos (show next.val < source.val.length by omega), dif_pos (show cell.val < values.val.length by simpa using within),
          dif_pos (show next.val < values.val.length by simpa using next_within), lv_at, rv_at, la_at, ra_at] using meaning
      cases returned with
      | Err stage =>
        simp only [assemble_loop.body, if_pos active, advanced, wrapped, read_lv, read_rv, read_la, read_ra,
          bind_tc_ok, face_called, spec_ok]
        refine ⟨trivial, ?_, words values.val, prior, meaning_at⟩
        simpa only [input, shape] using inside
      | Ok result =>
        obtain ⟨_, left_valid', right_valid'⟩ := valid_return
        obtain ⟨first, first_call, first_eq⟩ := spec_imp_exists (Array.update_spec values cell result.left (by simpa using within))
        subst first
        obtain ⟨second, second_call, second_eq⟩ := spec_imp_exists (Array.update_spec (values.set cell result.left) next result.right (by simpa using next_within))
        subst second
        simp only [assemble_loop.body, if_pos active, advanced, wrapped, read_lv, read_rv, read_la, read_ra,
          bind_tc_ok, face_called, FaceUpdate.impl.left, FaceUpdate.impl.right, first_call, second_call, spec_ok]
        refine ⟨⟨by omega, valid_set _ _ _ (valid_set _ _ _ values_valid left_valid') right_valid', ?_⟩, by omega⟩
        rw [successor_count, words_update _ _ _ _ within next_within]
        have ring_next : next.val = Navier.Semantics.PeriodicReference.nextCell (input source right left) cell.val := by simp only [Navier.Semantics.PeriodicReference.nextCell, input, shape, next_count]
        rw [ring_next]
        exact Navier.Semantics.PeriodicReference.Prefix.step prior (by simpa only [input, shape] using inside) meaning_at
    · have finished : ¬cell < cells := by scalar_tac
      have final_count : cell.val = cells.val := by omega
      simp only [assemble_loop.body, if_neg finished, spec_ok]
      exact ⟨⟨rfl, maximum, values_valid⟩, by simpa only [Navier.Semantics.PeriodicReference.Evaluates, outcome, input, shape, final_count] using prior⟩
  · exact ⟨by simp, initial_valid, initial_words ▸ Navier.Semantics.PeriodicReference.Prefix.zero⟩

theorem assemble_spec (source : Slice FiniteBinary64) (right left : FiniteBinary64)
    (minimum : 3 ≤ source.val.length) (maximum : source.val.length ≤ 64)
    (source_valid : ValidValues source.val) (right_valid : Valid right) (left_valid : Valid left) :
    assemble source right left ⦃ returned =>
      ValidReturn source.val.length returned ∧ Navier.Semantics.PeriodicReference.Evaluates (input source right left) (outcome returned) ⦄ := by
  apply loop_spec source right left (Slice.len source) rfl minimum maximum source_valid right_valid left_valid
  · intro index bound
    simp only [Array.repeat_val, List.getElem_replicate]
    exact zero_valid.1
  · funext index
    simp only [words, Array.repeat_val, List.getElem_replicate, zero_valid.2]
    split <;> rfl

end Navier.SourceProofs.Arithmetic.PeriodicReference

/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.Buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.Buffer
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.Returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.Returned
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.words' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.words
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.ValidValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.ValidValues
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.input
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.outcome
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.ValidReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.ValidReturn
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.zero_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.zero_valid
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.loop_spec
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicReference.assemble_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicReference.assemble_spec
