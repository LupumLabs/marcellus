import Navier.EndpointCallerSource.Funs
import Navier.Arithmetic.OwnedEndpoint
import Navier.Adapter

/-! Native source admission and candidate capture retain exact stored words. -/

open Aeneas Aeneas.Std Result WP NavierEndpointCallerSource
open Navier.SourceProofs.Arithmetic
open reference.operations

namespace Navier.SourceProofs.EndpointCapture

private instance : Inhabited FiniteBinary64 := ⟨FiniteBinary64.ZERO⟩

theorem decoder_shared : FiniteBinary64.from_bits =
    NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits := rfl

theorem admission_shared : reference.transport.periodic.Periodic.new =
    NavierArithmeticSource.reference.transport.periodic.Periodic.new := rfl

theorem duration_shared : reference.duration.Duration.from_bits =
    NavierArithmeticSource.reference.duration.Duration.from_bits := rfl

theorem assessment_shared : reference.transport.periodic.Periodic.assess_endpoint =
    NavierArithmeticSource.reference.transport.periodic.Periodic.assess_endpoint := rfl

theorem finite_spec (value : F64) :
    periodic.endpoint.finite value ⦃ returned =>
      match returned with
      | .Ok operand => operand.bits = value.bits ∧ FiniteOperand.Valid operand
      | .Err error => error = .Nonfinite ∧ Word.exponent value.bits = 2047 ⦄ := by
  obtain ⟨operand, called, classified⟩ := spec_imp_exists (FiniteOperand.from_bits_spec value.bits)
  rw [← decoder_shared] at called
  unfold periodic.endpoint.finite
  simp only [core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, bind_tc_ok, called]
  cases operand with
  | some operand => exact classified
  | none => exact ⟨rfl, classified⟩

def SourceCopied (source : Slice F64) (output : Array FiniteBinary64 64#usize) (count : Nat) : Prop :=
  ∀ index < count, output.val[index]!.bits = source.val[index]!.bits ∧ FiniteOperand.Valid output.val[index]!

private theorem source_set (source : Slice F64) (output : Array FiniteBinary64 64#usize)
    (cell : Std.Usize) (word : FiniteBinary64) (inside : cell.val < 64)
    (copied : SourceCopied source output cell.val)
    (bits : word.bits = source.val[cell.val]!.bits) (valid : FiniteOperand.Valid word) :
    SourceCopied source (output.set cell word) (cell.val + 1) := by
  intro index before
  by_cases prior : index < cell.val
  · have same := Array.getElem!_Nat_set_ne output cell index word (by omega)
    simp only [Array.getElem!_Nat_eq] at same
    rw [same]
    exact copied index prior
  · have same : index = cell.val := by omega
    subst index
    have stored := Array.getElem!_Nat_set_eq output cell cell.val word ⟨rfl, by simpa using inside⟩
    simp only [Array.getElem!_Nat_eq] at stored
    rw [stored]
    exact ⟨bits, valid⟩

private abbrev CaptureState := Array FiniteBinary64 64#usize × Array Std.U64 64#usize × Std.Usize

def Captured (source candidate : Slice F64)
    (result : core.result.Result (Array FiniteBinary64 64#usize × Array Std.U64 64#usize) NumericalError) : Prop :=
  match result with
  | .Ok pair => SourceCopied source pair.1 source.val.length ∧ Adapter.Copied candidate pair.2 source.val.length
  | .Err error => error = .Nonfinite

theorem capture_spec (source candidate : Slice F64)
    (shape : candidate.val.length = source.val.length) (bounded : source.val.length ≤ 64) :
    periodic.endpoint.capture source candidate ⦃ returned => Captured source candidate returned ⦄ := by
  unfold periodic.endpoint.capture periodic.endpoint.capture_loop
  apply loop.spec_decr_nat
    (measure := fun (state : CaptureState) => source.val.length - state.2.2.val)
    (inv := fun (state : CaptureState) => state.2.2.val ≤ source.val.length ∧
      SourceCopied source state.1 state.2.2.val ∧ Adapter.Copied candidate state.2.1 state.2.2.val)
    (post := Captured source candidate)
    (body := fun (state : CaptureState) => periodic.endpoint.capture_loop.body source candidate state.1 state.2.1 state.2.2)
    (x := (Array.repeat 64#usize FiniteBinary64.ZERO, Array.repeat 64#usize 0#u64, 0#usize))
  · rintro ⟨left, right, cell⟩ ⟨count, left_prior, right_prior⟩
    dsimp only at count left_prior right_prior
    by_cases inside : cell.val < source.val.length
    · have active : cell < Slice.len source := by scalar_tac
      obtain ⟨value, read, value_at⟩ := spec_imp_exists (Slice.index_usize_spec source cell inside)
      obtain ⟨admitted, checked, valid⟩ := spec_imp_exists (finite_spec value)
      cases admitted with
      | Err error =>
          simp! only [periodic.endpoint.capture_loop.body, if_pos active, read, checked, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, spec_ok, Captured]
          exact valid.1
      | Ok word =>
          obtain ⟨left_next, left_call, left_eq⟩ := spec_imp_exists
            (Array.update_spec left cell word (by scalar_tac))
          obtain ⟨candidate_value, candidate_read, candidate_at⟩ := spec_imp_exists
            (Slice.index_usize_spec candidate cell (by simpa [shape] using inside))
          obtain ⟨right_next, right_call, right_eq⟩ := spec_imp_exists
            (Array.update_spec right cell candidate_value.bits (by scalar_tac))
          subst left_next right_next
          obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
          have next_count : next.val = cell.val + 1 := by scalar_tac
          simp! only [periodic.endpoint.capture_loop.body, if_pos active, read, checked, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch, left_call, candidate_read,
            core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, right_call, advanced, spec_ok]
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · rw [next_count]
            apply source_set source left cell word (by omega) left_prior
            · simpa only [value_at, getElem!_pos source.val cell.val inside] using valid.1
            · exact valid.2
          · rw [next_count]
            have digit : candidate_value = candidate.val[cell.val]! := by
              simpa only [getElem!_pos candidate.val cell.val (by omega)] using candidate_at
            rw [digit]
            exact Adapter.copied_set candidate right cell (by omega) right_prior
    · have finished : ¬cell < Slice.len source := by scalar_tac
      have final_count : cell.val = source.val.length := by omega
      simp only [periodic.endpoint.capture_loop.body, if_neg finished, spec_ok, Captured]
      simpa only [final_count] using And.intro left_prior right_prior
  · simp [SourceCopied, Adapter.Copied]

theorem source_prefix (source : Slice F64) (output : Array FiniteBinary64 64#usize) (cells : Std.Usize)
    (shape : source.val.length = cells.val) (bounded : cells.val ≤ 64)
    (copied : SourceCopied source output cells.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice FiniteBinary64))
      output ⟨cells⟩ ⦃ field => PeriodicCapture.bits field = Adapter.words source ∧
        PeriodicReference.ValidValues field.val ⦄ := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨field, actual, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨cells⟩ output.to_slice (by simpa using bounded))
  have field_length : field.val.length = cells.val := length
  rw [actual]
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    apply List.ext_getElem
    · simp only [PeriodicCapture.bits, Adapter.words, List.length_map]
      simpa [shape] using length
    · intro index left right
      have inside : index < cells.val := by simpa [PeriodicCapture.bits, length] using left
      have digit := (copied index inside).1
      simp only [PeriodicCapture.bits, Adapter.words, List.getElem_map, values, Array.to_slice,
        List.slice, Nat.sub_zero, List.drop_zero, List.getElem_take]
      simpa only [getElem!_pos output.val index (by simp; omega),
        getElem!_pos source.val index (by omega)] using digit
  · intro index inside
    have valid := (copied index (by simpa [field_length] using inside)).2
    simpa only [values, Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero, List.getElem_take,
      getElem!_pos output.val index (by simp; omega)] using valid

end Navier.SourceProofs.EndpointCapture

/-- info: 'Navier.SourceProofs.EndpointCapture.decoder_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.decoder_shared
/-- info: 'Navier.SourceProofs.EndpointCapture.admission_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.admission_shared
/-- info: 'Navier.SourceProofs.EndpointCapture.duration_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.duration_shared
/-- info: 'Navier.SourceProofs.EndpointCapture.assessment_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.assessment_shared
/-- info: 'Navier.SourceProofs.EndpointCapture.finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.finite_spec
/-- info: 'Navier.SourceProofs.EndpointCapture.SourceCopied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.SourceCopied
/-- info: 'Navier.SourceProofs.EndpointCapture.Captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.Captured
/-- info: 'Navier.SourceProofs.EndpointCapture.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.capture_spec
/-- info: 'Navier.SourceProofs.EndpointCapture.source_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.EndpointCapture.source_prefix
