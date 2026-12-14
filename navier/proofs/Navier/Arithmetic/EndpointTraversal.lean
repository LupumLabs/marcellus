import Navier.Arithmetic.EndpointJump
import Navier.Arithmetic.Duration

/-! Candidate traversal preserves the first refusal and the exact accumulated jump. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open reference.transport.periodic.audit.affine.time.endpoint

namespace Navier.SourceProofs.Arithmetic.EndpointJump

set_option exponentiation.threshold 8192

def FinitePrefix (words : Slice Std.U64) (count : Nat) : Prop :=
  ∀ cell < count, Word.exponent words.val[cell]! < 2047

def Refusal (candidate : Slice Std.U64) (error : EndpointError) : Prop :=
  ∃ cell : Std.Usize, cell.val < candidate.val.length ∧ FinitePrefix candidate cell.val ∧
    Word.exponent candidate.val[cell.val]! = 2047 ∧ error = .Nonfinite .Candidate cell

def Traversed (source derivative candidate : Slice Std.U64) (duration : Std.U64)
    (returned : core.result.Result (reference.Register 66#usize) EndpointError) : Prop :=
  match returned with
  | .Ok numerator => FinitePrefix candidate candidate.val.length ∧
      denote numerator = partialNumerator source derivative candidate duration candidate.val.length ∧
      denote numerator < 2 ^ 4204
  | .Err error => Refusal candidate error

theorem cells_spec (source derivative candidate : Slice Std.U64) (duration : reference.duration.Duration)
    (source_shape : source.val.length = candidate.val.length)
    (derivative_shape : derivative.val.length = candidate.val.length)
    (minimum : 3 ≤ candidate.val.length) (maximum : candidate.val.length ≤ 64)
    (source_valid : FinitePrefix source candidate.val.length)
    (derivative_valid : FinitePrefix derivative candidate.val.length)
    (duration_valid : Duration.Valid duration) :
    jump_cells source derivative candidate duration.decoded ⦃ returned =>
      Traversed source derivative candidate duration.bits returned ⦄ := by
  unfold jump_cells jump_cells_loop
  apply loop.spec_decr_nat
    (measure := fun (_, cell) => candidate.val.length - cell.val)
    (inv := fun (numerator, cell) => cell.val ≤ candidate.val.length ∧
      FinitePrefix candidate cell.val ∧
      denote numerator = partialNumerator source derivative candidate duration.bits cell.val ∧
      ((cell.val = 0 ∧ denote numerator = 0) ∨ denote numerator < cell.val * 2 ^ 4198))
    (post := fun returned => Traversed source derivative candidate duration.bits returned)
    (body := fun (numerator, cell) => jump_cells_loop.body source derivative candidate duration.decoded numerator cell)
    (x := (⟨Array.repeat 66#usize 0#u64⟩, 0#usize))
  · rintro ⟨numerator, cell⟩ ⟨count, prior, arithmetic, bound⟩
    dsimp only
    by_cases inside : cell.val < candidate.val.length
    · have active : cell < Slice.len candidate := by simpa using inside
      obtain ⟨source_word, source_read, source_at⟩ := spec_imp_exists
        (Slice.index_usize_spec source cell (by simpa only [Slice.length, source_shape] using inside))
      have source_digit : source_word = source.val[cell.val]! := by
        simp only [getElem!_pos source.val cell.val (by omega), source_at]
      obtain ⟨source_value, source_call, source_checked⟩ := finite_admitted source_word .Source cell
        (source_digit ▸ source_valid cell.val inside)
      obtain ⟨derivative_word, derivative_read, derivative_at⟩ := spec_imp_exists
        (Slice.index_usize_spec derivative cell (by simpa only [Slice.length, derivative_shape] using inside))
      have derivative_digit : derivative_word = derivative.val[cell.val]! := by
        simp only [getElem!_pos derivative.val cell.val (by omega), derivative_at]
      obtain ⟨derivative_value, derivative_call, derivative_checked⟩ := finite_admitted derivative_word .Derivative cell
        (derivative_digit ▸ derivative_valid cell.val inside)
      obtain ⟨candidate_word, candidate_read, candidate_at⟩ := spec_imp_exists
        (Slice.index_usize_spec candidate cell (by simpa only [Slice.length] using inside))
      have candidate_digit : candidate_word = candidate.val[cell.val]! := by
        simp only [getElem!_pos candidate.val cell.val inside, candidate_at]
      obtain ⟨candidate_result, candidate_call, candidate_checked⟩ := spec_imp_exists
        (finite_spec candidate_word .Candidate cell)
      cases candidate_result with
      | Err error =>
        simp only [jump_cells_loop.body, if_pos active, source_read, source_call, derivative_read,
          derivative_call, candidate_read, candidate_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok, Traversed]
        exact ⟨cell, inside, prior, candidate_digit ▸ candidate_checked.1, candidate_checked.2⟩
      | Ok candidate_value =>
        obtain ⟨term, term_call, term_value, term_bound⟩ := cell_spec source_value derivative_value candidate_value
          duration.decoded (decoded_valid _ _ source_checked) (decoded_valid _ _ derivative_checked)
          (decoded_valid _ _ candidate_checked) duration_valid.2.2
        have value_words : cellValue source_value derivative_value candidate_value duration.decoded =
            wordCellValue source derivative candidate duration.bits cell.val := by
          have duration_magnitude : scaledMagnitude duration.decoded = Word.magnitude duration.bits := duration_valid.2.1
          simp only [cellValue, decoded_signed _ _ source_checked, decoded_signed _ _ derivative_checked,
            decoded_signed _ _ candidate_checked, duration_magnitude, source_digit, derivative_digit,
            candidate_digit, wordCellValue]
        have current_bound : denote numerator ≤ cell.val * 2 ^ 4198 := by
          rcases bound with ⟨zero, empty⟩ | bound
          · simp only [zero, empty, zero_mul, Nat.le_refl]
          · exact Nat.le_of_lt bound
        have next_bound : denote numerator + denote term < (cell.val + 1) * 2 ^ 4198 := by
          calc
            _ < cell.val * 2 ^ 4198 + 2 ^ 4198 := Nat.add_lt_add_of_le_of_lt current_bound term_bound
            _ = _ := by ring
        have fits : denote numerator + denote term < radix ^ 66 :=
          (next_bound.trans_le (Nat.mul_le_mul_right _ (by omega : cell.val + 1 ≤ 64))).trans field_capacity
        obtain ⟨⟨status, updated⟩, added, success, updated_value⟩ := spec_imp_exists (add_exact numerator term fits)
        dsimp only at success updated_value
        subst status
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = cell.val + 1 := by scalar_tac
        simp! only [jump_cells_loop.body, if_pos active, source_read, source_call, derivative_read,
          derivative_call, candidate_read, candidate_call, term_call, added, advanced, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
        refine ⟨⟨by omega, ?_, ?_, Or.inr ?_⟩, by omega⟩
        · intro index before
          by_cases previous : index < cell.val
          · exact prior index previous
          · have same : index = cell.val := by omega
            subst index
            simpa only [unsigned_exponent, candidate_digit] using candidate_checked.1.1.1
        · rw [updated_value, arithmetic, next_count]
          simp only [partialNumerator, Finset.sum_range_succ, term_value, value_words]
        · rw [updated_value, next_count]
          exact next_bound
    · have finished : ¬cell < Slice.len candidate := by simpa using inside
      have final_count : cell.val = candidate.val.length := by omega
      simp only [jump_cells_loop.body, if_neg finished, spec_ok, Traversed]
      refine ⟨by simpa only [final_count] using prior, by simpa only [final_count] using arithmetic, ?_⟩
      have strict : denote numerator < cell.val * 2 ^ 4198 := by
        rcases bound with ⟨zero, _⟩ | bound
        · omega
        · exact bound
      calc
        _ < cell.val * 2 ^ 4198 := strict
        _ ≤ 64 * 2 ^ 4198 := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ 4204 := by change 2 ^ 6 * 2 ^ 4198 = _; rw [← pow_add]
  · have zero := Tolerance.value_repeat_zero (N := 66#usize) 66 (by decide)
    refine ⟨Nat.zero_le _, by simp [FinitePrefix], ?_, Or.inl ⟨rfl, zero⟩⟩
    change value (Array.repeat 66#usize 0#u64).val 66 = partialNumerator source derivative candidate duration.bits 0
    simpa only [partialNumerator, Finset.range_zero, Finset.sum_empty] using zero

end Navier.SourceProofs.Arithmetic.EndpointJump

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.FinitePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.FinitePrefix

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.Refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.Refusal

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.Traversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.Traversed

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.cells_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.cells_spec
