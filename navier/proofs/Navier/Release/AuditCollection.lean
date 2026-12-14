import Navier.Release.AuditDifference
import Navier.Cells
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Ordered field collection retains support differences and the complete off-support sum. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Cells (PrefixAdmitted)
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def Rejects (word : Std.U64) (component : Component) (error : AuditError) : Prop :=
  (Word.exponent word = 2047 ∧ error = .Nonfinite component) ∨
  (Word.exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
    (Word.exponent word ≠ 0 ∨ Word.fraction word ≠ 0) ∧ error = .Negative component)

theorem admit_spec (word : Std.U64) (component : Component) :
    admit word component ⦃ returned =>
      match returned with
      | .Ok decoded => Word.Decoded word decoded
      | .Err error => Rejects word component error ⦄ := by
  obtain ⟨returned, called, classification⟩ := spec_imp_exists (Word.from_bits_spec word)
  unfold admit
  rw [decoder_shared, called, bind_tc_ok]
  cases returned with
  | Ok decoded => exact classification
  | Err error =>
    cases error with
    | Nonfinite => exact Or.inl ⟨classification, rfl⟩
    | Negative => exact Or.inr ⟨classification.1, classification.2.1, classification.2.2, rfl⟩

theorem admit_admitted (word : Std.U64) (component : Component) (valid : Word.Admitted word) :
    ∃ decoded, binary64.Nonnegative.from_bits word = ok (.Ok decoded) ∧
      admit word component = ok (.Ok decoded) := by
  obtain ⟨returned, called, decoded, same, _⟩ := spec_imp_exists (Word.from_bits_admitted word valid)
  rw [same] at called
  have actual : binary64.Nonnegative.from_bits word = ok (.Ok decoded) := by
    simpa only [decoder_shared] using called
  exact ⟨decoded, actual, by simp only [admit, actual, bind_tc_ok]⟩

theorem admit_refused (word : Std.U64) (component : Component) (invalid : ¬Word.Admitted word) :
    ∃ error, admit word component = ok (.Err error) ∧ Rejects word component error := by
  obtain ⟨returned, called, classification⟩ := spec_imp_exists (admit_spec word component)
  cases returned with
  | Ok decoded => exact False.elim (invalid classification.1)
  | Err error => exact ⟨error, called, classification⟩

theorem rejection_not_admitted (word : Std.U64) (component : Component) (error : AuditError)
    (rejected : Rejects word component error) : ¬Word.Admitted word := by
  rcases rejected with ⟨nonfinite, _⟩ | ⟨finite, negative, nonzero, _⟩
  · simp [Word.Admitted, nonfinite]
  · simp only [Word.Admitted]
    tauto

theorem rejection_not_capacity (word : Std.U64) (component : Component) (error : AuditError)
    (rejected : Rejects word component error) : error ≠ .Capacity := by
  rcases rejected with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro impossible <;> cases impossible

def cellDifference (source candidate : Slice Std.U64) (cell : Nat) : Int :=
  (Word.magnitude candidate.val[cell]! : Int) - Word.magnitude source.val[cell]!

def offPrefix (source candidate : Slice Std.U64) (left right : Std.Usize) (count : Nat) : Nat :=
  ∑ cell ∈ Finset.range count,
    if cell = left.val ∨ cell = right.val then 0 else (cellDifference source candidate cell).natAbs

theorem offPrefix_zero (source candidate : Slice Std.U64) (left right : Std.Usize) :
    offPrefix source candidate left right 0 = 0 := by simp [offPrefix]

theorem offPrefix_succ (source candidate : Slice Std.U64) (left right : Std.Usize) (count : Nat) :
    offPrefix source candidate left right (count + 1) = offPrefix source candidate left right count +
      if count = left.val ∨ count = right.val then 0 else (cellDifference source candidate count).natAbs := by
  exact Finset.sum_range_succ _ _

theorem cell_difference_bound (source candidate : Slice Std.U64) (cell : Nat)
    (valid : Word.Admitted source.val[cell]! ∧ Word.Admitted candidate.val[cell]!) :
    (cellDifference source candidate cell).natAbs ≤ 2 ^ 2098 := by
  have source_bound := Word.magnitude_bound source.val[cell]! valid.1.1
  have candidate_bound := Word.magnitude_bound candidate.val[cell]! valid.2.1
  unfold cellDifference
  by_cases ordered : Word.magnitude source.val[cell]! ≤ Word.magnitude candidate.val[cell]!
  · rw [Int.natAbs_natCast_sub_natCast_of_ge ordered]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega

theorem offPrefix_bound (source candidate : Slice Std.U64) (left right : Std.Usize) (count : Nat)
    (valid : PrefixAdmitted source candidate count) :
    offPrefix source candidate left right count ≤ count * 2 ^ 2098 := by
  unfold offPrefix
  calc
    _ ≤ ∑ _cell ∈ Finset.range count, 2 ^ 2098 := by
      apply Finset.sum_le_sum
      intro cell inside
      split_ifs
      · exact Nat.zero_le _
      · exact cell_difference_bound source candidate cell (valid cell (Finset.mem_range.mp inside))
    _ = _ := by simp

theorem collection_capacity (source candidate : Slice Std.U64) (left right : Std.Usize) (count : Nat)
    (valid : PrefixAdmitted source candidate count) (bounded : count ≤ 64) :
    offPrefix source candidate left right count < radix ^ 33 := by
  calc
    _ ≤ count * 2 ^ 2098 := offPrefix_bound source candidate left right count valid
    _ ≤ 64 * 2 ^ 2098 := Nat.mul_le_mul_right _ bounded
    _ = 2 ^ 2104 := by rw [show (64 : Nat) = 2 ^ 6 from rfl, ← pow_add]
    _ < radix ^ 33 := by
      change 2 ^ 2104 < (2 ^ 64) ^ 33
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

def FirstRefusal (source candidate : Slice Std.U64) (error : AuditError) : Prop :=
  ∃ cell : Std.Usize, cell.val < source.val.length ∧ PrefixAdmitted source candidate cell.val ∧
    (Rejects source.val[cell.val]! (.Source cell) error ∨
      (Word.Admitted source.val[cell.val]! ∧ Rejects candidate.val[cell.val]! (.Candidate cell) error))

def Collected (source candidate : Slice Std.U64) (left right : Std.Usize)
    (returned : core.result.Result Workspace AuditError) : Prop :=
  match returned with
  | .Ok workspace =>
    PrefixAdmitted source candidate source.val.length ∧
    denote workspace.off_support = offPrefix source candidate left right source.val.length ∧
    DifferenceDenotes (Word.magnitude source.val[left.val]!) (Word.magnitude candidate.val[left.val]!) workspace.left ∧
    DifferenceDenotes (Word.magnitude source.val[right.val]!) (Word.magnitude candidate.val[right.val]!) workspace.right
  | .Err error => FirstRefusal source candidate error

theorem collect_spec (source candidate : Slice Std.U64) (left right : Std.Usize)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64)
    (left_inside : left.val < source.val.length) (right_inside : right.val < source.val.length)
    (distinct : left ≠ right) :
    collect source candidate left right ⦃ returned => Collected source candidate left right returned ⦄ := by
  unfold collect collect_loop
  dsimp only
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, cell) => source.val.length - cell.val)
    (inv := fun (sum, left_delta, right_delta, cell) => cell.val ≤ source.val.length ∧
      PrefixAdmitted source candidate cell.val ∧
      denote sum = offPrefix source candidate left right cell.val ∧
      (left.val < cell.val → DifferenceDenotes (Word.magnitude source.val[left.val]!)
        (Word.magnitude candidate.val[left.val]!) left_delta) ∧
      (right.val < cell.val → DifferenceDenotes (Word.magnitude source.val[right.val]!)
        (Word.magnitude candidate.val[right.val]!) right_delta))
    (post := Collected source candidate left right)
    (body := fun (sum, left_delta, right_delta, cell) =>
      collect_loop.body source candidate left right sum left_delta right_delta cell)
    (x := (⟨Array.repeat 33#usize 0#u64⟩,
      .Increase ⟨Array.repeat 33#usize 0#u64⟩, .Increase ⟨Array.repeat 33#usize 0#u64⟩, 0#usize))
  · rintro ⟨sum, left_delta, right_delta, cell⟩ ⟨count, prior, sum_value, left_prior, right_prior⟩
    dsimp only
    by_cases inside : cell.val < source.val.length
    · have condition : cell < Slice.len source := by simpa using inside
      obtain ⟨source_word, read_source, source_at⟩ := spec_imp_exists
        (Slice.index_usize_spec source cell (by simpa using inside))
      have source_digit : source.val[cell.val]! = source_word := by
        simpa [getElem!_pos source.val cell.val inside] using source_at.symm
      by_cases source_valid : Word.Admitted source_word
      · obtain ⟨source_decoded, source_decoded_call, source_admitted⟩ :=
          admit_admitted source_word (.Source cell) source_valid
        obtain ⟨candidate_word, read_candidate, candidate_at⟩ := spec_imp_exists
          (Slice.index_usize_spec candidate cell (by simpa only [← shape] using inside))
        have candidate_inside : cell.val < candidate.val.length := by omega
        have candidate_digit : candidate.val[cell.val]! = candidate_word := by
          simpa [getElem!_pos candidate.val cell.val candidate_inside] using candidate_at.symm
        by_cases candidate_valid : Word.Admitted candidate_word
        · obtain ⟨candidate_decoded, candidate_decoded_call, candidate_admitted⟩ :=
            admit_admitted candidate_word (.Candidate cell) candidate_valid
          obtain ⟨delta, difference_call, delta_value⟩ := spec_imp_exists
            (difference_spec source_word candidate_word source_decoded candidate_decoded
              source_decoded_call candidate_decoded_call)
          obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
          have next_count : next.val = cell.val + 1 := by scalar_tac
          have valid_next : PrefixAdmitted source candidate next.val := by
            intro j hj
            by_cases before : j < cell.val
            · exact prior j before
            · have same : j = cell.val := by omega
              simpa only [same, source_digit, candidate_digit] using And.intro source_valid candidate_valid
          have delta_signed : signedValue delta = cellDifference source candidate cell.val := by
            simpa only [cellDifference, source_digit, candidate_digit] using
              difference_signed _ _ delta delta_value
          by_cases at_left : cell = left
          · have cell_index : cell.val = left.val := by scalar_tac
            have body_eq : collect_loop.body source candidate left right sum left_delta right_delta cell =
                ok (.cont (sum, delta, right_delta, next)) := by
              simp! only [collect_loop.body, if_pos condition, read_source, source_admitted,
                read_candidate, candidate_admitted, difference_call, if_pos at_left, advanced,
                bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
            rw [body_eq]
            simp only [spec_ok]
            refine ⟨⟨by omega, valid_next, ?_, ?_, ?_⟩, by omega⟩
            · rw [next_count, offPrefix_succ, if_pos (Or.inl cell_index), Nat.add_zero]
              exact sum_value
            · intro _
              simpa only [← cell_index, source_digit, candidate_digit] using delta_value
            · intro visited
              have different : cell.val ≠ right.val := by scalar_tac
              exact right_prior (by omega)
          · by_cases at_right : cell = right
            · have cell_index : cell.val = right.val := by scalar_tac
              have body_eq : collect_loop.body source candidate left right sum left_delta right_delta cell =
                  ok (.cont (sum, left_delta, delta, next)) := by
                simp! only [collect_loop.body, if_pos condition, read_source, source_admitted,
                  read_candidate, candidate_admitted, difference_call, if_neg at_left, if_pos at_right,
                  advanced, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              rw [body_eq]
              simp only [spec_ok]
              refine ⟨⟨by omega, valid_next, ?_, ?_, ?_⟩, by omega⟩
              · rw [next_count, offPrefix_succ, if_pos (Or.inr cell_index), Nat.add_zero]
                exact sum_value
              · intro visited
                have different : cell.val ≠ left.val := by scalar_tac
                exact left_prior (by omega)
              · intro _
                simpa only [← cell_index, source_digit, candidate_digit] using delta_value
            · have off_support : ¬(cell.val = left.val ∨ cell.val = right.val) := by scalar_tac
              obtain ⟨amount, magnitude_call, amount_value⟩ := spec_imp_exists (difference_magnitude delta)
              have next_sum : denote sum + denote amount = offPrefix source candidate left right next.val := by
                rw [next_count, offPrefix_succ, if_neg off_support, sum_value, amount_value, delta_signed]
              have fits : denote sum + denote amount < radix ^ (33#usize).val := by
                rw [next_sum]
                exact collection_capacity source candidate left right next.val valid_next (by omega)
              obtain ⟨⟨status, sum_next⟩, added, status_value, arithmetic⟩ := spec_imp_exists (add_exact sum amount fits)
              dsimp only at status_value arithmetic
              subst status
              have body_eq : collect_loop.body source candidate left right sum left_delta right_delta cell =
                  ok (.cont (sum_next, left_delta, right_delta, next)) := by
                simp! only [collect_loop.body, if_pos condition, read_source, source_admitted,
                  read_candidate, candidate_admitted, difference_call, if_neg at_left, if_neg at_right,
                  magnitude_call, added, advanced, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
              rw [body_eq]
              simp only [spec_ok]
              refine ⟨⟨by omega, valid_next, arithmetic.trans next_sum, ?_, ?_⟩, by omega⟩
              · intro visited
                exact left_prior (by omega)
              · intro visited
                exact right_prior (by omega)
        · obtain ⟨error, refused, rejected⟩ := admit_refused candidate_word (.Candidate cell) candidate_valid
          have body_eq : collect_loop.body source candidate left right sum left_delta right_delta cell =
              ok (.done (.Err error)) := by
            simp! only [collect_loop.body, if_pos condition, read_source, source_admitted,
              read_candidate, refused, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame, core.convert.FromSame.from]
          rw [body_eq]
          simp only [spec_ok, Collected]
          exact ⟨cell, inside, prior, Or.inr ⟨by simpa only [source_digit] using source_valid,
            by simpa only [candidate_digit] using rejected⟩⟩
      · obtain ⟨error, refused, rejected⟩ := admit_refused source_word (.Source cell) source_valid
        have body_eq : collect_loop.body source candidate left right sum left_delta right_delta cell =
            ok (.done (.Err error)) := by
          simp! only [collect_loop.body, if_pos condition, read_source, refused, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, core.convert.FromSame.from]
        rw [body_eq]
        simp only [spec_ok, Collected]
        exact ⟨cell, inside, prior, Or.inl (by simpa only [source_digit] using rejected)⟩
    · have finished : ¬cell < Slice.len source := by simpa using inside
      have final_count : cell.val = source.val.length := by omega
      simp only [collect_loop.body, if_neg finished, spec_ok, Collected]
      exact ⟨by simpa only [final_count] using prior, by simpa only [final_count] using sum_value,
        left_prior (by omega), right_prior (by omega)⟩
  · have zero : denote (⟨Array.repeat 33#usize 0#u64⟩ : reference.Register 33#usize) = 0 :=
      Tolerance.value_repeat_zero 33 (by decide)
    simp [PrefixAdmitted, offPrefix_zero, zero]

theorem collect_admitted (source candidate : Slice Std.U64) (left right : Std.Usize)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64)
    (left_inside : left.val < source.val.length) (right_inside : right.val < source.val.length)
    (distinct : left ≠ right) (valid : PrefixAdmitted source candidate source.val.length) :
    ∃ workspace, collect source candidate left right = ok (.Ok workspace) ∧
      Collected source candidate left right (.Ok workspace) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists
    (collect_spec source candidate left right shape bounded left_inside right_inside distinct)
  cases returned with
  | Ok workspace => exact ⟨workspace, called, checked⟩
  | Err error =>
    obtain ⟨cell, inside, _, rejected⟩ := checked
    obtain ⟨source_valid, candidate_valid⟩ := valid cell.val inside
    rcases rejected with source_rejected | ⟨_, candidate_rejected⟩
    · exact False.elim (rejection_not_admitted _ _ _ source_rejected source_valid)
    · exact False.elim (rejection_not_admitted _ _ _ candidate_rejected candidate_valid)

theorem collect_no_capacity (source candidate : Slice Std.U64) (left right : Std.Usize)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64)
    (left_inside : left.val < source.val.length) (right_inside : right.val < source.val.length)
    (distinct : left ≠ right) :
    collect source candidate left right ⦃ returned => returned ≠ .Err .Capacity ⦄ := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists
    (collect_spec source candidate left right shape bounded left_inside right_inside distinct)
  rw [called]
  simp only [spec_ok]
  cases returned with
  | Ok workspace => intro impossible; cases impossible
  | Err error =>
    obtain ⟨cell, _, _, rejected⟩ := checked
    have not_capacity : error ≠ .Capacity := by
      rcases rejected with source_rejected | ⟨_, candidate_rejected⟩
      · exact rejection_not_capacity _ _ _ source_rejected
      · exact rejection_not_capacity _ _ _ candidate_rejected
    intro impossible
    cases impossible
    exact not_capacity rfl

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.Rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.Rejects
/-- info: 'Navier.SourceProofs.ReleaseAudit.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.admit_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.admit_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.admit_admitted
/-- info: 'Navier.SourceProofs.ReleaseAudit.admit_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.admit_refused
/-- info: 'Navier.SourceProofs.ReleaseAudit.rejection_not_admitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.rejection_not_admitted
/-- info: 'Navier.SourceProofs.ReleaseAudit.rejection_not_capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.rejection_not_capacity
/-- info: 'Navier.SourceProofs.ReleaseAudit.cellDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.cellDifference
/-- info: 'Navier.SourceProofs.ReleaseAudit.offPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.offPrefix
/-- info: 'Navier.SourceProofs.ReleaseAudit.offPrefix_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.offPrefix_zero
/-- info: 'Navier.SourceProofs.ReleaseAudit.offPrefix_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.offPrefix_succ
/-- info: 'Navier.SourceProofs.ReleaseAudit.cell_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.cell_difference_bound
/-- info: 'Navier.SourceProofs.ReleaseAudit.offPrefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.offPrefix_bound
/-- info: 'Navier.SourceProofs.ReleaseAudit.collection_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.collection_capacity
/-- info: 'Navier.SourceProofs.ReleaseAudit.FirstRefusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.FirstRefusal
/-- info: 'Navier.SourceProofs.ReleaseAudit.Collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.Collected
/-- info: 'Navier.SourceProofs.ReleaseAudit.collect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.collect_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.collect_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.collect_admitted
/-- info: 'Navier.SourceProofs.ReleaseAudit.collect_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.collect_no_capacity
