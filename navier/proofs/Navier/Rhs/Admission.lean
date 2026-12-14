import Navier.Rhs.Word

/-! Field admission retains cell indices and the first nonfinite refusal. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.rhs
open Navier.SourceProofs.Arithmetic.FiniteDecoding

namespace Navier.SourceProofs.RhsAudit

def FinitePrefix (source derivative : Slice Std.U64) (count : Nat) : Prop :=
  ∀ cell < count, Word.exponent source.val[cell]! < 2047 ∧
    Word.exponent derivative.val[cell]! < 2047

def fieldAt (field : Array binary64.Finite 64#usize) (cell : Fin 64) : binary64.Finite :=
  field.val[cell.val]'(by simp)

def DecodedPrefix (source derivative : Slice Std.U64)
    (decoded_source decoded_derivative : Array binary64.Finite 64#usize) (count : Nat) : Prop :=
  ∀ cell : Fin 64, cell.val < count →
    FiniteDecoded source.val[cell.val]! (fieldAt decoded_source cell) ∧
    FiniteDecoded derivative.val[cell.val]! (fieldAt decoded_derivative cell)

def FieldRefusal (source derivative : Slice Std.U64) (count : Nat) (error : AuditError) : Prop :=
  ∃ cell : Std.Usize, cell.val < count ∧ FinitePrefix source derivative cell.val ∧
    ((Word.exponent source.val[cell.val]! = 2047 ∧ error = .Nonfinite (.Source cell)) ∨
      (Word.exponent source.val[cell.val]! < 2047 ∧
        Word.exponent derivative.val[cell.val]! = 2047 ∧ error = .Nonfinite (.Derivative cell)))

theorem decoded_finite (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) : Word.exponent word < 2047 := by
  simpa only [unsigned_exponent] using valid.1.1.1

theorem decoded_prefix_finite (source derivative : Slice Std.U64)
    (decoded_source decoded_derivative : Array binary64.Finite 64#usize) (count : Nat) (bounded : count ≤ 64)
    (prior : DecodedPrefix source derivative decoded_source decoded_derivative count) :
    FinitePrefix source derivative count := by
  intro cell inside
  exact ⟨decoded_finite _ _ (prior ⟨cell, by omega⟩ inside).1,
    decoded_finite _ _ (prior ⟨cell, by omega⟩ inside).2⟩

theorem decoded_prefix_set (source derivative : Slice Std.U64)
    (decoded_source decoded_derivative : Array binary64.Finite 64#usize) (cell : Std.Usize)
    (left right : binary64.Finite)
    (prior : DecodedPrefix source derivative decoded_source decoded_derivative cell.val)
    (left_valid : FiniteDecoded source.val[cell.val]! left)
    (right_valid : FiniteDecoded derivative.val[cell.val]! right) :
    DecodedPrefix source derivative (decoded_source.set cell left)
      (decoded_derivative.set cell right) (cell.val + 1) := by
  intro index inside
  unfold fieldAt
  by_cases before : index.val < cell.val
  · have left_same := Array.getElem_Nat_set_ne decoded_source cell index.val left (by simp) (by omega)
    have right_same := Array.getElem_Nat_set_ne decoded_derivative cell index.val right (by simp) (by omega)
    change (decoded_source.set cell left).val[index.val] = decoded_source.val[index.val] at left_same
    change (decoded_derivative.set cell right).val[index.val] = decoded_derivative.val[index.val] at right_same
    rw [left_same, right_same]
    exact prior index before
  · have same : cell.val = index.val := by omega
    have left_same := Array.getElem_Nat_set_eq decoded_source cell index.val left (by simp) same
    have right_same := Array.getElem_Nat_set_eq decoded_derivative cell index.val right (by simp) same
    change (decoded_source.set cell left).val[index.val] = left at left_same
    change (decoded_derivative.set cell right).val[index.val] = right at right_same
    rw [left_same, right_same]
    exact ⟨same ▸ left_valid, same ▸ right_valid⟩

theorem finite_spec (word : Std.U64) (component : Component) :
    finite word component ⦃ returned => match returned with
      | .Ok decoded => FiniteDecoded word decoded
      | .Err error => Word.exponent word = 2047 ∧ error = .Nonfinite component ⦄ := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases result <;> simp only [finite, called, bind_tc_ok, spec_ok]
  · exact ⟨specification, trivial⟩
  · exact specification

theorem fields_loop_spec (source derivative : Slice Std.U64) (cells : Std.Usize)
    (source_shape : source.val.length = cells.val)
    (derivative_shape : derivative.val.length = cells.val) (bounded : cells.val ≤ 64)
    (initial_source initial_derivative : Array binary64.Finite 64#usize) :
    fields_loop source derivative cells initial_source initial_derivative 0#usize ⦃ returned =>
      match returned with
      | .Ok (left, right) => DecodedPrefix source derivative left right cells.val
      | .Err error => FieldRefusal source derivative cells.val error ⦄ := by
  unfold fields_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, cell) => cells.val - cell.val)
    (inv := fun (left, right, cell) => cell.val ≤ cells.val ∧
      DecodedPrefix source derivative left right cell.val)
    (post := fun returned => match returned with
      | .Ok (left, right) => DecodedPrefix source derivative left right cells.val
      | .Err error => FieldRefusal source derivative cells.val error)
    (body := fun (left, right, cell) => fields_loop.body source derivative cells left right cell)
    (x := (initial_source, initial_derivative, 0#usize))
  · rintro ⟨left, right, cell⟩ ⟨count, prior⟩
    dsimp only
    by_cases inside : cell.val < cells.val
    · have active : cell < cells := by scalar_tac
      have within : cell.val < 64 := by omega
      obtain ⟨left_word, read_left, left_at⟩ := spec_imp_exists
        (Slice.index_usize_spec source cell (by simpa only [Slice.length, source_shape] using inside))
      have left_digit : left_word = source.val[cell.val]! := by
        simp only [getElem!_pos source.val cell.val (by omega), left_at]
      obtain ⟨left_result, left_call, left_checked⟩ := spec_imp_exists (finite_spec left_word (.Source cell))
      have prior_finite := decoded_prefix_finite source derivative left right cell.val (by omega) prior
      cases left_result with
      | Err error =>
        simp only [fields_loop.body, if_pos active, read_left, bind_tc_ok, left_call,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨cell, inside, prior_finite, Or.inl ⟨left_digit ▸ left_checked.1, left_checked.2⟩⟩
      | Ok decoded_left =>
        obtain ⟨⟨_, back⟩, borrowed, _, back_eq⟩ := spec_imp_exists
          (Array.index_mut_usize_spec left cell (by scalar_tac))
        subst back
        obtain ⟨right_word, read_right, right_at⟩ := spec_imp_exists
          (Slice.index_usize_spec derivative cell (by simpa only [Slice.length, derivative_shape] using inside))
        have right_digit : right_word = derivative.val[cell.val]! := by
          simp only [getElem!_pos derivative.val cell.val (by omega), right_at]
        obtain ⟨right_result, right_call, right_checked⟩ := spec_imp_exists (finite_spec right_word (.Derivative cell))
        cases right_result with
        | Err error =>
          simp! only [fields_loop.body, if_pos active, read_left, bind_tc_ok, left_call,
            core.result.Result.Insts.CoreOpsTry.branch, borrowed, read_right, right_call,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok]
          exact ⟨cell, inside, prior_finite, Or.inr
            ⟨left_digit ▸ decoded_finite _ _ left_checked, right_digit ▸ right_checked.1, right_checked.2⟩⟩
        | Ok decoded_right =>
          obtain ⟨updated, updated_call, updated_eq⟩ := spec_imp_exists
            (Array.update_spec right cell decoded_right (by scalar_tac))
          subst updated
          obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
          have next_count : next.val = cell.val + 1 := by scalar_tac
          simp! only [fields_loop.body, if_pos active, read_left, bind_tc_ok, left_call,
            core.result.Result.Insts.CoreOpsTry.branch, borrowed, read_right, right_call,
            updated_call, advanced, spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [next_count]
          exact decoded_prefix_set source derivative left right cell _ _ prior
            (left_digit ▸ left_checked) (right_digit ▸ right_checked)
    · have finished : ¬cell < cells := by scalar_tac
      have final_count : cell.val = cells.val := by omega
      simp only [fields_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using prior
  · simp [DecodedPrefix]

theorem fields_spec (words : Words) (bounded : words.source.val.length ≤ 64)
    (shape : words.source.val.length = words.derivative.val.length) :
    fields words ⦃ returned => match returned with
      | .Ok (left, right) => DecodedPrefix words.source words.derivative left right words.source.val.length
      | .Err error => FieldRefusal words.source words.derivative words.source.val.length error ⦄ :=
  fields_loop_spec words.source words.derivative (Slice.len words.source) rfl shape.symm bounded _ _

def RateRefusal (word : Std.U64) (component : Component) (error : AuditError) : Prop :=
  (Word.exponent word = 2047 ∧ error = .Nonfinite component) ∨
    (Word.exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
      (Word.exponent word ≠ 0 ∨ Word.fraction word ≠ 0) ∧ error = .Negative component)

theorem rate_spec (word : Std.U64) (component : Component) :
    rate word component ⦃ returned => match returned with
      | .Ok decoded => Word.Decoded word decoded
      | .Err error => RateRefusal word component error ⦄ := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← decoder_shared] at called
  unfold rate
  rw [called, bind_tc_ok]
  cases result with
  | Ok decoded => exact specification
  | Err error =>
    cases error with
    | Nonfinite => exact Or.inl ⟨specification, rfl⟩
    | Negative => exact Or.inr ⟨specification.1, specification.2.1, specification.2.2, rfl⟩

theorem rate_refusal_not_admitted (word : Std.U64) (component : Component) (error : AuditError)
    (refused : RateRefusal word component error) : ¬Word.Admitted word := by
  rintro ⟨finite, sign⟩
  rcases refused with ⟨nonfinite, _⟩ | ⟨_, negative, nonzero, _⟩
  · omega
  · rcases sign with positive | ⟨exponent_zero, fraction_zero⟩
    · exact negative positive
    · rcases nonzero with nonzero | nonzero
      · exact nonzero exponent_zero
      · exact nonzero fraction_zero

theorem field_refusal_not_finite (source derivative : Slice Std.U64) (count : Nat)
    (error : AuditError) (refused : FieldRefusal source derivative count error) :
    ¬FinitePrefix source derivative count := by
  intro valid
  obtain ⟨cell, inside, _, refused⟩ := refused
  have admitted := valid cell.val inside
  rcases refused with ⟨nonfinite, _⟩ | ⟨_, nonfinite, _⟩ <;> omega

structure InputAdmitted (words : Words) : Prop where
  minimum : 3 ≤ words.source.val.length
  maximum : words.source.val.length ≤ 64
  shape : words.source.val.length = words.derivative.val.length
  right : Word.Admitted words.right_rate
  left : Word.Admitted words.left_rate
  fields : FinitePrefix words.source words.derivative words.source.val.length

structure DecodedInput (words : Words) (decoded : Admitted) : Prop where
  minimum : 3 ≤ decoded.cells.val
  maximum : decoded.cells.val ≤ 64
  count : decoded.cells = Slice.len words.source
  shape : words.source.val.length = words.derivative.val.length
  right : Word.Decoded words.right_rate decoded.right
  left : Word.Decoded words.left_rate decoded.left
  fields : DecodedPrefix words.source words.derivative decoded.source decoded.derivative decoded.cells.val

theorem decoded_input_admitted (words : Words) (decoded : Admitted) (valid : DecodedInput words decoded) :
    InputAdmitted words := by
  have count : decoded.cells.val = words.source.val.length := congrArg UScalar.val valid.count
  refine ⟨by simpa only [count] using valid.minimum,
    by simpa only [count] using valid.maximum, valid.shape, valid.right.1, valid.left.1, ?_⟩
  rw [← count]
  exact decoded_prefix_finite _ _ _ _ _ valid.maximum valid.fields

theorem admit_spec (words : Words) :
    admit words ⦃ returned => match returned with
      | .Ok decoded => DecodedInput words decoded
      | .Err _ => ¬InputAdmitted words ⦄ := by
  unfold admit
  dsimp only
  by_cases small : Slice.len words.source < 3#usize
  · simp only [if_pos small, spec_ok]
    intro valid
    have := valid.minimum
    scalar_tac
  rw [if_neg small]
  by_cases large : Slice.len words.source > 64#usize
  · simp only [if_pos large, spec_ok]
    intro valid
    have := valid.maximum
    scalar_tac
  rw [if_neg large]
  by_cases mismatch : (Slice.len words.derivative != Slice.len words.source) = true
  · simp only [if_pos mismatch, spec_ok]
    intro valid
    have := valid.shape
    simp only [bne_iff_ne] at mismatch
    apply mismatch
    apply UScalar.eq_of_val_eq
    exact valid.shape.symm
  rw [if_neg mismatch]
  have minimum : 3 ≤ words.source.val.length := by scalar_tac
  have maximum : words.source.val.length ≤ 64 := by scalar_tac
  have shape : words.source.val.length = words.derivative.val.length := by
    simp only [bne_iff_ne, ne_eq, not_not] at mismatch
    exact (congrArg UScalar.val mismatch).symm
  obtain ⟨right_result, right_call, right_checked⟩ := spec_imp_exists (rate_spec words.right_rate .RightRate)
  rw [right_call, bind_tc_ok]
  cases right_result with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact fun valid => rate_refusal_not_admitted _ _ _ right_checked valid.right
  | Ok right =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨left_result, left_call, left_checked⟩ := spec_imp_exists (rate_spec words.left_rate .LeftRate)
    rw [left_call, bind_tc_ok]
    cases left_result with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok]
      exact fun valid => rate_refusal_not_admitted _ _ _ left_checked valid.left
    | Ok left =>
      simp only [bind_tc_ok]
      obtain ⟨field_result, field_call, field_checked⟩ := spec_imp_exists (fields_spec words maximum shape)
      rw [field_call, bind_tc_ok]
      cases field_result with
      | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact fun valid => field_refusal_not_finite _ _ _ _ field_checked valid.fields
      | Ok fields =>
        rcases fields with ⟨source, derivative⟩
        simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
        exact ⟨minimum, maximum, rfl, shape, right_checked, left_checked, field_checked⟩

theorem admit_admitted (words : Words) (valid : InputAdmitted words) :
    ∃ decoded, admit words = ok (.Ok decoded) ∧ DecodedInput words decoded := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (admit_spec words)
  cases result with
  | Ok decoded => exact ⟨decoded, called, specification⟩
  | Err error => exact False.elim (specification valid)

theorem admit_return (words : Words) (decoded : Admitted)
    (actual : admit words = ok (.Ok decoded)) : DecodedInput words decoded := by
  have specification := admit_spec words
  simpa only [actual, spec_ok] using specification

end Navier.SourceProofs.RhsAudit

/-- info: 'Navier.SourceProofs.RhsAudit.FinitePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.FinitePrefix

/-- info: 'Navier.SourceProofs.RhsAudit.fieldAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.fieldAt

/-- info: 'Navier.SourceProofs.RhsAudit.DecodedPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.DecodedPrefix

/-- info: 'Navier.SourceProofs.RhsAudit.FieldRefusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.FieldRefusal

/-- info: 'Navier.SourceProofs.RhsAudit.decoded_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.decoded_finite

/-- info: 'Navier.SourceProofs.RhsAudit.decoded_prefix_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.decoded_prefix_finite

/-- info: 'Navier.SourceProofs.RhsAudit.decoded_prefix_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.decoded_prefix_set

/-- info: 'Navier.SourceProofs.RhsAudit.finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.finite_spec

/-- info: 'Navier.SourceProofs.RhsAudit.fields_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.fields_loop_spec

/-- info: 'Navier.SourceProofs.RhsAudit.fields_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.fields_spec

/-- info: 'Navier.SourceProofs.RhsAudit.RateRefusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.RateRefusal

/-- info: 'Navier.SourceProofs.RhsAudit.rate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.rate_spec

/-- info: 'Navier.SourceProofs.RhsAudit.rate_refusal_not_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.rate_refusal_not_admitted

/-- info: 'Navier.SourceProofs.RhsAudit.field_refusal_not_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.field_refusal_not_finite

/-- info: 'Navier.SourceProofs.RhsAudit.InputAdmitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.InputAdmitted

/-- info: 'Navier.SourceProofs.RhsAudit.DecodedInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.DecodedInput

/-- info: 'Navier.SourceProofs.RhsAudit.decoded_input_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.decoded_input_admitted

/-- info: 'Navier.SourceProofs.RhsAudit.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.admit_spec

/-- info: 'Navier.SourceProofs.RhsAudit.admit_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.admit_admitted

/-- info: 'Navier.SourceProofs.RhsAudit.admit_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.admit_return
