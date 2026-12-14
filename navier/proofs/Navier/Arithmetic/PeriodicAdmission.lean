import Navier.Arithmetic.PeriodicReference

/-! Admission and observation preserve the bounded periodic reference invariant. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations reference.transport.periodic
open Navier.SourceProofs.Arithmetic.FiniteOperand
open Navier.SourceProofs.Arithmetic.FiniteDecoding

namespace Navier.SourceProofs.Arithmetic.PeriodicAdmission

open PeriodicReference

structure ValidInput (model : Periodic) : Prop where
  minimum : 3 ≤ model.source.val.length
  maximum : model.source.val.length ≤ 64
  source : ValidValues model.source.val
  right : Valid model.right_rate
  left : Valid model.left_rate
  right_nonnegative : Word.Admitted model.right_rate.bits
  left_nonnegative : Word.Admitted model.left_rate.bits

def Refusal (source : Slice FiniteBinary64) (right left : FiniteBinary64) : InputError → Prop
  | .Dimension actual => actual = Slice.len source ∧ (source.val.length < 3 ∨ 64 < source.val.length)
  | .NegativeRate rate => 3 ≤ source.val.length ∧ source.val.length ≤ 64 ∧ match rate with
    | .Right => ¬Word.Admitted right.bits
    | .Left => Word.Admitted right.bits ∧ ¬Word.Admitted left.bits

theorem nonnegative_iff (operand : FiniteBinary64) (valid : Valid operand) :
    operand.decoded.negative = false ↔ Word.Admitted operand.bits := by
  have finite : Word.exponent operand.bits < 2047 := by simpa only [unsigned_exponent] using valid.1.1.1
  have magnitude := valid.1.2.1
  rw [unsigned_magnitude] at magnitude
  have magnitude_zero : Word.magnitude operand.bits = 0 ↔ Word.exponent operand.bits = 0 ∧ Word.fraction operand.bits = 0 := by
    unfold Word.magnitude
    split_ifs with subnormal
    · simp [subnormal]
    · have positive : 0 < (2 ^ 52 + Word.fraction operand.bits) * 2 ^ (Word.exponent operand.bits - 1) := by positivity
      omega
  have significand_zero : operand.decoded.magnitude.significand.val = 0 ↔
      Word.exponent operand.bits = 0 ∧ Word.fraction operand.bits = 0 := by
    rw [← magnitude_zero, ← magnitude]
    simp
  rw [valid.2]
  simp only [decide_eq_false_iff_not, not_and, ne_eq, not_not, Word.Admitted, finite, true_and]
  tauto

theorem new_spec (source : Slice FiniteBinary64) (right left : FiniteBinary64)
    (source_valid : ValidValues source.val) (right_valid : Valid right) (left_valid : Valid left) :
    Periodic.new source right left ⦃ returned => match returned with
      | .Ok model => model.source = source ∧ model.right_rate = right ∧ model.left_rate = left ∧ ValidInput model
      | .Err error => Refusal source right left error ⦄ := by
  unfold Periodic.new
  by_cases low : (Slice.len source) < 3#usize
  · simp only [if_pos low, spec_ok, Refusal]
    exact ⟨trivial, Or.inl (by scalar_tac)⟩
  · rw [if_neg low]
    by_cases high : (Slice.len source) > 64#usize
    · simp only [if_pos high, spec_ok, Refusal]
      exact ⟨trivial, Or.inr (by scalar_tac)⟩
    · rw [if_neg high]
      have minimum : 3 ≤ source.val.length := by scalar_tac
      have maximum : source.val.length ≤ 64 := by scalar_tac
      simp only [FiniteBinary64.is_negative, binary64.Finite.is_negative, bind_tc_ok]
      by_cases negative_right : right.decoded.negative = true
      · simp only [negative_right, ↓reduceIte, spec_ok, Refusal]
        exact ⟨minimum, maximum, fun admitted => by
          have positive := (nonnegative_iff right right_valid).mpr admitted
          simp_all⟩
      · have positive_right : right.decoded.negative = false := by simp_all
        have right_nonnegative := (nonnegative_iff right right_valid).mp positive_right
        simp only [positive_right, Bool.false_eq_true, ↓reduceIte]
        by_cases negative_left : left.decoded.negative = true
        · simp only [negative_left, ↓reduceIte, spec_ok, Refusal]
          exact ⟨minimum, maximum, right_nonnegative, fun admitted => by
            have positive := (nonnegative_iff left left_valid).mpr admitted
            simp_all⟩
        · have positive_left : left.decoded.negative = false := by simp_all
          have left_nonnegative := (nonnegative_iff left left_valid).mp positive_left
          simp only [positive_left, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact ⟨trivial, trivial, trivial, minimum, maximum, source_valid, right_valid, left_valid, right_nonnegative, left_nonnegative⟩

theorem evaluate_spec (model : Periodic) (valid : ValidInput model) :
    Periodic.evaluate model ⦃ returned => ValidReturn model.source.val.length returned ∧
      Navier.Semantics.PeriodicReference.Evaluates (input model.source model.right_rate model.left_rate) (outcome returned) ⦄ :=
  assemble_spec _ _ _ valid.minimum valid.maximum valid.source valid.right valid.left

theorem admitted_evaluate (source : Slice FiniteBinary64) (right left : FiniteBinary64)
    (source_valid : ValidValues source.val) (right_valid : Valid right) (left_valid : Valid left)
    (model : Periodic) (admitted : Periodic.new source right left = ok (.Ok model)) :
    Periodic.evaluate model ⦃ returned => ValidReturn source.val.length returned ∧
      Navier.Semantics.PeriodicReference.Evaluates (input source right left) (outcome returned) ⦄ := by
  have checked := new_spec source right left source_valid right_valid left_valid
  simp only [admitted, spec_ok] at checked
  obtain ⟨source_eq, right_eq, left_eq, valid⟩ := checked
  simpa only [source_eq, right_eq, left_eq] using evaluate_spec model valid

theorem values_spec (derivative : Derivative) (bounded : derivative.cells.val ≤ 64) :
    Derivative.impl.values derivative ⦃ result => result.val = derivative.values.val.take derivative.cells.val ∧
      result.val.length = derivative.cells.val ⦄ := by
  unfold Derivative.impl.values core.array.Array.index core.ops.index.IndexSlice
  dsimp only
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨result, called, same, count⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := derivative.cells } derivative.values.to_slice (by simpa using bounded))
  rw [called]
  simp only [spec_ok]
  exact ⟨by simpa using same, count⟩

end Navier.SourceProofs.Arithmetic.PeriodicAdmission

/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAdmission.Refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAdmission.Refusal
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAdmission.nonnegative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAdmission.nonnegative_iff
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAdmission.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAdmission.new_spec
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAdmission.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAdmission.evaluate_spec
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAdmission.admitted_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAdmission.admitted_evaluate
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAdmission.values_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAdmission.values_spec
