import Navier.Arithmetic.FiniteMultiplication
import Navier.Arithmetic.FiniteAddition
import Navier.Semantics.TransportFace

/-! Total source-order evaluation with typed first-overflow refusal. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations reference.transport
open Navier.SourceProofs.Arithmetic.FiniteOperand
open Navier.Semantics.BinaryEncoding

namespace Navier.SourceProofs.Arithmetic.TransportFace

abbrev Returned := core.result.Result FaceUpdate FaceOverflow

def stage : FaceOverflow → Navier.Semantics.TransportFace.Stage
  | .RightProduct => .rightProduct
  | .LeftProduct => .leftProduct
  | .Flux => .flux
  | .LeftAccumulator => .leftAccumulator
  | .RightAccumulator => .rightAccumulator

def outcome : Returned → Navier.Semantics.TransportFace.Outcome
  | .Ok update => .success ⟨update.flux.bits.val, update.left.bits.val, update.right.bits.val⟩
  | .Err error => .overflow (stage error)

def ValidReturn : Returned → Prop
  | .Ok update => Valid update.flux ∧ Valid update.left ∧ Valid update.right
  | .Err _ => True

theorem finite_iff (word : Std.U64) : Navier.Semantics.TransportFace.Finite word.val ↔ Word.exponent word < 2047 := by
  have bound : word.val < 2 ^ 64 := word.hBounds
  have quotient : (word.val % 2 ^ 63) / 2 ^ 52 = (word.val / 2 ^ 52) % 2 ^ 11 := by
    have split : (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 := by rw [← pow_add]
    rw [split, Nat.mod_mul_right_div_self]
  unfold Navier.Semantics.TransportFace.Finite Word.exponent
  norm_num only [Format.infinity, Format.maxScale, Format.hidden, Format.fractionBits] at *
  omega

theorem infinite_of_refused (word : Std.U64) (nonfinite : Word.exponent word = 2047)
    (range : word.val % 2 ^ 63 ≤ Format.infinity .binary64) : Navier.Semantics.TransportFace.Infinite word.val := by
  have not_finite : ¬Navier.Semantics.TransportFace.Finite word.val := by rw [finite_iff]; omega
  exact ⟨word.hBounds, by unfold Navier.Semantics.TransportFace.Finite at not_finite; have bound : word.val < 2 ^ 64 := word.hBounds; omega⟩

private theorem readmit_then (word : Std.U64) (error : FaceOverflow)
    (range : word.val % 2 ^ 63 ≤ Format.infinity .binary64)
    (next : FiniteBinary64 → Result Returned) (meaning : Nat → Navier.Semantics.TransportFace.Outcome → Prop)
    (next_spec : ∀ value, Valid value → ∃ returned, next value = ok returned ∧
      ValidReturn returned ∧ meaning value.bits.val (outcome returned)) :
    ∃ returned,
      (do
        let admitted ← FiniteBinary64.from_bits word
        match admitted with
        | none => ok (core.result.Result.Err error : Returned)
        | some value => next value) = ok returned ∧
      ValidReturn returned ∧ Navier.Semantics.TransportFace.Continue (stage error) word.val meaning (outcome returned) := by
  obtain ⟨value, called, classified⟩ := spec_imp_exists (from_bits_spec word)
  cases value with
  | none =>
    exact ⟨.Err error, by simp only [called, bind_tc_ok], trivial,
      Or.inr ⟨infinite_of_refused word classified range, rfl⟩⟩
  | some value =>
    obtain ⟨same, valid⟩ := classified
    obtain ⟨returned, continued, valid_return, meaning_return⟩ := next_spec value valid
    have finite : Navier.Semantics.TransportFace.Finite word.val := by
      apply (finite_iff word).mpr
      have h := valid.1.1.1
      simpa only [FiniteDecoding.unsigned_exponent, same] using h
    exact ⟨returned, by simp only [called, bind_tc_ok, continued], valid_return,
      Or.inl ⟨finite, by simpa only [same] using meaning_return⟩⟩

private theorem multiply_then (left right : FiniteBinary64) (error : FaceOverflow)
    (left_valid : Valid left) (right_valid : Valid right)
    (next : FiniteBinary64 → Result Returned) (meaning : Nat → Navier.Semantics.TransportFace.Outcome → Prop)
    (next_spec : ∀ value, Valid value → ∃ returned, next value = ok returned ∧
      ValidReturn returned ∧ meaning value.bits.val (outcome returned)) :
    ∃ returned,
      (do
        let word ← FiniteBinary64.multiply left right
        let admitted ← FiniteBinary64.from_bits word
        match admitted with
        | none => ok (core.result.Result.Err error : Returned)
        | some value => next value) = ok returned ∧
      ValidReturn returned ∧ Navier.Semantics.TransportFace.Multiply (stage error) left.bits.val right.bits.val meaning (outcome returned) := by
  obtain ⟨word, called, rounded⟩ := FiniteMultiplication.multiply_spec left right left_valid right_valid
  obtain ⟨returned, admitted, valid, meaning_return⟩ :=
    readmit_then word error (Navier.Semantics.FiniteMultiplication.range rounded) next meaning next_spec
  exact ⟨returned, by rw [called, bind_tc_ok, admitted], valid, word.val, rounded, meaning_return⟩

private def combine : Navier.Semantics.FiniteAddition.Operation → FiniteBinary64 → FiniteBinary64 → Result Std.U64
  | .add => FiniteBinary64.add
  | .subtract => FiniteBinary64.subtract

private theorem combine_then (operation : Navier.Semantics.FiniteAddition.Operation) (left right : FiniteBinary64) (error : FaceOverflow)
    (left_valid : Valid left) (right_valid : Valid right)
    (next : FiniteBinary64 → Result Returned) (meaning : Nat → Navier.Semantics.TransportFace.Outcome → Prop)
    (next_spec : ∀ value, Valid value → ∃ returned, next value = ok returned ∧
      ValidReturn returned ∧ meaning value.bits.val (outcome returned)) :
    ∃ returned,
      (do
        let word ← combine operation left right
        let admitted ← FiniteBinary64.from_bits word
        match admitted with
        | none => ok (core.result.Result.Err error : Returned)
        | some value => next value) = ok returned ∧
      ValidReturn returned ∧ Navier.Semantics.TransportFace.Combine operation (stage error) left.bits.val right.bits.val meaning (outcome returned) := by
  obtain ⟨word, called, rounded⟩ : ∃ word, combine operation left right = ok word ∧
      Navier.Semantics.FiniteAddition.Evaluates operation left.bits.val right.bits.val word.val := by
    cases operation
    · exact FiniteAddition.add_spec left right left_valid right_valid
    · exact FiniteAddition.subtract_spec left right left_valid right_valid
  obtain ⟨returned, admitted, valid, meaning_return⟩ :=
    readmit_then word error (Navier.Semantics.FiniteAddition.range rounded) next meaning next_spec
  exact ⟨returned, by rw [called, bind_tc_ok, admitted], valid, word.val, rounded, meaning_return⟩

theorem face_spec (right_rate left_rate left_value right_value left_accumulator right_accumulator : FiniteBinary64)
    (right_rate_valid : Valid right_rate) (left_rate_valid : Valid left_rate)
    (left_value_valid : Valid left_value) (right_value_valid : Valid right_value)
    (left_accumulator_valid : Valid left_accumulator) (right_accumulator_valid : Valid right_accumulator) :
    ∃ returned, face right_rate left_rate left_value right_value left_accumulator right_accumulator = ok returned ∧
      ValidReturn returned ∧ Navier.Semantics.TransportFace.Evaluates
        ⟨right_rate.bits.val, left_rate.bits.val, left_value.bits.val, right_value.bits.val,
          left_accumulator.bits.val, right_accumulator.bits.val⟩ (outcome returned) := by
  unfold face Navier.Semantics.TransportFace.Evaluates
  apply multiply_then right_rate left_value .RightProduct right_rate_valid left_value_valid
  intro right_product right_product_valid
  apply multiply_then left_rate right_value .LeftProduct left_rate_valid right_value_valid
  intro left_product left_product_valid
  apply combine_then .subtract right_product left_product .Flux right_product_valid left_product_valid
  intro flux flux_valid
  apply combine_then .subtract left_accumulator flux .LeftAccumulator left_accumulator_valid flux_valid
  intro left left_valid
  apply combine_then .add right_accumulator flux .RightAccumulator right_accumulator_valid flux_valid
  intro right right_valid
  exact ⟨.Ok ⟨flux, left, right⟩, rfl, ⟨flux_valid, left_valid, right_valid⟩, rfl⟩

theorem face_admitted (right_rate left_rate left_value right_value left_accumulator right_accumulator : Std.U64)
    (right_rate_finite : Word.exponent right_rate < 2047) (left_rate_finite : Word.exponent left_rate < 2047)
    (left_value_finite : Word.exponent left_value < 2047) (right_value_finite : Word.exponent right_value < 2047)
    (left_accumulator_finite : Word.exponent left_accumulator < 2047)
    (right_accumulator_finite : Word.exponent right_accumulator < 2047) :
    ∃ rr lr lv rv l r returned,
      FiniteBinary64.from_bits right_rate = ok (some rr) ∧
      FiniteBinary64.from_bits left_rate = ok (some lr) ∧
      FiniteBinary64.from_bits left_value = ok (some lv) ∧
      FiniteBinary64.from_bits right_value = ok (some rv) ∧
      FiniteBinary64.from_bits left_accumulator = ok (some l) ∧
      FiniteBinary64.from_bits right_accumulator = ok (some r) ∧
      face rr lr lv rv l r = ok returned ∧ ValidReturn returned ∧
      Navier.Semantics.TransportFace.Evaluates
        ⟨right_rate.val, left_rate.val, left_value.val, right_value.val,
          left_accumulator.val, right_accumulator.val⟩ (outcome returned) := by
  obtain ⟨rr, a, rr_word, rr_valid⟩ := admitted right_rate right_rate_finite
  obtain ⟨lr, b, lr_word, lr_valid⟩ := admitted left_rate left_rate_finite
  obtain ⟨lv, c, lv_word, lv_valid⟩ := admitted left_value left_value_finite
  obtain ⟨rv, d, rv_word, rv_valid⟩ := admitted right_value right_value_finite
  obtain ⟨l, e, l_word, l_valid⟩ := admitted left_accumulator left_accumulator_finite
  obtain ⟨r, f, r_word, r_valid⟩ := admitted right_accumulator right_accumulator_finite
  obtain ⟨returned, called, valid, meaning⟩ := face_spec rr lr lv rv l r rr_valid lr_valid lv_valid rv_valid l_valid r_valid
  exact ⟨rr, lr, lv, rv, l, r, returned, a, b, c, d, e, f, called, valid,
    by simpa only [rr_word, lr_word, lv_word, rv_word, l_word, r_word] using meaning⟩

theorem accessors (update : FaceUpdate) :
    FaceUpdate.impl.flux update = ok update.flux ∧ FaceUpdate.impl.left update = ok update.left ∧
      FaceUpdate.impl.right update = ok update.right := ⟨rfl, rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.TransportFace

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.Returned' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.Returned

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.stage' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.stage

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.outcome' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.outcome

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.ValidReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.ValidReturn

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.finite_iff

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.infinite_of_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.infinite_of_refused

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.face_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.face_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.face_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.face_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.TransportFace.accessors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TransportFace.accessors
