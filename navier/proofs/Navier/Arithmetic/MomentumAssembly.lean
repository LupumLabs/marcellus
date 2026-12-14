import Navier.Arithmetic.TripleRow
import Mathlib.Algebra.BigOperators.Fin

/-!
The actual raw-word momentum helper emits the seventeen signed triples whose
exact rational sum is the timestep-scaled periodic momentum polynomial. Native
floating capture and installed row acceptance remain separate boundaries.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource Finset
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.TripleAdmission
open Navier.SourceProofs.Arithmetic.TripleRow
open reference.momentum reference.triple

namespace Navier.SourceProofs.Arithmetic.MomentumAssembly

set_option exponentiation.threshold 8192
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

private def arrayWord (words : Array Std.U64 3#usize) (axis : Fin 3) : Std.U64 :=
  words.val[axis.val]'(by rw [words.property]; exact axis.isLt)

def rateWord (words : MomentumWords) (axis : Fin 3) : Std.U64 :=
  arrayWord words.rates axis

def aheadWord (words : MomentumWords) (axis : Fin 3) : Std.U64 :=
  arrayWord words.ahead axis

def backWord (words : MomentumWords) (axis : Fin 3) : Std.U64 :=
  arrayWord words.back axis

def tripleTerm (subtract : Bool) (first second third : Std.U64) : Term :=
  ⟨Array.make 3#usize [first, second, third], subtract⟩

/-- A bounded view of the exact source slots, retaining each stored word. -/
def sourceTerms (words : MomentumWords) : Array Term 17#usize :=
  Array.make 17#usize [
    tripleTerm false ONE ONE words.velocity,
    tripleTerm true ONE ONE words.source,
    tripleTerm true words.timestep (rateWord words 0) (aheadWord words 0),
    tripleTerm false words.timestep (rateWord words 0) words.velocity,
    tripleTerm true words.timestep (rateWord words 0) (backWord words 0),
    tripleTerm false words.timestep (rateWord words 0) words.velocity,
    tripleTerm true words.timestep (rateWord words 1) (aheadWord words 1),
    tripleTerm false words.timestep (rateWord words 1) words.velocity,
    tripleTerm true words.timestep (rateWord words 1) (backWord words 1),
    tripleTerm false words.timestep (rateWord words 1) words.velocity,
    tripleTerm true words.timestep (rateWord words 2) (aheadWord words 2),
    tripleTerm false words.timestep (rateWord words 2) words.velocity,
    tripleTerm true words.timestep (rateWord words 2) (backWord words 2),
    tripleTerm false words.timestep (rateWord words 2) words.velocity,
    tripleTerm false words.timestep words.inverse_spacing words.pressure_head,
    tripleTerm true words.timestep words.inverse_spacing words.pressure_tail,
    tripleTerm true words.timestep ONE words.force]

def termSlice (words : MomentumWords) : Slice Term := (sourceTerms words).to_slice

private theorem array_word_index (words : Array Std.U64 3#usize) (index : Std.Usize)
    (inside : index.val < 3) :
    Array.index_usize words index = ok (arrayWord words ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by scalar_tac))
  have exact_word : read = arrayWord words ⟨index.val, inside⟩ := same
  simpa only [exact_word] using called

/-- The extracted Rust helper, including its array reads, returns these slots. -/
theorem terms_source (words : MomentumWords) :
    MomentumWords.terms words = ok (sourceTerms words) := by
  have rate0 := array_word_index words.rates 0#usize (by decide)
  have ahead0 := array_word_index words.ahead 0#usize (by decide)
  have back0 := array_word_index words.back 0#usize (by decide)
  have rate1 := array_word_index words.rates 1#usize (by decide)
  have ahead1 := array_word_index words.ahead 1#usize (by decide)
  have back1 := array_word_index words.back 1#usize (by decide)
  have rate2 := array_word_index words.rates 2#usize (by decide)
  have ahead2 := array_word_index words.ahead 2#usize (by decide)
  have back2 := array_word_index words.back 2#usize (by decide)
  simp only [MomentumWords.terms, rate0, ahead0, back0, rate1, ahead1, back1,
    rate2, ahead2, back2, bind_tc_ok, sourceTerms, tripleTerm, rateWord, aheadWord, backWord]
  rfl

theorem terms_source_inv (words : MomentumWords) (terms : Array Term 17#usize)
    (actual : MomentumWords.terms words = ok terms) : terms = sourceTerms words := by
  have same := actual.symm.trans (terms_source words)
  simpa only [Result.ok.injEq] using same

theorem terms_length (words : MomentumWords) : (termSlice words).val.length = 17 := rfl

theorem returned_terms_length (words : MomentumWords) (terms : Array Term 17#usize)
    (actual : MomentumWords.terms words = ok terms) : terms.to_slice.val.length = 17 := by
  rw [terms_source_inv words terms actual]
  exact terms_length words

def termAt (words : MomentumWords) (slot : Fin 17) : Term :=
  (sourceTerms words).val[slot.val]'(by rw [(sourceTerms words).property]; exact slot.isLt)

def axisSlot (axis : Fin 3) (part : Fin 4) : Fin 17 :=
  ⟨2 + 4 * axis.val + part.val, by omega⟩

theorem boundary_slots (words : MomentumWords) :
    termAt words 0 = tripleTerm false ONE ONE words.velocity ∧
    termAt words 1 = tripleTerm true ONE ONE words.source ∧
    termAt words 14 = tripleTerm false words.timestep words.inverse_spacing words.pressure_head ∧
    termAt words 15 = tripleTerm true words.timestep words.inverse_spacing words.pressure_tail ∧
    termAt words 16 = tripleTerm true words.timestep ONE words.force := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem axis_slots (words : MomentumWords) (axis : Fin 3) :
    termAt words (axisSlot axis 0) =
      tripleTerm true words.timestep (rateWord words axis) (aheadWord words axis) ∧
    termAt words (axisSlot axis 1) =
      tripleTerm false words.timestep (rateWord words axis) words.velocity ∧
    termAt words (axisSlot axis 2) =
      tripleTerm true words.timestep (rateWord words axis) (backWord words axis) ∧
    termAt words (axisSlot axis 3) =
      tripleTerm false words.timestep (rateWord words axis) words.velocity := by
  fin_cases axis <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem returned_slot (words : MomentumWords) (terms : Array Term 17#usize)
    (actual : MomentumWords.terms words = ok terms) (slot : Fin 17) :
    terms.val[slot.val]'(by rw [terms.property]; exact slot.isLt) = termAt words slot := by
  rw [terms_source_inv words terms actual]
  rfl

theorem one_bits : ONE = 4607182418800017408#u64 := by unfold ONE; rfl

theorem one_finite : Word.exponent ONE < 2047 := by rw [one_bits]; decide

theorem one_magnitude : Word.magnitude ONE = 2 ^ 1074 := by
  have exponent : Word.exponent ONE = 1023 := by rw [one_bits]; decide
  have fraction : Word.fraction ONE = 0 := by rw [one_bits]; decide
  simp only [Word.magnitude, exponent, fraction, show (1023 : Nat) ≠ 0 by decide,
    ↓reduceIte, Nat.add_zero]
  change (2 : Nat) ^ 52 * 2 ^ 1022 = 2 ^ 1074
  rw [← pow_add]

theorem one_rational : rationalWord ONE = 1 := by
  have sign : ONE.val / 2 ^ 63 = 0 := by rw [one_bits]; decide
  unfold rationalWord signedWord
  rw [if_pos sign, one_magnitude]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

/-- Every participating raw word must be finite, including factors of zero products. -/
def WordsFinite (words : MomentumWords) : Prop :=
  Word.exponent words.velocity < 2047 ∧ Word.exponent words.source < 2047 ∧
  Word.exponent words.force < 2047 ∧ Word.exponent words.timestep < 2047 ∧
  Word.exponent words.inverse_spacing < 2047 ∧ Word.exponent words.pressure_head < 2047 ∧
  Word.exponent words.pressure_tail < 2047 ∧
  ∀ axis : Fin 3, Word.exponent (rateWord words axis) < 2047 ∧
    Word.exponent (aheadWord words axis) < 2047 ∧ Word.exponent (backWord words axis) < 2047

theorem terms_finite (words : MomentumWords) (finite : WordsFinite words) (slot : Fin 17) :
    RawFinite (termAt words slot) := by
  obtain ⟨velocity, source, force, timestep, spacing, head, tail, axes⟩ := finite
  have first := axes 0
  have second := axes 1
  have third := axes 2
  have one := one_finite
  fin_cases slot <;> simp_all [RawFinite, termAt, sourceTerms, tripleTerm, rawFactor, Array.make]

theorem terms_admitted (words : MomentumWords) (finite : WordsFinite words) :
    InputAdmitted (termSlice words) := by
  refine ⟨by rw [terms_length], ?_⟩
  intro cell _
  have inside : cell.val < 17 := by simpa only [terms_length] using cell.isLt
  exact terms_finite words finite ⟨cell.val, inside⟩

theorem admitted_words_finite (words : MomentumWords) (admitted : InputAdmitted (termSlice words)) :
    WordsFinite words := by
  have validSlot : ∀ slot : Fin 17, RawFinite (termAt words slot) := by
    intro slot
    have inside : slot.val < (termSlice words).val.length := by
      simpa only [terms_length] using slot.isLt
    exact admitted.2 ⟨slot.val, inside⟩ inside
  have boundary := boundary_slots words
  have velocity := validSlot 0
  have source := validSlot 1
  have force := validSlot 16
  have pressure_head := validSlot 14
  have pressure_tail := validSlot 15
  have timestep := validSlot (axisSlot 0 0)
  rw [boundary.1] at velocity
  rw [boundary.2.1] at source
  rw [boundary.2.2.2.2] at force
  rw [boundary.2.2.1] at pressure_head
  rw [boundary.2.2.2.1] at pressure_tail
  rw [(axis_slots words 0).1] at timestep
  refine ⟨velocity.2.2, source.2.2, force.2.2, timestep.1,
    pressure_head.2.1, pressure_head.2.2, pressure_tail.2.2, ?_⟩
  intro axis
  have ahead := validSlot (axisSlot axis 0)
  have back := validSlot (axisSlot axis 2)
  rw [(axis_slots words axis).1] at ahead
  rw [(axis_slots words axis).2.2.1] at back
  exact ⟨ahead.2.1, ahead.2.2, back.2.2⟩

theorem terms_admitted_iff_wordsFinite (words : MomentumWords) :
    InputAdmitted (termSlice words) ↔ WordsFinite words :=
  ⟨admitted_words_finite words, terms_admitted words⟩

def rationalResidual (words : MomentumWords) : ℚ :=
  rationalWord words.velocity - rationalWord words.source -
    (∑ axis : Fin 3, rationalWord words.timestep * rationalWord (rateWord words axis) *
      (rationalWord (aheadWord words axis) - rationalWord words.velocity +
        rationalWord (backWord words axis) - rationalWord words.velocity)) +
    rationalWord words.timestep * rationalWord words.inverse_spacing *
      (rationalWord words.pressure_head - rationalWord words.pressure_tail) -
    rationalWord words.timestep * rationalWord words.force

theorem tripleTerm_rational (subtract : Bool) (first second third : Std.U64) :
    rationalTerm (tripleTerm subtract first second third) =
      (if subtract then -(rationalWord first * rationalWord second * rationalWord third)
       else rationalWord first * rationalWord second * rationalWord third) := rfl

/-- The uncombined source triples have exactly the periodic momentum polynomial. -/
theorem terms_rational (words : MomentumWords) :
    ((termSlice words).val.map rationalTerm).sum = rationalResidual words := by
  simp only [termSlice, Array.to_slice, sourceTerms, Array.make, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, tripleTerm_rational, one_rational, Bool.false_eq_true,
    ↓reduceIte, one_mul, mul_one, add_zero]
  unfold rationalResidual
  rw [Fin.sum_univ_three]
  ring

theorem value_rational (words : MomentumWords) :
    (wordValue (termSlice words) : ℚ) / 2 ^ 3222 = rationalResidual words :=
  (TripleRow.value_denotes (termSlice words)).trans (terms_rational words)

theorem residual_negative_iff (words : MomentumWords) :
    rationalResidual words < 0 ↔ wordValue (termSlice words) < 0 := by
  rw [← value_rational, div_lt_iff₀ (by positivity), zero_mul]
  norm_cast

/-- Actual evaluator success gives the exact signed rational momentum value. -/
theorem successful_rational (words : MomentumWords) (row : Row)
    (actual : evaluate (termSlice words) = ok (.Ok row)) :
    (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2 ^ 3222 =
      rationalResidual words :=
  (TripleRow.successful_rational (termSlice words) row actual).trans (terms_rational words)

theorem successful_sign (words : MomentumWords) (row : Row)
    (actual : evaluate (termSlice words) = ok (.Ok row)) :
    row.negative = decide (rationalResidual words < 0) := by
  have sign := (TripleRow.successful_exact (termSlice words) row actual).2.2.2.2.1
  simpa only [residual_negative_iff] using sign

theorem successful_exact (words : MomentumWords) (row : Row)
    (actual : evaluate (termSlice words) = ok (.Ok row)) :
    WordsFinite words ∧ row.terms = termSlice words ∧
      denote row.numerator = (wordValue (termSlice words)).natAbs ∧
      (if row.negative then -(denote row.numerator : Int) else denote row.numerator) =
        wordValue (termSlice words) ∧
      row.negative = decide (wordValue (termSlice words) < 0) ∧ denote row.numerator < 2 ^ 6299 ∧
      (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2 ^ 3222 =
        rationalResidual words := by
  obtain ⟨admitted, retained, magnitude, signed, sign, bound⟩ :=
    TripleRow.successful_exact (termSlice words) row actual
  exact ⟨admitted_words_finite words admitted, retained, magnitude, signed, sign, bound,
    successful_rational words row actual⟩

theorem successful_actual_terms_rational (words : MomentumWords) (terms : Array Term 17#usize)
    (assembled : MomentumWords.terms words = ok terms) (row : Row)
    (actual : evaluate terms.to_slice = ok (.Ok row)) :
    (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2 ^ 3222 =
      rationalResidual words := by
  rw [terms_source_inv words terms assembled] at actual
  exact successful_rational words row actual

theorem evaluate_finite (words : MomentumWords) (finite : WordsFinite words) :
    ∃ row, evaluate (termSlice words) = ok (.Ok row) ∧ row.terms = termSlice words ∧
      denote row.numerator = (wordValue (termSlice words)).natAbs ∧
      (if row.negative then -(denote row.numerator : Int) else denote row.numerator) =
        wordValue (termSlice words) ∧
      row.negative = decide (wordValue (termSlice words) < 0) ∧ denote row.numerator < 2 ^ 6299 ∧
      (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2 ^ 3222 =
        rationalResidual words := by
  obtain ⟨row, actual, retained, magnitude, signed, sign, bound⟩ :=
    TripleRow.evaluate_admitted (termSlice words) (terms_admitted words finite)
  exact ⟨row, actual, retained, magnitude, signed, sign, bound,
    successful_rational words row actual⟩

theorem evaluate_succeeds_iff (words : MomentumWords) :
    (∃ row, evaluate (termSlice words) = ok (.Ok row)) ↔ WordsFinite words := by
  constructor
  · rintro ⟨row, actual⟩
    exact (successful_exact words row actual).1
  · intro finite
    obtain ⟨row, actual, _⟩ := evaluate_finite words finite
    exact ⟨row, actual⟩

/-- Exact cancellation normalizes the returned zero sign. -/
theorem evaluate_zero (words : MomentumWords) (finite : WordsFinite words)
    (zero : rationalResidual words = 0) :
    ∃ row, evaluate (termSlice words) = ok (.Ok row) ∧ row.terms = termSlice words ∧
      denote row.numerator = 0 ∧ row.negative = false := by
  have divided : (wordValue (termSlice words) : ℚ) / 2 ^ 3222 = 0 := by
    rw [value_rational, zero]
  have cast_zero : (wordValue (termSlice words) : ℚ) = 0 :=
    (div_eq_zero_iff.mp divided).resolve_right (by positivity)
  have integer_zero : wordValue (termSlice words) = 0 := by exact_mod_cast cast_zero
  exact TripleRow.evaluate_zero (termSlice words) (terms_admitted words finite) integer_zero

theorem evaluate_capacity_excluded (words : MomentumWords) :
    evaluate (termSlice words) ≠ ok (.Err .Capacity) :=
  TripleRow.evaluate_capacity_excluded (termSlice words)

/-- The fixed seventeen-slot helper can only refuse at a source factor. -/
theorem refused_context (words : MomentumWords) (error : reference.triple.Error)
    (actual : evaluate (termSlice words) = ok (.Err error)) :
    RowRefusal (termSlice words) error := by
  rcases TripleRow.refused_context (termSlice words) error actual with ⟨large, _⟩ | ⟨_, refused⟩
  · rw [terms_length] at large
    omega
  · exact refused

theorem evaluate_nonfinite (words : MomentumWords) (failed : ¬WordsFinite words) :
    ∃ term factor : Std.Usize,
      evaluate (termSlice words) = ok (.Err (.Nonfinite term factor)) ∧
        term.val < 17 ∧ factor.val < 3 ∧ RowRefusal (termSlice words) (.Nonfinite term factor) := by
  obtain ⟨result, actual, checked⟩ := spec_imp_exists (TripleRow.evaluate_spec (termSlice words))
  cases result with
  | Ok row => exact False.elim (failed (admitted_words_finite words checked.1))
  | Err error =>
    have refused := refused_context words error actual
    have refusal_fields := refused
    obtain ⟨term, inside, _, reason⟩ := refusal_fields
    have bounded : term.val < 17 := by simpa only [terms_length] using inside
    rcases reason with ⟨_, same⟩ | ⟨_, _, same⟩ | ⟨_, _, _, same⟩
    · exact ⟨term, 0#usize, by simpa only [same] using actual, bounded, by decide,
        by simpa only [same] using refused⟩
    · exact ⟨term, 1#usize, by simpa only [same] using actual, bounded, by decide,
        by simpa only [same] using refused⟩
    · exact ⟨term, 2#usize, by simpa only [same] using actual, bounded, by decide,
        by simpa only [same] using refused⟩

end Navier.SourceProofs.Arithmetic.MomentumAssembly

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.rateWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.rateWord

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.aheadWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.aheadWord

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.backWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.backWord

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.tripleTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.tripleTerm

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.sourceTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.sourceTerms

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.termSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.termSlice

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_source

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_source_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_source_inv

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_length

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.returned_terms_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.returned_terms_length

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.termAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.termAt

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.axisSlot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.axisSlot

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.boundary_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.boundary_slots

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.axis_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.axis_slots

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.returned_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.returned_slot

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.one_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.one_bits

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.one_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.one_finite

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.one_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.one_magnitude

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.one_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.one_rational

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.WordsFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.WordsFinite

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_finite

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.admitted_words_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.admitted_words_finite

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_admitted_iff_wordsFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_admitted_iff_wordsFinite

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.rationalResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.rationalResidual

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.tripleTerm_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.tripleTerm_rational

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.terms_rational

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.value_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.value_rational

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.residual_negative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.residual_negative_iff

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_rational

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_sign

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_exact

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_actual_terms_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.successful_actual_terms_rational

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_finite

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_succeeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_succeeds_iff

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_zero

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_capacity_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_capacity_excluded

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.refused_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.refused_context

/-- info: 'Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.MomentumAssembly.evaluate_nonfinite
