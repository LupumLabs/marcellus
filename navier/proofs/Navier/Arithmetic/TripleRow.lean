import Navier.Arithmetic.TripleAdmission
import Navier.Arithmetic.TripleSigned

/-! The complete source traversal returns an exact, source-bound triple row. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.TripleAdmission
open reference.triple

namespace Navier.SourceProofs.Arithmetic.TripleRow

set_option exponentiation.threshold 8192

def StateValid (state : Admitted) : Prop :=
  state.count.val ≤ 17 ∧ ∀ cell : Fin 17, cell.val < state.count.val →
    TripleSigned.TermValid (decodedAt state.terms cell)

def prefixValue (state : Admitted) (count : Nat) : Int :=
  ((state.terms.val.take count).map TripleSigned.termValue).sum

theorem decoded_term_valid (raw : Term) (decoded : Decoded) (valid : DecodedTerm raw decoded) :
    TripleSigned.TermValid decoded :=
  ⟨decoded_valid _ _ valid.1, decoded_valid _ _ valid.2.1, decoded_valid _ _ valid.2.2.1⟩

theorem decoded_input_valid (terms : Slice Term) (state : Admitted) (valid : DecodedInput terms state) :
    StateValid state := by
  obtain ⟨bounded, count, fields⟩ := valid
  have count_value : state.count.val = terms.val.length := congrArg UScalar.val count
  refine ⟨by omega, ?_⟩
  intro cell inside
  have raw_inside : cell.val < terms.val.length := by omega
  have checked := fields ⟨cell.val, raw_inside⟩ raw_inside
  exact decoded_term_valid _ _ checked

theorem prefix_zero (state : Admitted) : prefixValue state 0 = 0 := by simp [prefixValue]

theorem prefix_succ (state : Admitted) (index : Nat) (inside : index < 17) :
    prefixValue state (index + 1) = prefixValue state index +
      TripleSigned.termValue (decodedAt state.terms ⟨index, inside⟩) := by
  unfold prefixValue
  rw [List.take_succ_eq_append_getElem (by simpa using inside), List.map_append, List.sum_append]
  simp [decodedAt]

theorem decoded_index (state : Admitted) (index : Std.Usize) (inside : index.val < 17) :
    Array.index_usize state.terms index = ok (decodedAt state.terms ⟨index.val, inside⟩) := by
  obtain ⟨read, called, value⟩ := spec_imp_exists
    (Array.index_usize_spec state.terms index (by scalar_tac))
  have same : read = decodedAt state.terms ⟨index.val, inside⟩ := value
  simpa only [same] using called

theorem sum_spec (state : Admitted) (valid : StateValid state) :
    Admitted.sum state ⦃ returned =>
      ∃ negative numerator, returned = .Ok (negative, numerator) ∧
        denote numerator = (prefixValue state state.count.val).natAbs ∧
        (if negative then -(denote numerator : Int) else denote numerator) = prefixValue state state.count.val ∧
        negative = decide (prefixValue state state.count.val < 0) ∧ denote numerator < 2 ^ 6299 ⦄ := by
  rw [TripleSigned.sum_initial]
  unfold Admitted.sum_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => state.count.val - index.val)
    (inv := fun (sum, index) => index.val ≤ state.count.val ∧
      TripleSigned.sumSize sum ≤ index.val * 2 ^ 6294 ∧
      TripleSigned.sumValue sum = prefixValue state index.val)
    (post := fun returned =>
      ∃ negative numerator, returned = .Ok (negative, numerator) ∧
        denote numerator = (prefixValue state state.count.val).natAbs ∧
        (if negative then -(denote numerator : Int) else denote numerator) = prefixValue state state.count.val ∧
        negative = decide (prefixValue state state.count.val < 0) ∧ denote numerator < 2 ^ 6299)
    (body := fun (sum, index) => Admitted.sum_loop.body state sum index)
    (x := (TripleSigned.emptySum, 0#usize))
  · rintro ⟨sum, index⟩ ⟨count, size, arithmetic⟩
    dsimp only
    by_cases active : index.val < state.count.val
    · have stored : index.val < 17 := active.trans_le valid.1
      have source_active : index < state.count := active
      have read := decoded_index state index stored
      obtain ⟨next, called, next_size, next_value⟩ := TripleSigned.term_bounded sum index.val size
        (decodedAt state.terms ⟨index.val, stored⟩) (valid.2 ⟨index.val, stored⟩ active) stored
      obtain ⟨advanced, advanced_call, advanced_eq⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have advanced_count : advanced.val = index.val + 1 := by scalar_tac
      simp only [Admitted.sum_loop.body, if_pos source_active, read, bind_tc_ok, called,
        core.result.Result.Insts.CoreOpsTry.branch, advanced_call]
      refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
      · simpa only [advanced_count] using next_size
      · rw [advanced_count, prefix_succ state index.val stored, next_value, arithmetic]
    · have source_inactive : ¬index < state.count := active
      have final_count : index.val = state.count.val := by omega
      obtain ⟨⟨negative, numerator⟩, called, magnitude, signed, sign⟩ := spec_imp_exists
        (TripleSigned.finish_spec sum)
      have bound : denote numerator < 2 ^ 6299 := by
        rw [magnitude]
        exact (TripleSigned.sum_magnitude_bound sum).trans_lt
          (size.trans_lt (TripleCapacity.row_capacity index.val (count.trans valid.1)).1)
      simp only [Admitted.sum_loop.body, if_neg source_inactive, called, bind_tc_ok, spec_ok]
      rw [final_count] at arithmetic
      exact ⟨negative, numerator, rfl, by simpa only [arithmetic] using magnitude,
        by simpa only [arithmetic] using signed, by simpa only [arithmetic] using sign, bound⟩
  · simp only [TripleSigned.empty_sum_size, TripleSigned.empty_sum_value, prefix_zero,
      UScalar.ofNatCore_val_eq, Nat.zero_le, Nat.zero_mul, and_self]

def wordTermValue (term : Term) : Int :=
  let product := signedWord (rawFactor term 0) * signedWord (rawFactor term 1) * signedWord (rawFactor term 2)
  if term.subtract then -product else product

def wordValue (terms : Slice Term) : Int := (terms.val.map wordTermValue).sum

theorem decoded_term_value (raw : Term) (decoded : Decoded) (valid : DecodedTerm raw decoded) :
    TripleSigned.termValue decoded = wordTermValue raw := by
  have first : scaledFinite (TripleSigned.factor decoded 0) = signedWord (rawFactor raw 0) :=
    decoded_signed _ _ valid.1
  have second : scaledFinite (TripleSigned.factor decoded 1) = signedWord (rawFactor raw 1) :=
    decoded_signed _ _ valid.2.1
  have third : scaledFinite (TripleSigned.factor decoded 2) = signedWord (rawFactor raw 2) :=
    decoded_signed _ _ valid.2.2.1
  unfold TripleSigned.termValue wordTermValue
  rw [valid.2.2.2, first, second, third]

theorem prefix_words (terms : Slice Term) (state : Admitted) (valid : DecodedInput terms state) :
    prefixValue state state.count.val = wordValue terms := by
  obtain ⟨bounded, count, fields⟩ := valid
  have count_value : state.count.val = terms.val.length := congrArg UScalar.val count
  unfold prefixValue wordValue
  rw [count_value]
  have lists : (state.terms.val.take terms.val.length).map TripleSigned.termValue =
      terms.val.map wordTermValue := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take]
      exact Nat.min_eq_left (by simpa using bounded)
    · intro index in_state in_words
      have inside : index < terms.val.length := by simpa only [List.length_map] using in_words
      have exact_term := decoded_term_value (rawAt terms ⟨index, inside⟩)
        (decodedAt state.terms (storageCell bounded ⟨index, inside⟩))
        (fields ⟨index, inside⟩ inside)
      simpa only [List.getElem_map, List.getElem_take, rawAt, decodedAt, storageCell] using exact_term
  rw [lists]

theorem evaluate_spec (terms : Slice Term) :
    evaluate terms ⦃ returned => match returned with
      | .Ok row => InputAdmitted terms ∧ row.terms = terms ∧
          denote row.numerator = (wordValue terms).natAbs ∧
          (if row.negative then -(denote row.numerator : Int) else denote row.numerator) = wordValue terms ∧
          row.negative = decide (wordValue terms < 0) ∧ denote row.numerator < 2 ^ 6299
      | .Err _ => ¬InputAdmitted terms ⦄ := by
  obtain ⟨admission, admitted, checked⟩ := spec_imp_exists (admit_spec terms)
  unfold evaluate
  rw [admitted, bind_tc_ok]
  cases admission with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact checked
  | Ok state =>
    obtain ⟨returned, called, negative, numerator, success, magnitude, signed, sign, bound⟩ :=
      spec_imp_exists (sum_spec state (decoded_input_valid terms state checked))
    rw [success] at called
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, called]
    have exact_words := prefix_words terms state checked
    exact ⟨decoded_input_admitted terms state checked, rfl,
      by simpa only [exact_words] using magnitude,
      by simpa only [exact_words] using signed,
      by simpa only [exact_words] using sign, bound⟩

theorem evaluate_admitted (terms : Slice Term) (valid : InputAdmitted terms) :
    ∃ row, evaluate terms = ok (.Ok row) ∧ row.terms = terms ∧
      denote row.numerator = (wordValue terms).natAbs ∧
      (if row.negative then -(denote row.numerator : Int) else denote row.numerator) = wordValue terms ∧
      row.negative = decide (wordValue terms < 0) ∧ denote row.numerator < 2 ^ 6299 := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (evaluate_spec terms)
  cases result with
  | Ok row => exact ⟨row, called, specification.2⟩
  | Err error => exact False.elim (specification valid)

theorem successful_exact (terms : Slice Term) (row : Row)
    (actual : evaluate terms = ok (.Ok row)) :
    InputAdmitted terms ∧ row.terms = terms ∧
      denote row.numerator = (wordValue terms).natAbs ∧
      (if row.negative then -(denote row.numerator : Int) else denote row.numerator) = wordValue terms ∧
      row.negative = decide (wordValue terms < 0) ∧ denote row.numerator < 2 ^ 6299 := by
  have specification := evaluate_spec terms
  simpa only [actual, spec_ok] using specification

theorem evaluate_refusal (terms : Slice Term) (error : reference.triple.Error)
    (actual : admit terms = ok (.Err error)) : evaluate terms = ok (.Err error) := by
  simp only [evaluate, actual, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem refused_context (terms : Slice Term) (error : reference.triple.Error)
    (actual : evaluate terms = ok (.Err error)) :
    (17 < terms.val.length ∧ error = .TermCount (Slice.len terms)) ∨
      (terms.val.length ≤ 17 ∧ RowRefusal terms error) := by
  obtain ⟨admission, admitted, checked⟩ := spec_imp_exists (admit_refusal_spec terms)
  cases admission with
  | Err refused =>
    have refusal := evaluate_refusal terms refused admitted
    rw [actual] at refusal
    have same : error = refused := by
      simpa only [Result.ok.injEq, core.result.Result.Err.injEq] using refusal
    subst refused
    exact checked
  | Ok state =>
    obtain ⟨row, computed, _⟩ := evaluate_admitted terms (decoded_input_admitted terms state checked)
    rw [computed] at actual
    cases actual

theorem evaluate_capacity_excluded (terms : Slice Term) : evaluate terms ≠ ok (.Err .Capacity) := by
  intro actual
  rcases refused_context terms .Capacity actual with ⟨_, impossible⟩ | ⟨_, refused⟩
  · cases impossible
  · exact row_refusal_capacity_excluded terms refused

theorem getters_retain (row : Row) : Row.impl.terms row = ok row.terms ∧
    Row.impl.negative row = ok row.negative ∧ Row.impl.numerator row = ok row.numerator := by
  exact ⟨rfl, rfl, rfl⟩

def rationalWord (word : Std.U64) : ℚ := (signedWord word : ℚ) / 2 ^ 1074

def rationalTerm (term : Term) : ℚ :=
  let product := rationalWord (rawFactor term 0) * rationalWord (rawFactor term 1) *
    rationalWord (rawFactor term 2)
  if term.subtract then -product else product

theorem term_denotes (term : Term) : (wordTermValue term : ℚ) / 2 ^ 3222 = rationalTerm term := by
  have product : ((signedWord (rawFactor term 0) * signedWord (rawFactor term 1) *
      signedWord (rawFactor term 2) : Int) : ℚ) / 2 ^ 3222 =
      rationalWord (rawFactor term 0) * rationalWord (rawFactor term 1) * rationalWord (rawFactor term 2) := by
    unfold rationalWord
    rw [div_mul_div_comm, div_mul_div_comm]
    simp only [Int.cast_mul]
    rw [← pow_add, ← pow_add]
  unfold wordTermValue rationalTerm
  cases term.subtract <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, neg_div, product]

theorem value_denotes (terms : Slice Term) : (wordValue terms : ℚ) / 2 ^ 3222 =
    (terms.val.map rationalTerm).sum := by
  have all : ∀ values : List Term, (((values.map wordTermValue).sum : Int) : ℚ) / 2 ^ 3222 =
      (values.map rationalTerm).sum := by
    intro values
    induction values with
    | nil => simp
    | cons head tail prior =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, term_denotes, prior]
  exact all terms.val

theorem successful_rational (terms : Slice Term) (row : Row)
    (actual : evaluate terms = ok (.Ok row)) :
    (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2 ^ 3222 =
      (terms.val.map rationalTerm).sum := by
  have signed := (successful_exact terms row actual).2.2.2.1
  have rational := congrArg (fun integer : Int => (integer : ℚ)) signed
  rw [← value_denotes terms]
  congr 1
  simpa only [Int.cast_ite, Int.cast_neg, Int.cast_natCast] using rational

theorem evaluate_zero (terms : Slice Term) (valid : InputAdmitted terms) (zero : wordValue terms = 0) :
    ∃ row, evaluate terms = ok (.Ok row) ∧ row.terms = terms ∧ denote row.numerator = 0 ∧
      row.negative = false := by
  obtain ⟨row, actual, retained, magnitude, _, sign, _⟩ := evaluate_admitted terms valid
  exact ⟨row, actual, retained, by simpa only [zero, Int.natAbs_zero] using magnitude,
    by simpa only [zero, lt_self_iff_false, decide_false] using sign⟩

end Navier.SourceProofs.Arithmetic.TripleRow

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.StateValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.StateValid

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.prefixValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.prefixValue

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.decoded_term_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.decoded_term_valid

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.decoded_input_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.decoded_input_valid

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.prefix_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.prefix_zero

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.prefix_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.prefix_succ

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.decoded_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.decoded_index

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.sum_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.wordTermValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.wordTermValue

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.wordValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.wordValue

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.decoded_term_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.decoded_term_value

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.prefix_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.prefix_words

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.evaluate_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.evaluate_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.evaluate_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.successful_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.successful_exact

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.evaluate_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.evaluate_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.refused_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.refused_context

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.evaluate_capacity_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.evaluate_capacity_excluded

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.getters_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.getters_retain

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.rationalWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.rationalWord

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.rationalTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.rationalTerm

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.term_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.term_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.value_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.value_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.successful_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.successful_rational

/-- info: 'Navier.SourceProofs.Arithmetic.TripleRow.evaluate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleRow.evaluate_zero
