import Navier.Arithmetic.QuarticAdmission

/-! Exactness of the actual fixed 46-term source evaluator, including original
word admission and canonical zero. This arithmetic row carries no owner authority. -/

open Aeneas Aeneas.Std Result WP NavierQuarticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.QuarticAdmission
open reference.quartic

namespace Navier.SourceProofs.Arithmetic.QuarticRow

set_option autoImplicit false
set_option warningAsError true
set_option exponentiation.threshold 20000
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def StateValid (state : Admitted) : Prop :=
  ∀ cell : Fin 46, QuarticSigned.TermValid (decodedAt state.terms cell)

def prefixValue (state : Admitted) (count : Nat) : Int :=
  ((state.terms.val.take count).map QuarticSigned.termValue).sum

theorem decoded_term_valid (raw : Term) (decoded : Decoded) (valid : DecodedTerm raw decoded) :
    QuarticSigned.TermValid decoded :=
  ⟨decoded_valid _ _ (valid.factors 0), decoded_valid _ _ (valid.factors 1),
    decoded_valid _ _ (valid.factors 2), decoded_valid _ _ (valid.factors 3), valid.coefficient_bound⟩

theorem decoded_input_valid (terms : Array Term 46#usize) (state : Admitted)
    (valid : DecodedInput terms state) : StateValid state := by
  intro cell
  exact decoded_term_valid _ _ (valid cell cell.isLt)

theorem prefix_zero (state : Admitted) : prefixValue state 0 = 0 := by simp [prefixValue]

theorem prefix_succ (state : Admitted) (index : Nat) (inside : index < 46) :
    prefixValue state (index + 1) = prefixValue state index +
      QuarticSigned.termValue (decodedAt state.terms ⟨index, inside⟩) := by
  unfold prefixValue
  rw [List.take_succ_eq_append_getElem (by simpa using inside), List.map_append, List.sum_append]
  simp [decodedAt]

theorem decoded_index (state : Admitted) (index : Std.Usize) (inside : index.val < 46) :
    Array.index_usize state.terms index = ok (decodedAt state.terms ⟨index.val, inside⟩) := by
  obtain ⟨read, called, value⟩ := spec_imp_exists
    (Array.index_usize_spec state.terms index (by simpa using inside))
  have same : read = decodedAt state.terms ⟨index.val, inside⟩ := value
  simpa only [same] using called

theorem sum_spec (state : Admitted) (valid : StateValid state) :
    Admitted.sum state ⦃ returned =>
      ∃ negative numerator, returned = .Ok (negative, numerator) ∧
        denote numerator = (prefixValue state 46).natAbs ∧
        (if negative then -(denote numerator : Int) else denote numerator) = prefixValue state 46 ∧
        negative = decide (prefixValue state 46 < 0) ∧ denote numerator < 2 ^ 8413 ⦄ := by
  rw [QuarticSigned.sum_initial]
  unfold Admitted.sum_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 46 - index.val)
    (inv := fun (sum, index) => index.val ≤ 46 ∧
      QuarticSigned.sumSize sum ≤ index.val * 2 ^ 8407 ∧
      QuarticSigned.sumValue sum = prefixValue state index.val)
    (post := fun returned =>
      ∃ negative numerator, returned = .Ok (negative, numerator) ∧
        denote numerator = (prefixValue state 46).natAbs ∧
        (if negative then -(denote numerator : Int) else denote numerator) = prefixValue state 46 ∧
        negative = decide (prefixValue state 46 < 0) ∧ denote numerator < 2 ^ 8413)
    (body := fun (sum, index) => Admitted.sum_loop.body state sum index)
    (x := (QuarticSigned.emptySum, 0#usize))
  · rintro ⟨sum, index⟩ ⟨count, size, arithmetic⟩
    dsimp only
    by_cases active : index.val < 46
    · have source_active : index < 46#usize := active
      have read := decoded_index state index active
      obtain ⟨next, called, next_size, next_value⟩ := QuarticSigned.term_bounded sum index.val size
        (decodedAt state.terms ⟨index.val, active⟩) (valid ⟨index.val, active⟩) active
      obtain ⟨advanced, advanced_call, advanced_eq⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have advanced_count : advanced.val = index.val + 1 := by scalar_tac
      simp only [Admitted.sum_loop.body, if_pos source_active, read, bind_tc_ok, called,
        core.result.Result.Insts.CoreOpsTry.branch, advanced_call]
      refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
      · simpa only [advanced_count] using next_size
      · rw [advanced_count, prefix_succ state index.val active, next_value, arithmetic]
    · have source_inactive : ¬index < 46#usize := active
      have final_count : index.val = 46 := by omega
      obtain ⟨⟨negative, numerator⟩, called, magnitude, signed, sign⟩ := spec_imp_exists
        (QuarticSigned.finish_spec sum)
      have bound : denote numerator < 2 ^ 8413 := by
        rw [magnitude]
        exact (QuarticSigned.sum_magnitude_bound sum).trans_lt
          (size.trans_lt (QuarticCapacity.row_capacity index.val count).1)
      simp only [Admitted.sum_loop.body, if_neg source_inactive, called, bind_tc_ok, spec_ok]
      rw [final_count] at arithmetic
      exact ⟨negative, numerator, rfl, by simpa only [arithmetic] using magnitude,
        by simpa only [arithmetic] using signed, by simpa only [arithmetic] using sign, bound⟩
  · simp only [QuarticSigned.empty_sum_size, QuarticSigned.empty_sum_value, prefix_zero,
      UScalar.ofNatCore_val_eq, Nat.zero_le, Nat.zero_mul, and_self]

def wordTermValue (term : Term) : Int :=
  term.coefficient.val * signedWord (rawFactor term 0) * signedWord (rawFactor term 1) *
    signedWord (rawFactor term 2) * signedWord (rawFactor term 3)

def wordValue (terms : Array Term 46#usize) : Int := (terms.val.map wordTermValue).sum

theorem decoded_term_value (raw : Term) (decoded : Decoded) (valid : DecodedTerm raw decoded) :
    QuarticSigned.termValue decoded = wordTermValue raw := by
  have first : scaledFinite (QuarticSigned.factor decoded 0) = signedWord (rawFactor raw 0) :=
    decoded_signed _ _ (valid.factors 0)
  have second : scaledFinite (QuarticSigned.factor decoded 1) = signedWord (rawFactor raw 1) :=
    decoded_signed _ _ (valid.factors 1)
  have third : scaledFinite (QuarticSigned.factor decoded 2) = signedWord (rawFactor raw 2) :=
    decoded_signed _ _ (valid.factors 2)
  have fourth : scaledFinite (QuarticSigned.factor decoded 3) = signedWord (rawFactor raw 3) :=
    decoded_signed _ _ (valid.factors 3)
  have coefficient := valid.coefficient
  unfold coefficientValue at coefficient
  unfold QuarticSigned.termValue wordTermValue
  rw [first, second, third, fourth]
  cases sign : decoded.negative <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] at coefficient ⊢
  all_goals rw [← coefficient]
  all_goals ring

theorem prefix_words (terms : Array Term 46#usize) (state : Admitted)
    (valid : DecodedInput terms state) : prefixValue state 46 = wordValue terms := by
  unfold prefixValue wordValue
  have lists : (state.terms.val.take 46).map QuarticSigned.termValue = terms.val.map wordTermValue := by
    apply List.ext_getElem
    · simp
    · intro index in_state in_words
      have inside : index < 46 := by simpa using in_words
      have exact_term := decoded_term_value (rawAt terms ⟨index, inside⟩)
        (decodedAt state.terms ⟨index, inside⟩) (valid ⟨index, inside⟩ inside)
      simpa only [List.getElem_map, List.getElem_take, rawAt, decodedAt] using exact_term
  rw [lists]

theorem evaluate_spec (terms : Array Term 46#usize) :
    evaluate terms ⦃ returned => match returned with
      | .Ok row => InputAdmitted terms ∧ row.terms = terms ∧
          denote row.numerator = (wordValue terms).natAbs ∧
          (if row.negative then -(denote row.numerator : Int) else denote row.numerator) = wordValue terms ∧
          row.negative = decide (wordValue terms < 0) ∧ denote row.numerator < 2 ^ 8413
      | .Err error => RowRefusal terms error ⦄ := by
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

theorem evaluate_admitted (terms : Array Term 46#usize) (valid : InputAdmitted terms) :
    ∃ row, evaluate terms = ok (.Ok row) ∧ row.terms = terms ∧
      denote row.numerator = (wordValue terms).natAbs ∧
      (if row.negative then -(denote row.numerator : Int) else denote row.numerator) = wordValue terms ∧
      row.negative = decide (wordValue terms < 0) ∧ denote row.numerator < 2 ^ 8413 := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (evaluate_spec terms)
  cases result with
  | Ok row => exact ⟨row, called, specification.2⟩
  | Err error => exact False.elim (row_refusal_invalid terms error specification valid)

theorem successful_exact (terms : Array Term 46#usize) (row : Row)
    (actual : evaluate terms = ok (.Ok row)) :
    InputAdmitted terms ∧ row.terms = terms ∧
      denote row.numerator = (wordValue terms).natAbs ∧
      (if row.negative then -(denote row.numerator : Int) else denote row.numerator) = wordValue terms ∧
      row.negative = decide (wordValue terms < 0) ∧ denote row.numerator < 2 ^ 8413 := by
  have specification := evaluate_spec terms
  simpa only [actual, spec_ok] using specification

theorem evaluate_capacity_excluded (terms : Array Term 46#usize) : evaluate terms ≠ ok (.Err .Capacity) := by
  intro actual
  have specification := evaluate_spec terms
  have refused : RowRefusal terms .Capacity := by simpa only [actual, spec_ok] using specification
  exact row_refusal_capacity_excluded terms refused

theorem numerator_retain (row : Row) : Row.impl.numerator row = ok row.numerator := rfl

def rationalWord (word : Std.U64) : ℚ := (signedWord word : ℚ) / 2 ^ 1074

def rationalTerm (term : Term) : ℚ :=
  (term.coefficient.val : ℚ) * rationalWord (rawFactor term 0) * rationalWord (rawFactor term 1) *
    rationalWord (rawFactor term 2) * rationalWord (rawFactor term 3)

theorem term_denotes (term : Term) : (wordTermValue term : ℚ) / 2 ^ 4296 = rationalTerm term := by
  have product : ((signedWord (rawFactor term 0) * signedWord (rawFactor term 1) *
      signedWord (rawFactor term 2) * signedWord (rawFactor term 3) : Int) : ℚ) / 2 ^ 4296 =
      rationalWord (rawFactor term 0) * rationalWord (rawFactor term 1) *
        rationalWord (rawFactor term 2) * rationalWord (rawFactor term 3) := by
    unfold rationalWord
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    simp only [Int.cast_mul]
    rw [← pow_add, ← pow_add, ← pow_add]
  calc
    _ = (term.coefficient.val : ℚ) *
        (((signedWord (rawFactor term 0) * signedWord (rawFactor term 1) *
          signedWord (rawFactor term 2) * signedWord (rawFactor term 3) : Int) : ℚ) / 2 ^ 4296) := by
      simp only [wordTermValue, Int.cast_mul]
      ring
    _ = _ := by rw [product]; unfold rationalTerm; ring

theorem value_denotes (terms : Array Term 46#usize) : (wordValue terms : ℚ) / 2 ^ 4296 =
    (terms.val.map rationalTerm).sum := by
  have all : ∀ values : List Term, (((values.map wordTermValue).sum : Int) : ℚ) / 2 ^ 4296 =
      (values.map rationalTerm).sum := by
    intro values
    induction values with
    | nil => simp
    | cons head tail prior =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, term_denotes, prior]
  exact all terms.val

theorem successful_rational (terms : Array Term 46#usize) (row : Row)
    (actual : evaluate terms = ok (.Ok row)) :
    (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2 ^ 4296 =
      (terms.val.map rationalTerm).sum := by
  have signed := (successful_exact terms row actual).2.2.2.1
  have rational := congrArg (fun integer : Int => (integer : ℚ)) signed
  rw [← value_denotes terms]
  congr 1
  simpa only [Int.cast_ite, Int.cast_neg, Int.cast_natCast] using rational

theorem evaluate_zero (terms : Array Term 46#usize) (valid : InputAdmitted terms)
    (zero : wordValue terms = 0) :
    ∃ row, evaluate terms = ok (.Ok row) ∧ row.terms = terms ∧ denote row.numerator = 0 ∧
      row.negative = false := by
  obtain ⟨row, actual, retained, magnitude, _, sign, _⟩ := evaluate_admitted terms valid
  exact ⟨row, actual, retained, by simpa only [zero, Int.natAbs_zero] using magnitude,
    by simpa only [zero, lt_self_iff_false, decide_false] using sign⟩

end Navier.SourceProofs.Arithmetic.QuarticRow
