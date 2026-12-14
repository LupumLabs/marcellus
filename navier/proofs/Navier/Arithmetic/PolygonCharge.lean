import Navier.Arithmetic.TripleRow
import Navier.Arithmetic.ShiftedLimb
import Mathlib.Algebra.Order.Field.Basic

/-!
Source correspondence for the three pure polygon charge helpers. The stored
words remain explicit inputs. Prefix composition below describes repeated
`add_row` calls; it does not establish the owning polygon traversal, history
updates, source-family association, or installation authority.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.TripleAdmission
open Navier.SourceProofs.Arithmetic.TripleRow
open reference.transport.periodic.audit.polygon reference.triple

namespace Navier.SourceProofs.Arithmetic.PolygonCharge

set_option exponentiation.threshold 16384
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

def oneWord : Std.U64 := 4607182418800017408#u64

def arrayWord {N : Std.Usize} (words : Array Std.U64 N) (index : Fin N.val) : Std.U64 :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

def rateWord (rates : Array Std.U64 2#usize) (index : Fin 2) : Std.U64 :=
  arrayWord rates index

def atWord (cell : CellWords) (index : Fin 3) : Std.U64 :=
  arrayWord cell.«at» index

def tripleTerm (subtract : Bool) (first second third : Std.U64) : Term :=
  ⟨Array.make 3#usize [first, second, third], subtract⟩

/-- The six uncombined terms retain both endpoint words and all neighbor words. -/
def sourceTerms (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64) :
    Array Term 6#usize :=
  Array.make 6#usize [
    tripleTerm false oneWord oneWord cell.last,
    tripleTerm true oneWord oneWord cell.first,
    tripleTerm true duration (rateWord rates 0) (atWord cell 0),
    tripleTerm false duration (rateWord rates 0) (atWord cell 1),
    tripleTerm true duration (rateWord rates 1) (atWord cell 2),
    tripleTerm false duration (rateWord rates 1) (atWord cell 1)]

def termSlice (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64) : Slice Term :=
  (sourceTerms cell rates duration).to_slice

private theorem array_word_index {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (inside : index.val < N.val) :
    Array.index_usize words index = ok (arrayWord words ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by scalar_tac))
  have exact_word : read = arrayWord words ⟨index.val, inside⟩ := same
  simpa only [exact_word] using called

/-- Actual Rust array reads and assembly return exactly the reviewed six slots. -/
theorem residual_terms_source (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64) :
    residual_terms cell rates duration = ok (sourceTerms cell rates duration) := by
  have rate0 := array_word_index rates 0#usize (by decide)
  have rate1 := array_word_index rates 1#usize (by decide)
  have at0 := array_word_index cell.«at» 0#usize (by decide)
  have at1 := array_word_index cell.«at» 1#usize (by decide)
  have at2 := array_word_index cell.«at» 2#usize (by decide)
  simp only [residual_terms, rate0, rate1, at0, at1, at2, bind_tc_ok, sourceTerms, tripleTerm, oneWord, rateWord, atWord]
  rfl

theorem one_finite : Word.exponent oneWord < 2047 := by decide

theorem one_rational : rationalWord oneWord = 1 := by
  have exponent : Word.exponent oneWord = 1023 := by decide
  have fraction : Word.fraction oneWord = 0 := by decide
  have sign : oneWord.val / 2 ^ 63 = 0 := by decide
  have magnitude : Word.magnitude oneWord = 2 ^ 1074 := by
    simp only [Word.magnitude, exponent, fraction, show (1023 : Nat) ≠ 0 by decide,
      ↓reduceIte, Nat.add_zero]
    change (2 : Nat) ^ 52 * 2 ^ 1022 = 2 ^ 1074
    rw [← pow_add]
  unfold rationalWord signedWord
  rw [if_pos sign, magnitude]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

/-- Finiteness includes every factor, even when another factor is zero. -/
def WordsFinite (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64) : Prop :=
  Word.exponent cell.first < 2047 ∧ Word.exponent cell.last < 2047 ∧
  Word.exponent duration < 2047 ∧ (∀ index : Fin 2, Word.exponent (rateWord rates index) < 2047) ∧
  ∀ index : Fin 3, Word.exponent (atWord cell index) < 2047

theorem terms_admitted (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64)
    (finite : WordsFinite cell rates duration) : InputAdmitted (termSlice cell rates duration) := by
  obtain ⟨first, last, duration_valid, rate_valid, at_valid⟩ := finite
  have rate0 := rate_valid 0
  have rate1 := rate_valid 1
  have at0 := at_valid 0
  have at1 := at_valid 1
  have at2 := at_valid 2
  have one := one_finite
  refine ⟨by change 6 ≤ 17; decide, ?_⟩
  intro slot _
  have inside : slot.val < 6 := slot.isLt
  have all : ∀ index : Fin 6, RawFinite ((sourceTerms cell rates duration).val[index.val]) := by
    intro index
    fin_cases index <;> simp_all [RawFinite, sourceTerms, tripleTerm, rawFactor, Array.make]
  exact all ⟨slot.val, inside⟩

/-- Endpoint jump minus the exact signed periodic transport contribution. -/
def rationalResidual (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64) : ℚ :=
  rationalWord cell.last - rationalWord cell.first -
    rationalWord duration * rationalWord (rateWord rates 0) *
      (rationalWord (atWord cell 0) - rationalWord (atWord cell 1)) -
    rationalWord duration * rationalWord (rateWord rates 1) *
      (rationalWord (atWord cell 2) - rationalWord (atWord cell 1))

theorem terms_rational (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64) :
    ((termSlice cell rates duration).val.map rationalTerm).sum = rationalResidual cell rates duration := by
  have term : ∀ subtract first second third,
      rationalTerm (tripleTerm subtract first second third) =
        if subtract then -(rationalWord first * rationalWord second * rationalWord third)
        else rationalWord first * rationalWord second * rationalWord third := by intros; rfl
  simp only [termSlice, Array.to_slice, sourceTerms, Array.make, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, term, one_rational, Bool.false_eq_true, ↓reduceIte, one_mul, add_zero]
  unfold rationalResidual
  ring

theorem value_rational (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64) :
    (wordValue (termSlice cell rates duration) : ℚ) / 2 ^ 3222 = rationalResidual cell rates duration :=
  (TripleRow.value_denotes (termSlice cell rates duration)).trans (terms_rational cell rates duration)

/-- Admitted finite words produce an exact row with the existing 17-term capacity bound. -/
theorem evaluate_admitted (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64)
    (finite : WordsFinite cell rates duration) :
    ∃ row, reference.triple.evaluate (termSlice cell rates duration) = ok (.Ok row) ∧
      row.terms = termSlice cell rates duration ∧
      denote row.numerator = (wordValue (termSlice cell rates duration)).natAbs ∧
      (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2 ^ 3222 =
        rationalResidual cell rates duration ∧ denote row.numerator < 2 ^ 6299 := by
  obtain ⟨row, called, retained, magnitude, _, _, bound⟩ :=
    TripleRow.evaluate_admitted (termSlice cell rates duration) (terms_admitted cell rates duration finite)
  exact ⟨row, called, retained, magnitude,
    (TripleRow.successful_rational _ row called).trans (terms_rational cell rates duration), bound⟩

/-- A successful source row's unsigned numerator is its exact rational norm. -/
theorem successful_magnitude (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64)
    (row : Row) (actual : reference.triple.evaluate (termSlice cell rates duration) = ok (.Ok row)) :
    (denote row.numerator : ℚ) / 2 ^ 3222 = |rationalResidual cell rates duration| := by
  have magnitude := (TripleRow.successful_exact _ row actual).2.2.1
  have integer := congrArg (fun integer : Int => (integer : ℚ))
    (Int.natCast_natAbs (wordValue (termSlice cell rates duration)))
  have numerator : (denote row.numerator : ℚ) = |(wordValue (termSlice cell rates duration) : ℚ)| := by
    simpa only [magnitude, Int.cast_natCast, Int.cast_abs] using integer
  rw [← value_rational, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 3222), numerator]

/-- The actual assembly and evaluator calls produce the stated exact residual norm. -/
theorem residual_row (cell : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64)
    (finite : WordsFinite cell rates duration) :
    ∃ terms row, residual_terms cell rates duration = ok terms ∧ reference.triple.evaluate terms.to_slice = ok (.Ok row) ∧
      row.terms = terms.to_slice ∧ (denote row.numerator : ℚ) / 2 ^ 3222 =
        |rationalResidual cell rates duration| ∧ denote row.numerator < 2 ^ 6299 := by
  obtain ⟨row, called, retained, _, _, bound⟩ := evaluate_admitted cell rates duration finite
  exact ⟨sourceTerms cell rates duration, row, residual_terms_source cell rates duration, called,
    retained, successful_magnitude cell rates duration row called, bound⟩

private theorem add_row_call (sum : reference.Register 99#usize) (row : Row)
    (carry : Bool) (next : reference.Register 99#usize)
    (actual : reference.Register.overflowing_add sum row.numerator = ok (carry, next)) :
    add_row sum row = ok (if carry then (.Err (), sum) else (.Ok (), next)) := by
  cases carry <;> simp only [add_row, clone_spec, Row.impl.numerator, bind_tc_ok, actual] <;> rfl

private theorem addition_bounds {N : Std.Usize} (left right next : reference.Register N) (carry : Bool)
    (arithmetic : denote next + carry.toNat * radix ^ N.val = denote left + denote right) :
    (carry = false → denote next = denote left + denote right ∧ denote left + denote right < radix ^ N.val) ∧
    (carry = true → radix ^ N.val ≤ denote left + denote right) := by
  constructor
  · intro false_carry
    subst carry
    simp only [Bool.toNat_false, zero_mul, Nat.add_zero] at arithmetic
    exact ⟨arithmetic, arithmetic ▸ denote_bound next⟩
  · intro true_carry
    subst carry
    simp only [Bool.toNat_true, one_mul] at arithmetic
    exact arithmetic ▸ Nat.le_add_left (radix ^ N.val) (denote next)

/-- For every register input: exact addition on success, unchanged input on overflow. -/
theorem add_row_spec (sum : reference.Register 99#usize) (row : Row) :
    add_row sum row ⦃ returned => match returned.1 with
      | .Ok _ => denote returned.2 = denote sum + denote row.numerator ∧
          denote sum + denote row.numerator < radix ^ (99#usize).val
      | .Err _ => returned.2 = sum ∧ radix ^ (99#usize).val ≤ denote sum + denote row.numerator ⦄ := by
  obtain ⟨⟨carry, next⟩, called, arithmetic⟩ := spec_imp_exists (overflowing_add_spec sum row.numerator)
  have bounds := addition_bounds sum row.numerator next carry arithmetic
  have returned := add_row_call sum row carry next called
  rw [returned]
  cases carry with
  | false => exact bounds.1 rfl
  | true => exact ⟨rfl, bounds.2 rfl⟩

theorem add_row_exact (sum : reference.Register 99#usize) (row : Row)
    (fits : denote sum + denote row.numerator < radix ^ 99) :
    ∃ next, add_row sum row = ok (.Ok (), next) ∧ denote next = denote sum + denote row.numerator := by
  obtain ⟨next, called, arithmetic⟩ := overflowing_add_exact sum row.numerator fits
  exact ⟨next, add_row_call sum row false next called, arithmetic⟩

theorem add_row_refusal (sum : reference.Register 99#usize) (row : Row)
    (overflow : radix ^ (99#usize).val ≤ denote sum + denote row.numerator) :
    add_row sum row = ok (.Err (), sum) := by
  obtain ⟨⟨returned, next⟩, called, specification⟩ := spec_imp_exists (add_row_spec sum row)
  cases returned with
  | Ok result => exact False.elim (Nat.not_lt_of_ge overflow specification.2)
  | Err error =>
    have same : next = sum := specification.1
    subst next
    cases error
    exact called

/-- At most two endpoint rows per 64 cells fit, using the generic row bound. -/
theorem prefix_capacity (count : Nat) (within : count ≤ 128) :
    count * 2 ^ 6299 ≤ 2 ^ 6306 ∧ (2 ^ 6306 : Nat) < radix ^ 99 := by
  constructor
  · calc
      _ ≤ 128 * 2 ^ 6299 := Nat.mul_le_mul_right _ within
      _ = 2 ^ 6306 := by change 2 ^ 7 * 2 ^ 6299 = _; rw [← pow_add]
  · rw [TripleCapacity.register99_bits]
    exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem add_row_prefix (sum : reference.Register 99#usize) (row : Row) (count : Nat)
    (prior : denote sum ≤ count * 2 ^ 6299) (bounded : denote row.numerator < 2 ^ 6299)
    (within : count < 128) :
    ∃ next, add_row sum row = ok (.Ok (), next) ∧
      denote next = denote sum + denote row.numerator ∧ denote next < (count + 1) * 2 ^ 6299 ∧
      denote next < 2 ^ 6306 := by
  have updated : denote sum + denote row.numerator < (count + 1) * 2 ^ 6299 := by
    calc
      _ ≤ count * 2 ^ 6299 + denote row.numerator := Nat.add_le_add_right prior _
      _ < count * 2 ^ 6299 + 2 ^ 6299 := Nat.add_lt_add_left bounded _
      _ = _ := by ring
  have capacity := prefix_capacity (count + 1) (Nat.succ_le_of_lt within)
  obtain ⟨next, called, arithmetic⟩ := add_row_exact sum row (lt_trans (lt_of_lt_of_le updated capacity.1) capacity.2)
  exact ⟨next, called, arithmetic, arithmetic ▸ updated, arithmetic ▸ updated.trans_le capacity.1⟩

/-- A composition of actual helper successes, without a claim about an owning wrapper. -/
inductive AddsRows : reference.Register 99#usize → List Row → reference.Register 99#usize → Prop
  | nil (sum) : AddsRows sum [] sum
  | cons {sum next final row rows} : add_row sum row = ok (.Ok (), next) →
      AddsRows next rows final → AddsRows sum (row :: rows) final

private theorem remaining_prefix (count rest : Nat) (within : count + (rest + 1) ≤ 128) :
    count < 128 ∧ (count + 1) + rest ≤ 128 := by omega

/-- All admitted row magnitudes in a bounded prefix are accumulated exactly. -/
theorem add_rows_prefix (rows : List Row) (sum : reference.Register 99#usize) (count : Nat)
    (prior : denote sum ≤ count * 2 ^ 6299)
    (bounded : ∀ row ∈ rows, denote row.numerator < 2 ^ 6299)
    (within : count + rows.length ≤ 128) :
    ∃ final, AddsRows sum rows final ∧
      denote final = denote sum + (rows.map (fun row => denote row.numerator)).sum ∧
      denote final ≤ (count + rows.length) * 2 ^ 6299 := by
  induction rows generalizing sum count with
  | nil => exact ⟨sum, .nil sum, by simp, by simpa using prior⟩
  | cons row rows ih =>
    have counts := remaining_prefix count rows.length (by simpa only [List.length_cons] using within)
    obtain ⟨next, called, arithmetic, small, _⟩ := add_row_prefix sum row count prior
      (bounded row (by simp)) counts.1
    obtain ⟨final, composed, value, bound⟩ := ih next (count + 1) small.le
      (fun item member => bounded item (by simp [member])) counts.2
    exact ⟨final, .cons called composed, by simp only [List.map_cons, List.sum_cons]; rw [value, arithmetic, Nat.add_assoc],
      by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using bound⟩

theorem addsRows_value {sum final : reference.Register 99#usize} {rows : List Row}
    (actual : AddsRows sum rows final) :
    denote final = denote sum + (rows.map (fun row => denote row.numerator)).sum := by
  induction actual with
  | nil sum => simp
  | @cons sum next final row rows called _ ih =>
    have specification := add_row_spec sum row
    rw [called] at specification
    have value : denote next = denote sum + denote row.numerator := specification.1
    simp only [List.map_cons, List.sum_cons]
    rw [ih, value, Nat.add_assoc]

/-- Successful generic triple rows, including every source six-term row, fit a complete 128-row prefix. -/
theorem evaluated_rows_prefix (rows : List Row) (sum : reference.Register 99#usize)
    (zero : denote sum = 0) (within : rows.length ≤ 128)
    (evaluated : ∀ row ∈ rows, ∃ terms, reference.triple.evaluate terms = ok (.Ok row)) :
    ∃ final, AddsRows sum rows final ∧ denote final = (rows.map (fun row => denote row.numerator)).sum ∧
      denote final < 2 ^ 6306 := by
  have bounded : ∀ row ∈ rows, denote row.numerator < 2 ^ 6299 := by
    intro row member
    obtain ⟨terms, actual⟩ := evaluated row member
    exact (TripleRow.successful_exact terms row actual).2.2.2.2.2
  obtain ⟨final, actual, value, bound⟩ := add_rows_prefix rows sum 0 (by simp [zero]) bounded (by simpa only [Nat.zero_add] using within)
  rw [zero, Nat.zero_add] at value
  refine ⟨final, actual, value, ?_⟩
  rw [value]
  cases rows with
  | nil => simp only [List.map_nil, List.sum_nil]; positivity
  | cons row rows =>
    have strict := List.sum_lt_sum (fun row : Row => denote row.numerator) (fun _ => 2 ^ 6299)
      (fun item member => (bounded item member).le) ⟨row, by simp, bounded row (by simp)⟩
    have count : ((row :: rows).map (fun _ : Row => (2 ^ 6299 : Nat))).sum =
        (row :: rows).length * 2 ^ 6299 := by
      have all : ∀ values : List Row, (values.map (fun _ : Row => (2 ^ 6299 : Nat))).sum =
          values.length * 2 ^ 6299 := by
        intro values
        induction values with
        | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]
        | cons head tail prior =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, prior, Nat.add_mul, Nat.one_mul]
          exact Nat.add_comm _ _
      exact all (row :: rows)
    rw [count] at strict
    exact strict.trans_le (prefix_capacity (row :: rows).length within).1

/-- All 132 generated limb writes denote the shift modulo the target register. -/
theorem align_charge_loop_spec (sum : reference.Register 99#usize) (initial : Array Std.U64 132#usize) :
    align_charge_loop sum initial 0#usize ⦃ returned =>
      value returned.val 132 = denote sum * 2 ^ 1074 % radix ^ 132 ⦄ := by
  unfold align_charge_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 132 - index.val)
    (inv := fun (words, index) => index.val ≤ 132 ∧
      value words.val index.val = denote sum * 2 ^ 1074 % radix ^ index.val)
    (post := fun returned => value returned.val 132 = denote sum * 2 ^ 1074 % radix ^ 132)
    (body := fun (words, index) => align_charge_loop.body sum words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 132
    · have admitted : index < 132#usize := by simpa using inside
      obtain ⟨limb, read_eq, digit⟩ := spec_imp_exists (shifted_limb_spec sum 1074#usize index)
      change limb.val = denote sum * 2 ^ 1074 / radix ^ index.val % radix at digit
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by simpa using inside))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : align_charge_loop.body sum words index =
          ok (.cont (words.set index limb, next)) := by
        simp [align_charge_loop.body, admitted, read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ inside, arithmetic, digit, pow_succ radix index.val]
      rw [Nat.mul_comm (denote sum * 2 ^ 1074 / radix ^ index.val % radix) (radix ^ index.val)]
      exact (Nat.mod_mul (a := radix ^ index.val) (b := radix) (x := denote sum * 2 ^ 1074)).symm
    · have finished : ¬index < 132#usize := by simpa using inside
      have final_count : index.val = 132 := by omega
      simp only [align_charge_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using arithmetic
  · simp [value_zero, Nat.mod_one]

/-- Even an arbitrary full-width 99-limb input fits after the 1074-bit shift. -/
theorem alignment_capacity (sum : reference.Register 99#usize) :
    denote sum * 2 ^ 1074 < 2 ^ 7410 ∧ denote sum * 2 ^ 1074 < radix ^ 132 := by
  have small : denote sum * 2 ^ 1074 < 2 ^ 7410 := by
    calc
      _ < radix ^ 99 * 2 ^ 1074 := Nat.mul_lt_mul_of_pos_right (denote_bound sum) (by positivity)
      _ = 2 ^ 7410 := by rw [TripleCapacity.register99_bits, ← pow_add]
  refine ⟨small, small.trans_le ?_⟩
  change 2 ^ 7410 ≤ (2 ^ 64 : Nat) ^ 132
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem align_charge_exact (sum : reference.Register 99#usize) :
    ∃ charge, align_charge sum = ok charge ∧ denote charge = denote sum * 2 ^ 1074 ∧
      denote charge < 2 ^ 7410 := by
  obtain ⟨words, called, arithmetic⟩ := spec_imp_exists
    (align_charge_loop_spec sum (Array.repeat 132#usize 0#u64))
  have capacity := alignment_capacity sum
  rw [Nat.mod_eq_of_lt capacity.2] at arithmetic
  have value : denote (⟨words⟩ : reference.Register 132#usize) = denote sum * 2 ^ 1074 := arithmetic
  refine ⟨⟨words⟩, ?_, value, value ▸ capacity.1⟩
  simp only [align_charge, called, bind_tc_ok, reference.Register.from_limbs]

def radiusValue (charge : reference.Register 132#usize) : ℚ := (denote charge : ℚ) / 2 ^ 4297

private theorem lattice_scale (amount factor denominator : ℚ) (nonzero : factor ≠ 0) :
    amount * factor / (factor * denominator) = amount / denominator := by
  rw [mul_comm amount factor, mul_div_mul_left _ _ nonzero]

private theorem shifted_lattice (input output shift lattice : Nat)
    (actual : output = input * 2 ^ shift) :
    (output : ℚ) / 2 ^ (shift + lattice) = (input : ℚ) / 2 ^ lattice := by
  rw [actual, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  exact lattice_scale _ _ _ (pow_ne_zero _ (by norm_num))

private theorem half_lattice (amount : ℚ) (lattice : Nat) :
    amount / 2 ^ (lattice + 1) = (amount / 2 ^ lattice) / 2 := by
  rw [pow_succ, div_div]

/-- Halving the residual norms changes the lattice; it never truncates an odd numerator. -/
theorem align_charge_lattice (sum : reference.Register 99#usize) (charge : reference.Register 132#usize)
    (actual : align_charge sum = ok charge) :
    radiusValue charge = (denote sum : ℚ) / 2 ^ 3223 ∧
      radiusValue charge = ((denote sum : ℚ) / 2 ^ 3222) / 2 := by
  obtain ⟨returned, called, arithmetic, _⟩ := align_charge_exact sum
  rw [actual] at called
  cases called
  have shifted := shifted_lattice (denote sum) (denote charge) 1074 3223 arithmetic
  rw [show 1074 + 3223 = 4297 from rfl] at shifted
  have half := half_lattice (denote sum : ℚ) 3222
  rw [show 3222 + 1 = 3223 from rfl] at half
  exact ⟨shifted, shifted.trans half⟩

private def normAt (denominator : ℚ) (row : Row) : ℚ := (denote row.numerator : ℚ) / denominator

def rowNorm : Row → ℚ := normAt (2 ^ 3222)

private theorem natural_sum_lattice (values : List Nat) (denominator : ℚ) :
    (values.sum : ℚ) / denominator = (values.map (fun amount : Nat => (amount : ℚ) / denominator)).sum := by
  induction values with
  | nil => simp
  | cons amount values prior =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, prior]

private theorem sum_lattice (rows : List Row) (denominator : ℚ) :
    (((rows.map (fun row => denote row.numerator)).sum : Nat) : ℚ) / denominator =
      (rows.map (normAt denominator)).sum := by
  have lattice := natural_sum_lattice (rows.map (fun row => denote row.numerator)) denominator
  have functions : (fun row : Row => (denote row.numerator : ℚ) / denominator) = normAt denominator := by
    funext row
    rfl
  simp only [List.map_map, Function.comp_def] at lattice
  rw [functions] at lattice
  exact lattice

theorem rows_lattice (rows : List Row) :
    (((rows.map (fun row => denote row.numerator)).sum : Nat) : ℚ) / 2 ^ 3222 =
      (rows.map rowNorm).sum := sum_lattice rows (2 ^ 3222)

/-- Repeated source additions followed by actual alignment give half of the exact norm sum. -/
theorem composed_charge_lattice (rows : List Row) (initial final : reference.Register 99#usize)
    (charge : reference.Register 132#usize) (zero : denote initial = 0)
    (added : AddsRows initial rows final) (aligned : align_charge final = ok charge) :
    radiusValue charge = (rows.map rowNorm).sum / 2 := by
  have lattice := (align_charge_lattice final charge aligned).2
  rw [addsRows_value added, zero, Nat.zero_add, rows_lattice] at lattice
  exact lattice

/-- For two successful endpoint residual rows, the helper charge is their average norm. -/
theorem two_residual_norms (first last : CellWords) (rates : Array Std.U64 2#usize) (duration : Std.U64)
    (first_row last_row : Row) (initial middle final : reference.Register 99#usize)
    (charge : reference.Register 132#usize) (zero : denote initial = 0)
    (first_evaluated : reference.triple.evaluate (termSlice first rates duration) = ok (.Ok first_row))
    (last_evaluated : reference.triple.evaluate (termSlice last rates duration) = ok (.Ok last_row))
    (first_added : add_row initial first_row = ok (.Ok (), middle))
    (last_added : add_row middle last_row = ok (.Ok (), final))
    (aligned : align_charge final = ok charge) :
    radiusValue charge = (|rationalResidual first rates duration| + |rationalResidual last rates duration|) / 2 := by
  have added : AddsRows initial [first_row, last_row] final :=
    .cons first_added (.cons last_added (.nil final))
  have lattice := composed_charge_lattice [first_row, last_row] initial final charge zero added aligned
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rowNorm, normAt,
    successful_magnitude first rates duration first_row first_evaluated,
    successful_magnitude last rates duration last_row last_evaluated] using lattice


end Navier.SourceProofs.Arithmetic.PolygonCharge

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.oneWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.oneWord

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.arrayWord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.arrayWord

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.rateWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.rateWord

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.atWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.atWord

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.tripleTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.tripleTerm

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.sourceTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.sourceTerms

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.termSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.termSlice

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.residual_terms_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.residual_terms_source

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.one_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.one_finite

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.one_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.one_rational

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.WordsFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.WordsFinite

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.terms_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.terms_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.rationalResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.rationalResidual

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.terms_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.terms_rational

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.value_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.value_rational

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.evaluate_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.evaluate_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.successful_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.successful_magnitude

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.residual_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.residual_row

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_exact

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.prefix_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.prefix_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.add_row_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.AddsRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.AddsRows

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.add_rows_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.add_rows_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.addsRows_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.addsRows_value

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.evaluated_rows_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.evaluated_rows_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.align_charge_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.align_charge_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.alignment_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.alignment_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.align_charge_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.align_charge_exact

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.radiusValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.radiusValue

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.align_charge_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.align_charge_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.rowNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.rowNorm

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.rows_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.rows_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.composed_charge_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.composed_charge_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCharge.two_residual_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCharge.two_residual_norms
