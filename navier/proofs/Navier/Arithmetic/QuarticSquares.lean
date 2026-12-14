import Navier.Arithmetic.QuarticSquare
import Navier.Arithmetic.QuarticRow

/-!
The counted source accumulator stores exact squares of successfully evaluated
46-term quartic rows. Row validity comes from the actual evaluator, since the generated
row type by itself places no numerical restriction on its fields.
-/

open Aeneas Aeneas.Std Result WP NavierQuarticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.SourceProofs.Arithmetic.QuarticSquares

set_option autoImplicit false
set_option warningAsError true
set_option exponentiation.threshold 20000
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-- Only the actual successful evaluator establishes row validity. -/
def RowValid (row : reference.quartic.Row) : Prop :=
  reference.quartic.evaluate row.terms = ok (.Ok row)

theorem evaluated_valid (terms : Array reference.quartic.Term 46#usize) (row : reference.quartic.Row)
    (actual : reference.quartic.evaluate terms = ok (.Ok row)) : RowValid row := by
  have retained := (QuarticRow.successful_exact terms row actual).2.1
  simpa only [RowValid, retained] using actual

theorem evaluated_bound (row : reference.quartic.Row) (valid : RowValid row) :
    denote row.numerator < 2 ^ 8413 :=
  (QuarticRow.successful_exact row.terms row valid).2.2.2.2.2

def rowSquare (row : reference.quartic.Row) : Nat := denote row.numerator ^ 2

theorem row_square_exact (row : reference.quartic.Row) (valid : RowValid row) :
    rowSquare row = (QuarticRow.wordValue row.terms).natAbs ^ 2 := by
  exact congrArg (fun number : Nat => number ^ 2)
    (QuarticRow.successful_exact row.terms row valid).2.2.1

theorem evaluated_square_bound (row : reference.quartic.Row) (valid : RowValid row) :
    rowSquare row < 2 ^ 16826 := by
  have bounded := evaluated_bound row valid
  unfold rowSquare
  rw [pow_two]
  calc
    _ ≤ denote row.numerator * 2 ^ 8413 := Nat.mul_le_mul_left _ bounded.le
    _ < 2 ^ 8413 * 2 ^ 8413 :=
      Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

open QuarticCapacity

/-- The admitted count increment remains within the actual u64 limit. -/
theorem increment_total (count limit : Std.U64) (within : count.val < limit.val) :
    ∃ next, count + 1#u64 = ok next ∧ next.val = count.val + 1 ∧ next.val ≤ limit.val := by
  obtain ⟨next, called, arithmetic⟩ := spec_imp_exists
    (Std.U64.add_spec (x := count) (y := 1#u64) (by scalar_tac))
  have exact_count : next.val = count.val + 1 := by scalar_tac
  exact ⟨next, called, exact_count, by omega⟩

/-- A mathematical readout of the exact squares in a finite successful prefix. -/
def prefixNumerator (rows : List reference.quartic.Row) : Nat := (rows.map rowSquare).sum

private theorem mapped_sum_append_one {α : Type} (rows : List α) (square : α → Nat) (row : α) :
    ((rows ++ [row]).map square).sum = (rows.map square).sum + square row := by
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem prefix_append (rows : List reference.quartic.Row) (row : reference.quartic.Row) :
    prefixNumerator (rows ++ [row]) = prefixNumerator rows + rowSquare row :=
  mapped_sum_append_one rows rowSquare row

theorem prefix_words (rows : List reference.quartic.Row)
    (valid : ∀ row ∈ rows, RowValid row) :
    prefixNumerator rows =
      (rows.map (fun row => (QuarticRow.wordValue row.terms).natAbs ^ 2)).sum := by
  unfold prefixNumerator
  congr 1
  exact List.map_congr_left (fun row inside => row_square_exact row (valid row inside))

theorem prefix_bound (rows : List reference.quartic.Row)
    (valid : ∀ row ∈ rows, RowValid row) :
    prefixNumerator rows ≤ rows.length * 2 ^ 16826 := by
  induction rows with
  | nil => simp [prefixNumerator]
  | cons row rows prior =>
    have head := evaluated_square_bound row (valid row (by simp))
    have tail := prior (fun member inside => valid member (by simp [inside]))
    have updated := square_prefix_update tail head
    simpa only [prefixNumerator, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_comm] using updated.le

theorem prefix_strict_bound (rows : List reference.quartic.Row)
    (valid : ∀ row ∈ rows, RowValid row) (nonempty : rows ≠ []) :
    prefixNumerator rows < rows.length * 2 ^ 16826 := by
  cases rows with
  | nil => exact False.elim (nonempty rfl)
  | cons row rows =>
    have head := evaluated_square_bound row (valid row (by simp))
    have tail := prefix_bound rows (fun member inside => valid member (by simp [inside]))
    have updated := square_prefix_update tail head
    simpa only [prefixNumerator, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_comm] using updated

def rowValue (row : reference.quartic.Row) : ℚ :=
  (row.terms.val.map QuarticRow.rationalTerm).sum

theorem row_square_lattice (row : reference.quartic.Row) (valid : RowValid row) :
    (rowSquare row : ℚ) / 2 ^ 8592 = rowValue row ^ 2 := by
  have exact_value := QuarticRow.successful_rational row.terms row valid
  have squared := congrArg (fun number : ℚ => number * number) exact_value
  rw [div_mul_div_comm, ← pow_add] at squared
  cases negative : row.negative <;>
    simpa only [negative, Bool.false_eq_true, ↓reduceIte, neg_mul_neg,
      rowSquare, rowValue, Nat.cast_pow, pow_two, Nat.cast_mul,
      show 4296 + 4296 = 8592 from rfl] using squared

theorem prefix_lattice (rows : List reference.quartic.Row)
    (valid : ∀ row ∈ rows, RowValid row) :
    (prefixNumerator rows : ℚ) / 2 ^ 8592 = (rows.map (fun row => rowValue row ^ 2)).sum := by
  induction rows with
  | nil => simp [prefixNumerator]
  | cons row rows prior =>
    have head := row_square_lattice row (valid row (by simp))
    have tail := prior (fun member inside => valid member (by simp [inside]))
    simpa only [prefixNumerator, List.map_cons, List.sum_cons, Nat.cast_add,
      add_div, head] using congrArg (fun number => rowValue row ^ 2 + number) tail

theorem new_spec (limit : Std.U64) :
    reference.quartic_squares.RowSquares.new limit ⦃ state =>
      state.limit = limit ∧ state.count = 0#u64 ∧ denote state.numerator = 0 ⦄ := by
  unfold reference.quartic_squares.RowSquares.new
  rw [spec_ok]
  refine ⟨rfl, rfl, ?_⟩
  simpa only [denote, reference.Register.ZERO, UScalar.ofNatCore_val_eq] using
    (Navier.SourceProofs.Tolerance.value_repeat_zero 264 (by decide))

/-- The complete ordinary outcome of the actual transactional source call. -/
def PushOutcome (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (returned : core.result.Result Unit reference.quartic_squares.Error × reference.quartic_squares.RowSquares) : Prop :=
  match returned.1 with
  | .Ok _ => state.count.val < state.limit.val ∧ returned.2.limit = state.limit ∧
      returned.2.count.val = state.count.val + 1 ∧
      denote returned.2.numerator = denote state.numerator + rowSquare row
  | .Err .RowLimit => state.limit.val ≤ state.count.val ∧ returned.2 = state
  | .Err .Capacity => state.count.val < state.limit.val ∧
      radix ^ 264 ≤ denote state.numerator + rowSquare row ∧ returned.2 = state

theorem row_limit_refusal (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (exhausted : state.limit.val ≤ state.count.val) :
    reference.quartic_squares.RowSquares.push state row = ok (.Err .RowLimit, state) := by
  have refused : state.count >= state.limit := by scalar_tac
  simp only [reference.quartic_squares.RowSquares.push, if_pos refused]

theorem push_capacity_call (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (square next : reference.Register 264#usize)
    (within : state.count.val < state.limit.val)
    (squared : reference.quartic_square.square132 row.numerator = ok square)
    (added : reference.Register.overflowing_add state.numerator square = ok (true, next)) :
    reference.quartic_squares.RowSquares.push state row = ok (.Err .Capacity, state) := by
  have admitted : ¬state.count >= state.limit := by scalar_tac
  rw [QuarticShared.addition] at added
  simp! only [reference.quartic_squares.RowSquares.push, if_neg admitted,
    reference.quartic.Row.impl.numerator, bind_tc_ok, squared, QuarticShared.clone, QuarticShared.addition, clone_spec, added, ↓reduceIte]

theorem push_updated_call (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (square next : reference.Register 264#usize) (count : Std.U64)
    (within : state.count.val < state.limit.val)
    (squared : reference.quartic_square.square132 row.numerator = ok square)
    (added : reference.Register.overflowing_add state.numerator square = ok (false, next))
    (counted : state.count + 1#u64 = ok count) :
    reference.quartic_squares.RowSquares.push state row =
      ok (.Ok (), { state with numerator := next, count }) := by
  have admitted : ¬state.count >= state.limit := by scalar_tac
  rw [QuarticShared.addition] at added
  simp! only [reference.quartic_squares.RowSquares.push, if_neg admitted,
    reference.quartic.Row.impl.numerator, bind_tc_ok, squared, QuarticShared.clone, QuarticShared.addition, clone_spec, added, counted,
    Bool.false_eq_true, ↓reduceIte]

private theorem carry_true_bound (low left right modulus : Nat)
    (equation : low + true.toNat * modulus = left + right) : modulus ≤ left + right := by
  simp only [Bool.toNat_true, Nat.one_mul] at equation
  exact (Nat.le_add_left modulus low).trans_eq equation

private theorem carry_false_exact (low left right modulus : Nat)
    (equation : low + false.toNat * modulus = left + right) : low = left + right := by
  simpa only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] using equation

/-- Totality holds even for arbitrary generated fields. Both refusal branches
return the identical complete prior state, before any installed mutation. -/
theorem push_spec (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row) :
    reference.quartic_squares.RowSquares.push state row ⦃ returned => PushOutcome state row returned ⦄ := by
  by_cases exhausted : state.count >= state.limit
  · have within : state.limit.val ≤ state.count.val := by scalar_tac
    rw [row_limit_refusal state row within, spec_ok]
    exact ⟨within, rfl⟩
  · have admitted : state.count.val < state.limit.val := by scalar_tac
    obtain ⟨square, squared, square_exact, _⟩ := QuarticSquare.square132_total row.numerator
    have square_value : denote square = rowSquare row := by
      simpa only [rowSquare, pow_two] using square_exact
    obtain ⟨⟨carry, next⟩, added, addition⟩ := spec_imp_exists
      (overflowing_add_spec state.numerator square)
    change denote next + carry.toNat * radix ^ 264 = denote state.numerator + denote square at addition
    rw [square_value] at addition
    cases carry with
    | true =>
      have full := carry_true_bound (denote next) (denote state.numerator) (rowSquare row)
        (radix ^ 264) addition
      rw [push_capacity_call state row square next admitted squared added, spec_ok]
      exact ⟨admitted, full, rfl⟩
    | false =>
      obtain ⟨count, counted, count_exact, _⟩ := increment_total state.count state.limit admitted
      have total := carry_false_exact (denote next) (denote state.numerator) (rowSquare row)
        (radix ^ 264) addition
      rw [push_updated_call state row square next count admitted squared added counted, spec_ok]
      exact ⟨admitted, rfl, count_exact, total⟩

theorem push_total (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row) :
    ∃ result next, reference.quartic_squares.RowSquares.push state row = ok (result, next) ∧
      PushOutcome state row (result, next) := by
  obtain ⟨⟨result, next⟩, actual, outcome⟩ := spec_imp_exists (push_spec state row)
  exact ⟨result, next, actual, outcome⟩

/-- Refusal returns the complete prior state, including arbitrary-state carry. -/
theorem refused_context (state next : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (error : reference.quartic_squares.Error)
    (actual : reference.quartic_squares.RowSquares.push state row = ok (.Err error, next)) :
    next = state ∧
      (error = .RowLimit ∧ state.limit.val ≤ state.count.val ∨
        error = .Capacity ∧ state.count.val < state.limit.val ∧
          radix ^ 264 ≤ denote state.numerator + rowSquare row) := by
  have specification := push_spec state row
  rw [actual, spec_ok] at specification
  cases error with
  | RowLimit => exact ⟨specification.2, Or.inl ⟨rfl, specification.1⟩⟩
  | Capacity => exact ⟨specification.2.2, Or.inr ⟨rfl, specification.1, specification.2.1⟩⟩

theorem capacity_refusal (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (within : state.count.val < state.limit.val)
    (full : radix ^ 264 ≤ denote state.numerator + rowSquare row) :
    reference.quartic_squares.RowSquares.push state row = ok (.Err .Capacity, state) := by
  obtain ⟨result, next, actual, outcome⟩ := push_total state row
  cases result with
  | Ok success =>
    have bounded := denote_bound next.numerator
    have total := outcome.2.2.2
    have impossible : ¬radix ^ 264 ≤ denote next.numerator := by
      simpa only [show (264#usize : Std.Usize).val = 264 from rfl] using bounded.not_ge
    exact False.elim (impossible (total ▸ full))
  | Err error =>
    cases error with
    | RowLimit => exact False.elim (Nat.not_le_of_gt within outcome.1)
    | Capacity =>
      have retained : next = state := outcome.2.2
      rw [retained] at actual
      exact actual

/-- The weak numerical inequality includes the empty zero prefix. -/
def StateValid (state : reference.quartic_squares.RowSquares) : Prop :=
  state.count.val ≤ state.limit.val ∧
    denote state.numerator ≤ state.count.val * 2 ^ 16826

theorem admitted_capacity (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (prior : StateValid state) (valid : RowValid row)
    (within : state.count.val < state.limit.val) :
    denote state.numerator + rowSquare row < 2 ^ 16890 ∧
      denote state.numerator + rowSquare row < radix ^ 264 := by
  have next := square_prefix_update prior.2 (evaluated_square_bound row valid)
  have within_limit : state.count.val + 1 ≤ state.limit.val := by omega
  have budget := next.trans_le (Nat.mul_le_mul_right (2 ^ 16826) within_limit)
  exact ⟨budget.trans (counted_bound state.limit), budget.trans (counted_capacity state.limit)⟩

/-- An evaluated row appended within the reachable numerical budget updates
the actual source state exactly and returns no ordinary or outer failure. -/
theorem push_admitted (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (prior : StateValid state) (valid : RowValid row)
    (within : state.count.val < state.limit.val) :
    ∃ next, reference.quartic_squares.RowSquares.push state row = ok (.Ok (), next) ∧
      next.limit = state.limit ∧ next.count.val = state.count.val + 1 ∧
      denote next.numerator = denote state.numerator + rowSquare row ∧ StateValid next := by
  have capacity := admitted_capacity state row prior valid within
  obtain ⟨result, next, actual, outcome⟩ := push_total state row
  cases result with
  | Err error =>
    cases error with
    | RowLimit => exact False.elim (Nat.not_le_of_gt within outcome.1)
    | Capacity => exact False.elim (Nat.not_le_of_gt capacity.2 outcome.2.1)
  | Ok success =>
    cases success
    obtain ⟨_, limit, count, total⟩ := outcome
    refine ⟨next, actual, limit, count, total, ?_⟩
    constructor
    · rw [limit, count]
      omega
    · rw [total, count]
      exact (square_prefix_update prior.2 (evaluated_square_bound row valid)).le

theorem push_evaluated (state : reference.quartic_squares.RowSquares)
    (terms : Array reference.quartic.Term 46#usize) (row : reference.quartic.Row)
    (prior : StateValid state) (evaluated : reference.quartic.evaluate terms = ok (.Ok row))
    (within : state.count.val < state.limit.val) :
    ∃ next, reference.quartic_squares.RowSquares.push state row = ok (.Ok (), next) ∧
      next.limit = state.limit ∧ next.count.val = state.count.val + 1 ∧
      denote next.numerator = denote state.numerator + (QuarticRow.wordValue terms).natAbs ^ 2 ∧
      StateValid next := by
  obtain ⟨next, actual, limit, count, total, valid⟩ :=
    push_admitted state row prior (evaluated_valid terms row evaluated) within
  have magnitude := (QuarticRow.successful_exact terms row evaluated).2.2.1
  exact ⟨next, actual, limit, count, by simpa only [rowSquare, magnitude] using total, valid⟩

/-- Each edge is an actual successful source call on an actually evaluated row. -/
inductive Reachable (limit : Std.U64) : List reference.quartic.Row → reference.quartic_squares.RowSquares → Prop
  | new (state : reference.quartic_squares.RowSquares)
      (actual : reference.quartic_squares.RowSquares.new limit = ok state) : Reachable limit [] state
  | push {rows : List reference.quartic.Row} {state next : reference.quartic_squares.RowSquares}
      {row : reference.quartic.Row} (prior : Reachable limit rows state) (valid : RowValid row)
      (actual : reference.quartic_squares.RowSquares.push state row = ok (.Ok (), next)) :
      Reachable limit (rows ++ [row]) next

def PrefixExact (limit : Std.U64) (rows : List reference.quartic.Row)
    (state : reference.quartic_squares.RowSquares) : Prop :=
  state.limit = limit ∧ state.count.val = rows.length ∧
    denote state.numerator = prefixNumerator rows ∧ rows.length ≤ limit.val ∧
    ∀ row ∈ rows, RowValid row

theorem reachable_exact (limit : Std.U64) (rows : List reference.quartic.Row)
    (state : reference.quartic_squares.RowSquares) (history : Reachable limit rows state) :
    PrefixExact limit rows state := by
  induction history with
  | new initial actual =>
    have specification := new_spec limit
    rw [actual, spec_ok] at specification
    obtain ⟨retained, count, total⟩ := specification
    refine ⟨retained, ?_, ?_, Nat.zero_le _, ?_⟩
    · rw [count]
      rfl
    · simpa only [prefixNumerator, List.map_nil, List.sum_nil] using total
    · intro row inside
      cases inside
  | @push rows state next row prior valid actual induction =>
    have specification := push_spec state row
    rw [actual, spec_ok] at specification
    obtain ⟨admitted, next_limit, next_count, next_total⟩ := specification
    obtain ⟨retained, count, total, _, rows_valid⟩ := induction
    have room : rows.length < limit.val := by simpa only [count, retained] using admitted
    refine ⟨next_limit.trans retained, ?_, ?_, ?_, ?_⟩
    · rw [next_count, count, List.length_append, List.length_singleton]
    · rw [next_total, total, prefix_append]
    · simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt room
    · intro member inside
      rcases List.mem_append.mp inside with earlier | last
      · exact rows_valid member earlier
      · have same : member = row := by simpa only [List.mem_singleton] using last
        subst member
        exact valid

theorem reachable_valid (limit : Std.U64) (rows : List reference.quartic.Row)
    (state : reference.quartic_squares.RowSquares) (history : Reachable limit rows state) : StateValid state := by
  obtain ⟨retained, count, total, within, valid⟩ := reachable_exact limit rows state history
  constructor
  · simpa only [retained, count] using within
  · rw [total, count]
    exact prefix_bound rows valid

theorem reachable_bounds (limit : Std.U64) (rows : List reference.quartic.Row)
    (state : reference.quartic_squares.RowSquares) (history : Reachable limit rows state) :
    state.count.val ≤ state.limit.val ∧
      denote state.numerator ≤ state.count.val * 2 ^ 16826 ∧
      denote state.numerator < 2 ^ 16890 ∧ denote state.numerator < radix ^ 264 ∧
      (0 < state.count.val → denote state.numerator < state.count.val * 2 ^ 16826) := by
  have valid := reachable_valid limit rows state history
  refine ⟨valid.1, valid.2, valid.2.trans_lt (counted_bound state.count),
    valid.2.trans_lt (counted_capacity state.count), ?_⟩
  intro positive
  obtain ⟨_, count, total, _, rows_valid⟩ := reachable_exact limit rows state history
  have nonempty : rows ≠ [] := by
    intro empty
    rw [empty] at count
    simp only [List.length_nil] at count
    omega
  rw [total, count]
  exact prefix_strict_bound rows rows_valid nonempty

theorem reachable_zero (limit : Std.U64) (rows : List reference.quartic.Row)
    (state : reference.quartic_squares.RowSquares) (history : Reachable limit rows state)
    (empty : state.count.val = 0) : denote state.numerator = 0 := by
  have bound := (reachable_valid limit rows state history).2
  rw [empty, Nat.zero_mul] at bound
  exact Nat.eq_zero_of_le_zero bound

theorem reachable_lattice (limit : Std.U64) (rows : List reference.quartic.Row)
    (state : reference.quartic_squares.RowSquares) (history : Reachable limit rows state) :
    denote state.numerator =
      (rows.map (fun row => (QuarticRow.wordValue row.terms).natAbs ^ 2)).sum ∧
      (denote state.numerator : ℚ) / 2 ^ 8592 = (rows.map (fun row => rowValue row ^ 2)).sum := by
  obtain ⟨_, _, total, _, valid⟩ := reachable_exact limit rows state history
  rw [total]
  exact ⟨prefix_words rows valid, prefix_lattice rows valid⟩

theorem reachable_capacity_excluded (limit : Std.U64) (rows : List reference.quartic.Row)
    (state next : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (history : Reachable limit rows state) (valid : RowValid row) :
    reference.quartic_squares.RowSquares.push state row ≠ ok (.Err .Capacity, next) := by
  intro actual
  have specification := push_spec state row
  rw [actual, spec_ok] at specification
  have room : state.count.val < state.limit.val := specification.1
  have capacity := (admitted_capacity state row (reachable_valid limit rows state history) valid room).2
  exact Nat.not_le_of_gt capacity specification.2.1

theorem counted_refusal (limit : Std.U64) (rows : List reference.quartic.Row)
    (state : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (history : Reachable limit rows state) (full : state.count.val = limit.val) :
    reference.quartic_squares.RowSquares.push state row = ok (.Err .RowLimit, state) := by
  have retained := (reachable_exact limit rows state history).1
  apply row_limit_refusal state row
  rw [retained, full]

theorem reachable_refusal (limit : Std.U64) (rows : List reference.quartic.Row)
    (state next : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (error : reference.quartic_squares.Error) (history : Reachable limit rows state) (valid : RowValid row)
    (actual : reference.quartic_squares.RowSquares.push state row = ok (.Err error, next)) :
    error = .RowLimit ∧ next = state ∧ state.count = state.limit := by
  cases error with
  | Capacity => exact False.elim (reachable_capacity_excluded limit rows state next row history valid actual)
  | RowLimit =>
    have specification := push_spec state row
    rw [actual, spec_ok] at specification
    have within := (reachable_valid limit rows state history).1
    have exhausted : state.limit.val ≤ state.count.val := specification.1
    have same : state.count = state.limit := by scalar_tac
    exact ⟨rfl, specification.2, same⟩

theorem reachable_after_refusal (limit : Std.U64) (rows : List reference.quartic.Row)
    (state next : reference.quartic_squares.RowSquares) (row : reference.quartic.Row)
    (error : reference.quartic_squares.Error) (history : Reachable limit rows state)
    (actual : reference.quartic_squares.RowSquares.push state row = ok (.Err error, next)) :
    Reachable limit rows next := by
  have retained := (refused_context state next row error actual).1
  rw [retained]
  exact history

end Navier.SourceProofs.Arithmetic.QuarticSquares
