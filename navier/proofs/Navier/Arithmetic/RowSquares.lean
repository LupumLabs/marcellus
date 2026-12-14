import Navier.Arithmetic.Square
import Navier.Arithmetic.TripleRow

/-!
The counted source accumulator stores exact squares of successfully evaluated
triple rows. Row validity comes from the actual evaluator, since the generated
row type by itself places no numerical restriction on its fields.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.SourceProofs.Arithmetic.RowSquares

set_option autoImplicit false
set_option warningAsError true
set_option exponentiation.threshold 16384
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-- Only the actual successful evaluator establishes row validity. -/
def RowValid (row : reference.triple.Row) : Prop :=
  reference.triple.evaluate row.terms = ok (.Ok row)

theorem evaluated_valid (terms : Slice reference.triple.Term) (row : reference.triple.Row)
    (actual : reference.triple.evaluate terms = ok (.Ok row)) : RowValid row := by
  have retained := (TripleRow.successful_exact terms row actual).2.1
  simpa only [RowValid, retained] using actual

theorem evaluated_bound (row : reference.triple.Row) (valid : RowValid row) :
    denote row.numerator < 2 ^ 6299 :=
  (TripleRow.successful_exact row.terms row valid).2.2.2.2.2

def rowSquare (row : reference.triple.Row) : Nat := denote row.numerator ^ 2

theorem row_square_exact (row : reference.triple.Row) (valid : RowValid row) :
    rowSquare row = (TripleRow.wordValue row.terms).natAbs ^ 2 := by
  exact congrArg (fun number : Nat => number ^ 2)
    (TripleRow.successful_exact row.terms row valid).2.2.1

theorem evaluated_square_bound (row : reference.triple.Row) (valid : RowValid row) :
    rowSquare row < 2 ^ 12598 := by
  have bounded := evaluated_bound row valid
  unfold rowSquare
  rw [pow_two]
  calc
    _ ≤ denote row.numerator * 2 ^ 6299 := Nat.mul_le_mul_left _ bounded.le
    _ < 2 ^ 6299 * 2 ^ 6299 :=
      Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem register198_bits : radix ^ 198 = 2 ^ 12672 := by
  change (2 ^ 64 : Nat) ^ 198 = 2 ^ 12672
  rw [← pow_mul]

theorem counted_bound (count : Std.U64) : count.val * 2 ^ 12598 < 2 ^ 12662 := by
  have bounded : count.val < 2 ^ 64 := count.bv.isLt
  calc
    _ < 2 ^ 64 * 2 ^ 12598 :=
      Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem counted_capacity (count : Std.U64) : count.val * 2 ^ 12598 < radix ^ 198 := by
  apply (counted_bound count).trans
  rw [register198_bits]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- The admitted count increment remains within the actual u64 limit. -/
theorem increment_total (count limit : Std.U64) (within : count.val < limit.val) :
    ∃ next, count + 1#u64 = ok next ∧ next.val = count.val + 1 ∧ next.val ≤ limit.val := by
  obtain ⟨next, called, arithmetic⟩ := spec_imp_exists
    (Std.U64.add_spec (x := count) (y := 1#u64) (by scalar_tac))
  have exact_count : next.val = count.val + 1 := by scalar_tac
  exact ⟨next, called, exact_count, by omega⟩

theorem prefix_update_bound {total square count : Nat}
    (prior : total ≤ count * 2 ^ 12598) (next : square < 2 ^ 12598) :
    total + square < (count + 1) * 2 ^ 12598 := by
  calc
    _ < count * 2 ^ 12598 + 2 ^ 12598 := Nat.add_lt_add_of_le_of_lt prior next
    _ = _ := by rw [Nat.add_mul, Nat.one_mul]

/-- A mathematical readout of the exact squares in a finite successful prefix. -/
def prefixNumerator (rows : List reference.triple.Row) : Nat := (rows.map rowSquare).sum

private theorem mapped_sum_append_one {α : Type} (rows : List α) (square : α → Nat) (row : α) :
    ((rows ++ [row]).map square).sum = (rows.map square).sum + square row := by
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem prefix_append (rows : List reference.triple.Row) (row : reference.triple.Row) :
    prefixNumerator (rows ++ [row]) = prefixNumerator rows + rowSquare row :=
  mapped_sum_append_one rows rowSquare row

theorem prefix_words (rows : List reference.triple.Row)
    (valid : ∀ row ∈ rows, RowValid row) :
    prefixNumerator rows =
      (rows.map (fun row => (TripleRow.wordValue row.terms).natAbs ^ 2)).sum := by
  unfold prefixNumerator
  congr 1
  exact List.map_congr_left (fun row inside => row_square_exact row (valid row inside))

theorem prefix_bound (rows : List reference.triple.Row)
    (valid : ∀ row ∈ rows, RowValid row) :
    prefixNumerator rows ≤ rows.length * 2 ^ 12598 := by
  induction rows with
  | nil => simp [prefixNumerator]
  | cons row rows prior =>
    have head := evaluated_square_bound row (valid row (by simp))
    have tail := prior (fun member inside => valid member (by simp [inside]))
    have updated := prefix_update_bound tail head
    simpa only [prefixNumerator, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_comm] using updated.le

theorem prefix_strict_bound (rows : List reference.triple.Row)
    (valid : ∀ row ∈ rows, RowValid row) (nonempty : rows ≠ []) :
    prefixNumerator rows < rows.length * 2 ^ 12598 := by
  cases rows with
  | nil => exact False.elim (nonempty rfl)
  | cons row rows =>
    have head := evaluated_square_bound row (valid row (by simp))
    have tail := prefix_bound rows (fun member inside => valid member (by simp [inside]))
    have updated := prefix_update_bound tail head
    simpa only [prefixNumerator, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_comm] using updated

def rowValue (row : reference.triple.Row) : ℚ :=
  (row.terms.val.map TripleRow.rationalTerm).sum

theorem row_square_lattice (row : reference.triple.Row) (valid : RowValid row) :
    (rowSquare row : ℚ) / 2 ^ 6444 = rowValue row ^ 2 := by
  have exact_value := TripleRow.successful_rational row.terms row valid
  have squared := congrArg (fun number : ℚ => number * number) exact_value
  rw [div_mul_div_comm, ← pow_add] at squared
  cases negative : row.negative <;>
    simpa only [negative, Bool.false_eq_true, ↓reduceIte, neg_mul_neg,
      rowSquare, rowValue, Nat.cast_pow, pow_two, Nat.cast_mul,
      show 3222 + 3222 = 6444 from rfl] using squared

theorem prefix_lattice (rows : List reference.triple.Row)
    (valid : ∀ row ∈ rows, RowValid row) :
    (prefixNumerator rows : ℚ) / 2 ^ 6444 = (rows.map (fun row => rowValue row ^ 2)).sum := by
  induction rows with
  | nil => simp [prefixNumerator]
  | cons row rows prior =>
    have head := row_square_lattice row (valid row (by simp))
    have tail := prior (fun member inside => valid member (by simp [inside]))
    simpa only [prefixNumerator, List.map_cons, List.sum_cons, Nat.cast_add,
      add_div, head] using congrArg (fun number => rowValue row ^ 2 + number) tail

theorem new_spec (limit : Std.U64) :
    reference.squares.RowSquares.new limit ⦃ state =>
      state.limit = limit ∧ state.count = 0#u64 ∧ denote state.numerator = 0 ⦄ := by
  unfold reference.squares.RowSquares.new
  rw [spec_ok]
  refine ⟨rfl, rfl, ?_⟩
  simpa only [denote, reference.Register.ZERO, UScalar.ofNatCore_val_eq] using
    (Navier.SourceProofs.Tolerance.value_repeat_zero 198 (by decide))

theorem getters_retain (state : reference.squares.RowSquares) :
    reference.squares.RowSquares.impl.count state = ok state.count ∧
      reference.squares.RowSquares.impl.limit state = ok state.limit ∧
      reference.squares.RowSquares.impl.numerator state = ok state.numerator :=
  ⟨rfl, rfl, rfl⟩

/-- The complete ordinary outcome of the actual transactional source call. -/
def PushOutcome (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (returned : core.result.Result Unit reference.squares.Error × reference.squares.RowSquares) : Prop :=
  match returned.1 with
  | .Ok _ => state.count.val < state.limit.val ∧ returned.2.limit = state.limit ∧
      returned.2.count.val = state.count.val + 1 ∧
      denote returned.2.numerator = denote state.numerator + rowSquare row
  | .Err .RowLimit => state.limit.val ≤ state.count.val ∧ returned.2 = state
  | .Err .Capacity => state.count.val < state.limit.val ∧
      radix ^ 198 ≤ denote state.numerator + rowSquare row ∧ returned.2 = state

theorem row_limit_refusal (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (exhausted : state.limit.val ≤ state.count.val) :
    reference.squares.RowSquares.push state row = ok (.Err .RowLimit, state) := by
  have refused : state.count >= state.limit := by scalar_tac
  simp only [reference.squares.RowSquares.push, if_pos refused]

theorem push_capacity_call (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (square next : reference.Register 198#usize)
    (within : state.count.val < state.limit.val)
    (squared : reference.square.square99 row.numerator = ok square)
    (added : reference.Register.overflowing_add state.numerator square = ok (true, next)) :
    reference.squares.RowSquares.push state row = ok (.Err .Capacity, state) := by
  have admitted : ¬state.count >= state.limit := by scalar_tac
  simp! only [reference.squares.RowSquares.push, if_neg admitted,
    reference.triple.Row.impl.numerator, bind_tc_ok, squared, clone_spec, added, ↓reduceIte]

theorem push_updated_call (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (square next : reference.Register 198#usize) (count : Std.U64)
    (within : state.count.val < state.limit.val)
    (squared : reference.square.square99 row.numerator = ok square)
    (added : reference.Register.overflowing_add state.numerator square = ok (false, next))
    (counted : state.count + 1#u64 = ok count) :
    reference.squares.RowSquares.push state row =
      ok (.Ok (), { state with numerator := next, count }) := by
  have admitted : ¬state.count >= state.limit := by scalar_tac
  simp! only [reference.squares.RowSquares.push, if_neg admitted,
    reference.triple.Row.impl.numerator, bind_tc_ok, squared, clone_spec, added, counted,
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
theorem push_spec (state : reference.squares.RowSquares) (row : reference.triple.Row) :
    reference.squares.RowSquares.push state row ⦃ returned => PushOutcome state row returned ⦄ := by
  by_cases exhausted : state.count >= state.limit
  · have within : state.limit.val ≤ state.count.val := by scalar_tac
    rw [row_limit_refusal state row within, spec_ok]
    exact ⟨within, rfl⟩
  · have admitted : state.count.val < state.limit.val := by scalar_tac
    obtain ⟨square, squared, square_exact, _⟩ := Square.square99_total row.numerator
    have square_value : denote square = rowSquare row := by
      simpa only [rowSquare, pow_two] using square_exact
    obtain ⟨⟨carry, next⟩, added, addition⟩ := spec_imp_exists
      (overflowing_add_spec state.numerator square)
    change denote next + carry.toNat * radix ^ 198 = denote state.numerator + denote square at addition
    rw [square_value] at addition
    cases carry with
    | true =>
      have full := carry_true_bound (denote next) (denote state.numerator) (rowSquare row)
        (radix ^ 198) addition
      rw [push_capacity_call state row square next admitted squared added, spec_ok]
      exact ⟨admitted, full, rfl⟩
    | false =>
      obtain ⟨count, counted, count_exact, _⟩ := increment_total state.count state.limit admitted
      have total := carry_false_exact (denote next) (denote state.numerator) (rowSquare row)
        (radix ^ 198) addition
      rw [push_updated_call state row square next count admitted squared added counted, spec_ok]
      exact ⟨admitted, rfl, count_exact, total⟩

theorem push_total (state : reference.squares.RowSquares) (row : reference.triple.Row) :
    ∃ result next, reference.squares.RowSquares.push state row = ok (result, next) ∧
      PushOutcome state row (result, next) := by
  obtain ⟨⟨result, next⟩, actual, outcome⟩ := spec_imp_exists (push_spec state row)
  exact ⟨result, next, actual, outcome⟩

/-- The source row is an immutable borrowed input. Its complete readouts are
retained through either ordinary result, including an arbitrary-state carry. -/
theorem push_input_retain (state : reference.squares.RowSquares) (row : reference.triple.Row) :
    reference.squares.RowSquares.push state row ⦃ returned =>
      PushOutcome state row returned ∧
        reference.triple.Row.impl.terms row = ok row.terms ∧
        reference.triple.Row.impl.negative row = ok row.negative ∧
        reference.triple.Row.impl.numerator row = ok row.numerator ⦄ := by
  obtain ⟨returned, actual, outcome⟩ := spec_imp_exists (push_spec state row)
  rw [actual, spec_ok]
  exact ⟨outcome, TripleRow.getters_retain row⟩

theorem refused_context (state next : reference.squares.RowSquares) (row : reference.triple.Row)
    (error : reference.squares.Error)
    (actual : reference.squares.RowSquares.push state row = ok (.Err error, next)) :
    next = state ∧
      (error = .RowLimit ∧ state.limit.val ≤ state.count.val ∨
        error = .Capacity ∧ state.count.val < state.limit.val ∧
          radix ^ 198 ≤ denote state.numerator + rowSquare row) ∧
      reference.triple.Row.impl.terms row = ok row.terms ∧
      reference.triple.Row.impl.negative row = ok row.negative ∧
      reference.triple.Row.impl.numerator row = ok row.numerator := by
  have specification := push_input_retain state row
  rw [actual, spec_ok] at specification
  obtain ⟨outcome, input⟩ := specification
  cases error with
  | RowLimit => exact ⟨outcome.2, Or.inl ⟨rfl, outcome.1⟩, input⟩
  | Capacity => exact ⟨outcome.2.2, Or.inr ⟨rfl, outcome.1, outcome.2.1⟩, input⟩

theorem capacity_refusal (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (within : state.count.val < state.limit.val)
    (full : radix ^ 198 ≤ denote state.numerator + rowSquare row) :
    reference.squares.RowSquares.push state row = ok (.Err .Capacity, state) := by
  obtain ⟨result, next, actual, outcome⟩ := push_total state row
  cases result with
  | Ok success =>
    have bounded := denote_bound next.numerator
    have total := outcome.2.2.2
    have impossible : ¬radix ^ 198 ≤ denote next.numerator := by
      simpa only [show (198#usize : Std.Usize).val = 198 from rfl] using bounded.not_ge
    exact False.elim (impossible (total ▸ full))
  | Err error =>
    cases error with
    | RowLimit => exact False.elim (Nat.not_le_of_gt within outcome.1)
    | Capacity =>
      have retained : next = state := outcome.2.2
      rw [retained] at actual
      exact actual

/-- The weak numerical inequality includes the empty zero prefix. -/
def StateValid (state : reference.squares.RowSquares) : Prop :=
  state.count.val ≤ state.limit.val ∧
    denote state.numerator ≤ state.count.val * 2 ^ 12598

theorem admitted_capacity (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (prior : StateValid state) (valid : RowValid row)
    (within : state.count.val < state.limit.val) :
    denote state.numerator + rowSquare row < 2 ^ 12662 ∧
      denote state.numerator + rowSquare row < radix ^ 198 := by
  have next := prefix_update_bound prior.2 (evaluated_square_bound row valid)
  have within_limit : state.count.val + 1 ≤ state.limit.val := by omega
  have budget := next.trans_le (Nat.mul_le_mul_right (2 ^ 12598) within_limit)
  exact ⟨budget.trans (counted_bound state.limit), budget.trans (counted_capacity state.limit)⟩

/-- An evaluated row appended within the reachable numerical budget updates
the actual source state exactly and returns no ordinary or outer failure. -/
theorem push_admitted (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (prior : StateValid state) (valid : RowValid row)
    (within : state.count.val < state.limit.val) :
    ∃ next, reference.squares.RowSquares.push state row = ok (.Ok (), next) ∧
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
      exact (prefix_update_bound prior.2 (evaluated_square_bound row valid)).le

theorem push_evaluated (state : reference.squares.RowSquares)
    (terms : Slice reference.triple.Term) (row : reference.triple.Row)
    (prior : StateValid state) (evaluated : reference.triple.evaluate terms = ok (.Ok row))
    (within : state.count.val < state.limit.val) :
    ∃ next, reference.squares.RowSquares.push state row = ok (.Ok (), next) ∧
      next.limit = state.limit ∧ next.count.val = state.count.val + 1 ∧
      denote next.numerator = denote state.numerator + (TripleRow.wordValue terms).natAbs ^ 2 ∧
      StateValid next := by
  obtain ⟨next, actual, limit, count, total, valid⟩ :=
    push_admitted state row prior (evaluated_valid terms row evaluated) within
  have magnitude := (TripleRow.successful_exact terms row evaluated).2.2.1
  exact ⟨next, actual, limit, count, by simpa only [rowSquare, magnitude] using total, valid⟩

/-- Each edge is an actual successful source call on an actually evaluated row. -/
inductive Reachable (limit : Std.U64) : List reference.triple.Row → reference.squares.RowSquares → Prop
  | new (state : reference.squares.RowSquares)
      (actual : reference.squares.RowSquares.new limit = ok state) : Reachable limit [] state
  | push {rows : List reference.triple.Row} {state next : reference.squares.RowSquares}
      {row : reference.triple.Row} (prior : Reachable limit rows state) (valid : RowValid row)
      (actual : reference.squares.RowSquares.push state row = ok (.Ok (), next)) :
      Reachable limit (rows ++ [row]) next

def PrefixExact (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) : Prop :=
  state.limit = limit ∧ state.count.val = rows.length ∧
    denote state.numerator = prefixNumerator rows ∧ rows.length ≤ limit.val ∧
    ∀ row ∈ rows, RowValid row

theorem reachable_exact (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) (history : Reachable limit rows state) :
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

theorem reachable_valid (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) (history : Reachable limit rows state) : StateValid state := by
  obtain ⟨retained, count, total, within, valid⟩ := reachable_exact limit rows state history
  constructor
  · simpa only [retained, count] using within
  · rw [total, count]
    exact prefix_bound rows valid

theorem reachable_bounds (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) (history : Reachable limit rows state) :
    state.count.val ≤ state.limit.val ∧
      denote state.numerator ≤ state.count.val * 2 ^ 12598 ∧
      denote state.numerator < 2 ^ 12662 ∧ denote state.numerator < radix ^ 198 ∧
      (0 < state.count.val → denote state.numerator < state.count.val * 2 ^ 12598) := by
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

theorem reachable_zero (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) (history : Reachable limit rows state)
    (empty : state.count.val = 0) : denote state.numerator = 0 := by
  have bound := (reachable_valid limit rows state history).2
  rw [empty, Nat.zero_mul] at bound
  exact Nat.eq_zero_of_le_zero bound

theorem reachable_lattice (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) (history : Reachable limit rows state) :
    denote state.numerator =
      (rows.map (fun row => (TripleRow.wordValue row.terms).natAbs ^ 2)).sum ∧
      (denote state.numerator : ℚ) / 2 ^ 6444 = (rows.map (fun row => rowValue row ^ 2)).sum := by
  obtain ⟨_, _, total, _, valid⟩ := reachable_exact limit rows state history
  rw [total]
  exact ⟨prefix_words rows valid, prefix_lattice rows valid⟩

theorem reachable_capacity_excluded (limit : Std.U64) (rows : List reference.triple.Row)
    (state next : reference.squares.RowSquares) (row : reference.triple.Row)
    (history : Reachable limit rows state) (valid : RowValid row) :
    reference.squares.RowSquares.push state row ≠ ok (.Err .Capacity, next) := by
  intro actual
  have specification := push_spec state row
  rw [actual, spec_ok] at specification
  have room : state.count.val < state.limit.val := specification.1
  have capacity := (admitted_capacity state row (reachable_valid limit rows state history) valid room).2
  exact Nat.not_le_of_gt capacity specification.2.1

theorem counted_refusal (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) (row : reference.triple.Row)
    (history : Reachable limit rows state) (full : state.count.val = limit.val) :
    reference.squares.RowSquares.push state row = ok (.Err .RowLimit, state) := by
  have retained := (reachable_exact limit rows state history).1
  apply row_limit_refusal state row
  rw [retained, full]

theorem reachable_refusal (limit : Std.U64) (rows : List reference.triple.Row)
    (state next : reference.squares.RowSquares) (row : reference.triple.Row)
    (error : reference.squares.Error) (history : Reachable limit rows state) (valid : RowValid row)
    (actual : reference.squares.RowSquares.push state row = ok (.Err error, next)) :
    error = .RowLimit ∧ next = state ∧ state.count = state.limit ∧
      reference.triple.Row.impl.terms row = ok row.terms ∧
      reference.triple.Row.impl.negative row = ok row.negative ∧
      reference.triple.Row.impl.numerator row = ok row.numerator := by
  cases error with
  | Capacity => exact False.elim (reachable_capacity_excluded limit rows state next row history valid actual)
  | RowLimit =>
    have specification := push_spec state row
    rw [actual, spec_ok] at specification
    have within := (reachable_valid limit rows state history).1
    have exhausted : state.limit.val ≤ state.count.val := specification.1
    have same : state.count = state.limit := by scalar_tac
    exact ⟨rfl, specification.2, same, TripleRow.getters_retain row⟩

theorem reachable_after_refusal (limit : Std.U64) (rows : List reference.triple.Row)
    (state next : reference.squares.RowSquares) (row : reference.triple.Row)
    (error : reference.squares.Error) (history : Reachable limit rows state)
    (actual : reference.squares.RowSquares.push state row = ok (.Err error, next)) :
    Reachable limit rows next := by
  have retained := (refused_context state next row error actual).1
  rw [retained]
  exact history

/-- A finite list within the count limit can be traversed by actual admitted
source calls. Zero and repeated rows still consume one count apiece. -/
theorem extend_prefix (limit : Std.U64) (rows : List reference.triple.Row)
    (state : reference.squares.RowSquares) (history : Reachable limit rows state)
    (more : List reference.triple.Row) (valid : ∀ row ∈ more, RowValid row)
    (within : rows.length + more.length ≤ limit.val) :
    ∃ next, Reachable limit (rows ++ more) next := by
  induction more generalizing rows state with
  | nil => exact ⟨state, by simpa only [List.append_nil] using history⟩
  | cons row more induction =>
    have head := valid row (by simp)
    have tail : ∀ member ∈ more, RowValid member := fun member inside => valid member (by simp [inside])
    obtain ⟨retained, count, _, _, _⟩ := reachable_exact limit rows state history
    have room : state.count.val < state.limit.val := by
      rw [count, retained]
      simp only [List.length_cons] at within
      omega
    obtain ⟨next, actual, _, _, _, _⟩ :=
      push_admitted state row (reachable_valid limit rows state history) head room
    have extended : Reachable limit (rows ++ [row]) next := Reachable.push history head actual
    have rest : (rows ++ [row]).length + more.length ≤ limit.val := by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at within
      omega
    obtain ⟨final, reached⟩ := induction (rows ++ [row]) next extended tail rest
    refine ⟨final, ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using reached

theorem finite_prefix_exists (limit : Std.U64) (rows : List reference.triple.Row)
    (valid : ∀ row ∈ rows, RowValid row) (within : rows.length ≤ limit.val) :
    ∃ state, Reachable limit rows state := by
  obtain ⟨initial, created, _⟩ := spec_imp_exists (new_spec limit)
  have empty : Reachable limit [] initial := Reachable.new initial created
  obtain ⟨state, history⟩ := extend_prefix limit [] initial empty rows valid (by simpa only
    [List.length_nil, Nat.zero_add] using within)
  exact ⟨state, by simpa only [List.nil_append] using history⟩

theorem finite_successful_prefix (limit : Std.U64) (rows : List reference.triple.Row)
    (valid : ∀ row ∈ rows, RowValid row) (within : rows.length ≤ limit.val) :
    ∃ state, Reachable limit rows state ∧ PrefixExact limit rows state ∧
      denote state.numerator < 2 ^ 12662 ∧ denote state.numerator < radix ^ 198 ∧
      (denote state.numerator : ℚ) / 2 ^ 6444 = (rows.map (fun row => rowValue row ^ 2)).sum := by
  obtain ⟨state, history⟩ := finite_prefix_exists limit rows valid within
  have exact_prefix := reachable_exact limit rows state history
  have bounded := reachable_bounds limit rows state history
  have lattice := (reachable_lattice limit rows state history).2
  exact ⟨state, history, exact_prefix, bounded.2.2.1, bounded.2.2.2.1, lattice⟩

end Navier.SourceProofs.Arithmetic.RowSquares

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.RowValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.RowValid

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.evaluated_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.evaluated_valid

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.evaluated_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.evaluated_bound

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.rowSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.rowSquare

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.row_square_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.row_square_exact

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.evaluated_square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.evaluated_square_bound

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.register198_bits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.register198_bits

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.counted_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.counted_bound

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.counted_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.counted_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.increment_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.increment_total

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.prefix_update_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.prefix_update_bound

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.prefixNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.prefixNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.prefix_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.prefix_append

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.prefix_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.prefix_words

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.prefix_bound

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.prefix_strict_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.prefix_strict_bound

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.rowValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.rowValue

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.row_square_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.row_square_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.prefix_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.prefix_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.new_spec

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.getters_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.getters_retain

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.PushOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.PushOutcome

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.row_limit_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.row_limit_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.push_capacity_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.push_capacity_call

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.push_updated_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.push_updated_call

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.push_spec

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.push_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.push_total

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.push_input_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.push_input_retain

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.refused_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.refused_context

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.capacity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.capacity_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.StateValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.StateValid

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.admitted_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.admitted_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.push_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.push_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.push_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.push_evaluated

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.Reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.Reachable

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.PrefixExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.PrefixExact

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_exact

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_valid

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_bounds

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_zero

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_capacity_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_capacity_excluded

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.counted_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.counted_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.reachable_after_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.reachable_after_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.extend_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.extend_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.finite_prefix_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.finite_prefix_exists

/-- info: 'Navier.SourceProofs.Arithmetic.RowSquares.finite_successful_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.RowSquares.finite_successful_prefix
