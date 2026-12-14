import Max.BackwardEuler.SwitchedQuadraticReadCaptureDecode

/-! Public verifier controls for shape rejection and exact arithmetic refusal.

The overflow witness has one state coordinate and one basis column, with no
generators. The initial value, column and seed are all 2^64 over unit
denominators. The read matrix is zero. -/

namespace Max.SwitchedQuadraticReadCapture.Controls

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxSwitchedQuadraticReadSource
open MaxSwitchedQuadraticReadSource.switched_quadratic_read
  (verify check_seed check_seed_entries check_seed_entries_loop denominator_product dot dot_loop
    check_shapes check_length MAX_DIMENSION MAX_COLUMNS check_generator_shapes check_action_shapes)

set_option autoImplicit false

private def oneDenominator : core.num.niche_types.NonZeroU64Inner := ⟨1#u64, by decide +kernel⟩

private def singleton {A : Type} (x : A) : Slice A := ⟨[x], by scalar_tac⟩

private theorem singleton_len {A : Type} (x : A) : Slice.len (singleton x) = 1#usize := rfl

private theorem singleton_index {A : Type} (x : A) :
    Slice.index_usize (singleton x) 0#usize = ok x := rfl

private theorem usize_mul (x y z : Usize) (value : z.val = x.val * y.val) :
    x * y = ok z := by
  obtain ⟨out, run, exactValue⟩ := spec_imp_exists (Usize.mul_spec (x := x) (y := y)
    (by rw [← value]; scalar_tac))
  rw [UScalar.eq_of_val_eq (exactValue.trans value.symm)] at run
  exact run

private theorem zero_add_zero : (0#usize : Usize) + 0#usize = ok 0#usize := by
  obtain ⟨out, run, value⟩ := spec_imp_exists (Usize.add_spec (x := 0#usize) (y := 0#usize)
    (by scalar_tac))
  rw [UScalar.eq_of_val_eq (show out.val = (0#usize : Usize).val from value)] at run
  exact run

private theorem zero_div_one : (0#usize : Usize) / 1#usize = ok 0#usize := by
  obtain ⟨out, run, value⟩ := spec_imp_exists (Usize.div_spec (x := 0#usize) (y := 1#usize)
    (by scalar_tac))
  rw [UScalar.eq_of_val_eq (show out.val = (0#usize : Usize).val from value)] at run
  exact run

private theorem zero_rem_one : (0#usize : Usize) % 1#usize = ok 0#usize := by
  obtain ⟨out, run, value⟩ := spec_imp_exists (Usize.rem_spec (x := 0#usize) (y := 1#usize)
    (by scalar_tac))
  rw [UScalar.eq_of_val_eq (show out.val = (0#usize : Usize).val from value)] at run
  exact run

private def vector (n : I128) : ledger_step.Vector := ⟨singleton n, oneDenominator⟩

private def square (n : I128) : ledger_step.Square := ⟨singleton n, oneDenominator⟩

def emptyModel : Model :=
  ⟨⟨Slice.new _, oneDenominator⟩, ⟨Slice.new _, oneDenominator⟩, Slice.new _⟩

def emptyBasis : Basis :=
  ⟨⟨Slice.new _, oneDenominator⟩, ⟨Slice.new _, oneDenominator⟩, Slice.new _⟩

/-- Zero state dimension returns the public dimension error. -/
theorem empty_dimension_refused :
    verify emptyModel emptyBasis = ok (.Err .EmptyDimension) := by
  rfl

private def emptySquare : Square := ⟨Slice.new _, oneDenominator⟩

def malformedModel : Model := ⟨vector 1#i128, square 0#i128, singleton emptySquare⟩

def malformedBasis : Basis := ⟨vector 1#i128, vector 1#i128, singleton (square 0#i128)⟩

private theorem max_columns_run : MAX_COLUMNS = ok 64#usize := by
  simpa only [MAX_COLUMNS, MAX_DIMENSION] using (usize_mul 8#usize 8#usize 64#usize rfl)

private theorem one_mul_one : (1#usize : Usize) * 1#usize = ok 1#usize := usize_mul _ _ _ rfl

/-- The public verifier rejects an empty generator table in dimension one. -/
theorem malformed_generator_refused :
    verify malformedModel malformedBasis = ok (.Err (.Shape (.Generator 0#usize) 1#usize 0#usize)) := by
  have generator_run : check_generator_shapes (singleton emptySquare) 1#usize =
      ok (.Err (.Shape (.Generator 0#usize) 1#usize 0#usize)) := by
    unfold check_generator_shapes switched_quadratic_read.scan_loop
    rw [loop.eq_1]
    simp [switched_quadratic_read.scan_loop.body, switched_quadratic_read.check_generator_shape_step,
      switched_quadratic_read.check_generator_shape, UScalar.le_equiv, singleton_len, singleton_index,
      emptySquare, Slice.new, check_length]
    rfl
  simp [verify, check_shapes, malformedModel, malformedBasis, vector, square, singleton_len,
    MAX_DIMENSION, max_columns_run, UScalar.lt_equiv, one_mul_one, check_length, generator_run]

private def largeWord : I128 := 18446744073709551616#i128

def overflowModel : Model := ⟨vector largeWord, square 0#i128, Slice.new _⟩

def overflowBasis : Basis := ⟨vector largeWord, vector largeWord, Slice.new _⟩

private theorem large_mul_refused : I128.checked_mul largeWord largeWord = none := by rfl

private theorem overflow_dot :
    dot (singleton largeWord) ⟨0#usize, 1#usize⟩
      (singleton largeWord) ⟨0#usize, 1#usize⟩ 1#usize = ok none := by
  change loop _ (0#i128, 0#usize) = _
  rw [loop.eq_1]
  have zero_mul_one : (0#usize : Usize) * 1#usize = ok 0#usize := usize_mul _ _ _ rfl
  simp [dot_loop.body, UScalar.le_equiv, zero_mul_one, zero_add_zero, singleton_index,
    lift, large_mul_refused]

private theorem overflow_seed :
    check_seed overflowModel overflowBasis = ok (.Err (.Overflow (.Seed 0#usize 0#usize))) := by
  unfold check_seed check_seed_entries check_seed_entries_loop
  have denominator_run : denominator_product oneDenominator oneDenominator = ok 1#u128 := rfl
  have entry_run : check_seed_entries_loop.body (singleton largeWord) (singleton largeWord)
      (singleton largeWord) 1#u128 1#u128 1#usize 1#usize 0#usize =
      ok (done (.Err (.Overflow (.Seed 0#usize 0#usize)))) := by
    simp [check_seed_entries_loop.body, UScalar.le_equiv, zero_div_one, zero_rem_one,
      singleton_len, singleton_index, overflow_dot, lift,
      switched_quadratic_read.compare]
  simp only [overflowModel, overflowBasis, vector, denominator_run, bind_tc_ok, singleton_len, one_mul_one]
  rw [loop.eq_1]
  simp only [entry_run]

/-- The captured verifier refuses the overflowing seed equation at coordinate zero. -/
theorem overflow_witness_refused :
    verify overflowModel overflowBasis = ok (.Err (.Overflow (.Seed 0#usize 0#usize))) := by
  have generators_run : check_generator_shapes (Slice.new ledger_step.Square) 1#usize = ok (.Ok ()) := by
    unfold check_generator_shapes switched_quadratic_read.scan_loop
    rw [loop.eq_1]
    rfl
  have actions_run : check_action_shapes (Slice.new ledger_step.Square) 1#usize = ok (.Ok ()) := by
    unfold check_action_shapes switched_quadratic_read.scan_loop
    rw [loop.eq_1]
    rfl
  have shapes : check_shapes overflowModel overflowBasis = ok (.Ok ()) := by
    simp [check_shapes, overflowModel, overflowBasis, vector, square, singleton_len,
      MAX_DIMENSION, max_columns_run, UScalar.lt_equiv, one_mul_one, check_length,
      generators_run, actions_run]
  simp [verify, shapes, overflow_seed]

/-- The exact rational verifier accepts the witness with the overflowing seed products. -/
theorem overflow_witness_exact :
    SwitchedQuadraticRead.check (decodeModel overflowModel) (decodeBasis overflowModel overflowBasis) = true := by
  decide +kernel

end Max.SwitchedQuadraticReadCapture.Controls
