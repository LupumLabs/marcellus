import Max.Generated.SwitchedQuadraticReadSource

/-! Concrete regression for the shared mode scan. -/

namespace Max.SwitchedQuadraticReadSourceControls

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxSwitchedQuadraticReadSource
open MaxSwitchedQuadraticReadSource.switched_quadratic_read

set_option autoImplicit false

private def denom : core.num.niche_types.NonZeroU64Inner := ⟨1#u64, by decide +kernel⟩

private def singleton (x : I128) : Slice I128 := ⟨[x], by scalar_tac⟩

private def vector (x : I128) : ledger_step.Vector := ⟨singleton x, denom⟩

private def square (x : I128) : ledger_step.Square := ⟨singleton x, denom⟩

private def pair (x y : I128) : Slice ledger_step.Square :=
  ⟨[square x, square y], by scalar_tac⟩

private def emptySquare : ledger_step.Square := ⟨Slice.new _, denom⟩

private def shortPair : Slice ledger_step.Square :=
  ⟨[square 0#i128, emptySquare], by scalar_tac⟩

private def model : Model := ⟨vector 0#i128, square 0#i128, pair 0#i128 0#i128⟩

private def basisWithAction (second : I128) : Basis :=
  ⟨vector 1#i128, vector 0#i128, pair 0#i128 second⟩

private def basis : Basis := basisWithAction 1#i128

@[local simp] private theorem singleton_len (x : I128) : (singleton x).len = 1#usize := rfl
@[local simp] private theorem empty_len : (Slice.new I128).len = 0#usize := rfl
@[local simp] private theorem empty_length : (↑(Slice.new I128) : List I128).length = 0 := rfl
@[local simp] private theorem singleton_length (x : I128) :
    (↑(singleton x) : List I128).length = 1 := rfl
@[local simp] private theorem pair_len (x y : I128) : (pair x y).len = 2#usize := rfl
@[local simp] private theorem singleton_index (x : I128) :
    (singleton x).index_usize 0#usize = ok x := rfl
@[local simp] private theorem pair_first (x y : I128) :
    (pair x y).index_usize 0#usize = ok (square x) := rfl
@[local simp] private theorem pair_second (x y : I128) :
    (pair x y).index_usize 1#usize = ok (square y) := rfl
@[local simp] private theorem shortPair_first :
    shortPair.index_usize 0#usize = ok (square 0#i128) := rfl
@[local simp] private theorem shortPair_second :
    shortPair.index_usize 1#usize = ok emptySquare := rfl

private theorem usize_mul (x y z : Usize) (value : z.val = x.val * y.val) :
    x * y = ok z := by
  obtain ⟨out, run, actual⟩ := spec_imp_exists (Usize.mul_spec (x := x) (y := y)
    (by rw [← value]; scalar_tac))
  rw [UScalar.eq_of_val_eq (actual.trans value.symm)] at run
  exact run

@[local simp] private theorem mul_zero_one : (0#usize : Usize) * 1#usize = ok 0#usize :=
  usize_mul _ _ _ rfl
@[local simp] private theorem mul_one_one : (1#usize : Usize) * 1#usize = ok 1#usize :=
  usize_mul _ _ _ rfl
@[local simp] private theorem max_columns : MAX_COLUMNS = ok 64#usize := by
  simpa only [MAX_COLUMNS, MAX_DIMENSION] using (usize_mul 8#usize 8#usize 64#usize rfl)

@[local simp] private theorem add_zero (x : Usize) : x + 0#usize = ok x := by
  obtain ⟨out, run, actual⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := 0#usize)
    (by scalar_tac))
  rw [UScalar.eq_of_val_eq (by simpa using actual : out.val = x.val)] at run
  exact run

private theorem usize_succ (x y : Usize) (value : x.val + 1 = y.val) : x + 1#usize = ok y := by
  obtain ⟨out, run, actual⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := 1#usize)
    (by change x.val + 1 ≤ _; rw [value]; scalar_tac))
  rw [UScalar.eq_of_val_eq (actual.trans value)] at run
  exact run

@[local simp] private theorem add_zero_one : (0#usize : Usize) + 1#usize = ok 1#usize :=
  usize_succ _ _ rfl
@[local simp] private theorem add_one_one : (1#usize : Usize) + 1#usize = ok 2#usize :=
  usize_succ _ _ rfl
@[local simp] private theorem div_zero_one : (0#usize : Usize) / 1#usize = ok 0#usize := by
  obtain ⟨out, run, actual⟩ := spec_imp_exists (Usize.div_spec (x := 0#usize) (y := 1#usize)
    (by scalar_tac))
  rw [UScalar.eq_of_val_eq (show out.val = (0#usize : Usize).val from actual)] at run
  exact run
@[local simp] private theorem rem_zero_one : (0#usize : Usize) % 1#usize = ok 0#usize := by
  obtain ⟨out, run, actual⟩ := spec_imp_exists (Usize.rem_spec (x := 0#usize) (y := 1#usize)
    (by scalar_tac))
  rw [UScalar.eq_of_val_eq (show out.val = (0#usize : Usize).val from actual)] at run
  exact run
@[local simp] private theorem denom_product : denominator_product denom denom = ok 1#u128 := rfl

private theorem loop_continue {A B : Type} {body : A → Result (ControlFlow A B)}
    {x next : A} (step : body x = ok (cont next)) : loop body x = loop body next := by
  rw [loop.eq_1, step]

private theorem loop_finish {A B : Type} {body : A → Result (ControlFlow A B)}
    {x : A} {answer : B} (step : body x = ok (done answer)) : loop body x = ok answer := by
  rw [loop.eq_1, step]

private theorem scalar_dot (x : I128) (mul : I128.checked_mul 1#i128 x = some x)
    (add : I128.checked_add 0#i128 x = some x) :
    dot (singleton 1#i128) ⟨0#usize, 1#usize⟩
      (singleton x) ⟨0#usize, 1#usize⟩ 1#usize = ok (some x) := by
  change loop _ (0#i128, 0#usize) = _
  simp [loop.eq_1, dot_loop.body, UScalar.le_equiv, lift, mul, add]

private theorem zero_dot :
    dot (singleton 1#i128) ⟨0#usize, 1#usize⟩
      (singleton 0#i128) ⟨0#usize, 1#usize⟩ 1#usize = ok (some 0#i128) :=
  scalar_dot _ rfl rfl

private theorem one_dot :
    dot (singleton 1#i128) ⟨0#usize, 1#usize⟩
      (singleton 1#i128) ⟨0#usize, 1#usize⟩ 1#usize = ok (some 1#i128) :=
  scalar_dot _ rfl rfl

private theorem zero_generator :
    generator_entry (singleton 0#i128) (singleton 1#i128) 0#usize 1#usize
      (0#usize, 0#usize) = ok (some 0#i128) := by
  have left : I128.checked_mul 0#i128 1#i128 = some 0#i128 := rfl
  have right : I128.checked_mul 1#i128 0#i128 = some 0#i128 := rfl
  have sub : I128.checked_sub 0#i128 0#i128 = some 0#i128 := rfl
  let body := fun (total, k) => generator_entry_loop.body (singleton 0#i128) (singleton 1#i128)
    0#usize 1#usize 0#usize 0#usize total k
  have step : body (0#i128, 0#usize) = ok (cont (0#i128, 1#usize)) := by
    simp [body, generator_entry_loop.body, UScalar.le_equiv, lift, left, right, sub]
  have finish : body (0#i128, 1#usize) = ok (done (some 0#i128)) := by
    simp [body, generator_entry_loop.body]
  exact (loop_continue step).trans (loop_finish finish)

private theorem scan_both
    (step : Usize → Result (Option (core.result.Result Unit switched_quadratic_read.Error)))
    (first : step 0#usize = ok none)
    (second : step 1#usize = ok none)
    (finish : step 2#usize = ok (some (.Ok ()))) :
    scan_loop step 0#usize = ok (.Ok ()) := by
  have firstStep : scan_loop.body step 0#usize = ok (cont 1#usize) := by
    simp [scan_loop.body, first]
  have secondStep : scan_loop.body step 1#usize = ok (cont 2#usize) := by
    simp [scan_loop.body, second]
  have doneStep : scan_loop.body step 2#usize = ok (done (.Ok ())) := by
    simp [scan_loop.body, finish]
  exact (loop_continue firstStep).trans ((loop_continue secondStep).trans (loop_finish doneStep))

private theorem scan_refuse_second
    {step : Usize → Result (Option (core.result.Result Unit switched_quadratic_read.Error))}
    {error : switched_quadratic_read.Error}
    (first : step 0#usize = ok none)
    (second : step 1#usize = ok (some (.Err error))) :
    scan_loop step 0#usize = ok (.Err error) := by
  have firstStep : scan_loop.body step 0#usize = ok (cont 1#usize) := by
    simp [scan_loop.body, first]
  have secondStep : scan_loop.body step 1#usize = ok (done (.Err error)) := by
    simp [scan_loop.body, second]
  exact (loop_continue firstStep).trans (loop_finish secondStep)

private theorem generator_shapes : check_generator_shapes model.generators 1#usize = ok (.Ok ()) := by
  unfold check_generator_shapes
  apply scan_both
  all_goals
    simp [model, check_generator_shape_step, check_generator_shape, check_length, square,
      UScalar.le_equiv]

private theorem action_shapes (second : I128) :
    check_action_shapes (basisWithAction second).actions 1#usize = ok (.Ok ()) := by
  unfold check_action_shapes
  apply scan_both
  all_goals
    simp [basisWithAction, check_action_shape_step, check_action_shape, check_length, square,
      UScalar.le_equiv]

private theorem valid_shapes (second : I128) : check_shapes model (basisWithAction second) = ok (.Ok ()) := by
  have generators := generator_shapes
  have actions := action_shapes second
  change check_generator_shapes (pair 0#i128 0#i128) 1#usize = ok (.Ok ()) at generators
  change check_action_shapes (pair 0#i128 second) 1#usize = ok (.Ok ()) at actions
  simp [check_shapes, check_length, model, basisWithAction, vector, square, MAX_DIMENSION,
    UScalar.lt_equiv, generators, actions]

/-- The generator scan reaches the second table and preserves its shape error. -/
theorem short_second_generator_refused :
    verify {model with generators := shortPair} basis =
      ok (.Err (.Shape (.Generator 1#usize) 1#usize 0#usize)) := by
  have scan : check_generator_shapes shortPair 1#usize =
      ok (.Err (.Shape (.Generator 1#usize) 1#usize 0#usize)) := by
    change scan_loop (check_generator_shape_step shortPair 1#usize 2#usize) 0#usize = _
    apply scan_refuse_second
    · simp [check_generator_shape_step, check_generator_shape, check_length, square, UScalar.le_equiv]
    · simp [check_generator_shape_step, check_generator_shape, check_length, emptySquare,
        UScalar.le_equiv]
  simp [verify, check_shapes, check_length, model, basis, basisWithAction, vector, square, MAX_DIMENSION,
    UScalar.lt_equiv, scan]

/-- The action scan reaches the second table and preserves its shape error. -/
theorem short_second_action_refused :
    verify model {basis with actions := shortPair} =
      ok (.Err (.Shape (.Action 1#usize) 1#usize 0#usize)) := by
  have scan : check_action_shapes shortPair 1#usize =
      ok (.Err (.Shape (.Action 1#usize) 1#usize 0#usize)) := by
    change scan_loop (check_action_shape_step shortPair 1#usize 2#usize) 0#usize = _
    apply scan_refuse_second
    · simp [check_action_shape_step, check_action_shape, check_length, square, UScalar.le_equiv]
    · simp [check_action_shape_step, check_action_shape, check_length, emptySquare,
        UScalar.le_equiv]
  have generators := generator_shapes
  change check_generator_shapes (pair 0#i128 0#i128) 1#usize = ok (.Ok ()) at generators
  have count : shortPair.len = 2#usize := rfl
  simp [verify, check_shapes, check_length, model, basis, basisWithAction, vector, square, MAX_DIMENSION,
    UScalar.lt_equiv, generators, scan, count]

private theorem valid_seed (second : I128) : check_seed model (basisWithAction second) = ok (.Ok ()) := by
  have zero_mul : I128.checked_mul 0#i128 0#i128 = some 0#i128 := rfl
  let body := check_seed_entries_loop.body (singleton 0#i128) (singleton 1#i128)
    (singleton 0#i128) 1#u128 1#u128 1#usize 1#usize
  have step : body 0#usize = ok (cont 1#usize) := by
    simp [body, check_seed_entries_loop.body, UScalar.le_equiv, zero_dot, zero_mul, lift,
      switched_quadratic_read.compare]
  have finish : body 1#usize = ok (done (.Ok ())) := by
    simp [body, check_seed_entries_loop.body]
  simp only [check_seed, model, basisWithAction, vector, denom_product, bind_tc_ok, singleton_len, mul_one_one,
    check_seed_entries, check_seed_entries_loop]
  exact (loop_continue step).trans (loop_finish finish)

private theorem valid_read (second : I128) : check_read model (basisWithAction second) = ok (.Ok ()) := by
  simp [check_read, model, basisWithAction, vector, square, check_read_entries, check_read_entries_loop,
    loop.eq_1, check_read_entries_loop.body, UScalar.le_equiv, zero_dot]

private def actionBody (mode : Usize) (x : I128) :=
  check_action_entries_loop.body (singleton 1#i128) 1#usize 1#usize mode
    (singleton 0#i128) (singleton x) 1#u128 1#u128 1#usize

private theorem action_run (mode : Usize) (x : I128) :
    check_action_entries (singleton 1#i128) 1#usize 1#usize mode (singleton 0#i128)
      (singleton x) (1#u128, 1#u128) = loop (actionBody mode x) 0#usize := by
  change (do
    let width ← (1#usize : Usize) * 1#usize
    check_action_entries_loop (singleton 1#i128) 1#usize 1#usize mode (singleton 0#i128)
      (singleton x) 1#u128 1#u128 width 0#usize) = _
  rw [mul_one_one]
  rfl

private theorem accepted_action (mode : Usize) : loop (actionBody mode 0#i128) 0#usize = ok (.Ok ()) := by
  have step : actionBody mode 0#i128 0#usize = ok (cont 1#usize) := by
    simp [actionBody, check_action_entries_loop.body, UScalar.le_equiv, zero_generator, zero_dot,
      switched_quadratic_read.compare]
  have finish : actionBody mode 0#i128 1#usize = ok (done (.Ok ())) := by
    simp [actionBody, check_action_entries_loop.body]
  exact (loop_continue step).trans (loop_finish finish)

private theorem rejected_action : loop (actionBody 1#usize 1#i128) 0#usize =
    ok (.Err (.Equation (.Action 1#usize 0#usize (0#usize, 0#usize)))) := by
  apply loop_finish
  simp [actionBody, check_action_entries_loop.body, UScalar.le_equiv, zero_generator, one_dot,
    switched_quadratic_read.compare]

/-- The captured verifier scans past a valid first mode and refuses the second action. -/
theorem second_mode_refused :
    verify model basis = ok (.Err (.Equation (.Action 1#usize 0#usize (0#usize, 0#usize)))) := by
  let step := check_mode_step basis.columns (1#usize, 1#usize) model.generators basis.actions 2#usize
  have first_mode :
      check_mode basis.columns (1#usize, 1#usize) model.generators basis.actions 0#usize =
        ok (.Ok ()) := by
    simp [check_mode, model, basis, basisWithAction, vector, square, action_run, accepted_action]
  have second_mode :
      check_mode basis.columns (1#usize, 1#usize) model.generators basis.actions 1#usize =
        ok (.Err (.Equation (.Action 1#usize 0#usize (0#usize, 0#usize)))) := by
    simp [check_mode, model, basis, basisWithAction, vector, square, action_run, rejected_action]
  have firstStep : scan_loop.body step 0#usize = ok (cont 1#usize) := by
    simp [scan_loop.body, step, check_mode_step, UScalar.le_equiv, first_mode]
  have secondStep : scan_loop.body step 1#usize =
      ok (done (.Err (.Equation (.Action 1#usize 0#usize (0#usize, 0#usize))))) := by
    simp [scan_loop.body, step, check_mode_step, UScalar.le_equiv, second_mode]
  have actions : check_actions model basis =
      ok (.Err (.Equation (.Action 1#usize 0#usize (0#usize, 0#usize)))) := by
    exact (loop_continue firstStep).trans (loop_finish secondStep)
  simp only [verify, show check_shapes model basis = ok (.Ok ()) from valid_shapes 1#i128,
    show check_seed model basis = ok (.Ok ()) from valid_seed 1#i128,
    show check_read model basis = ok (.Ok ()) from valid_read 1#i128, actions, bind_tc_ok]

/-- Two valid modes reach the success branch with the checked inputs. -/
theorem both_modes_admitted :
    verify model (basisWithAction 0#i128) = ok (.Ok ⟨model, basisWithAction 0#i128⟩) := by
  let validBasis := basisWithAction 0#i128
  have actions : check_actions model validBasis = ok (.Ok ()) := by
    let step := check_mode_step validBasis.columns (1#usize, 1#usize)
      model.generators validBasis.actions 2#usize
    change scan_loop step 0#usize = _
    have first : check_mode validBasis.columns (1#usize, 1#usize)
        model.generators validBasis.actions 0#usize = ok (.Ok ()) := by
      simp [check_mode, model, validBasis, basisWithAction, vector, square, action_run, accepted_action]
    have second : check_mode validBasis.columns (1#usize, 1#usize)
        model.generators validBasis.actions 1#usize = ok (.Ok ()) := by
      simp [check_mode, model, validBasis, basisWithAction, vector, square, action_run, accepted_action]
    apply scan_both
    · simp [step, check_mode_step, UScalar.le_equiv, first]
    · simp [step, check_mode_step, UScalar.le_equiv, second]
    · simp [step, check_mode_step]
  change verify model validBasis = _
  simp only [verify, show check_shapes model validBasis = ok (.Ok ()) from valid_shapes 0#i128,
    show check_seed model validBasis = ok (.Ok ()) from valid_seed 0#i128,
    show check_read model validBasis = ok (.Ok ()) from valid_read 0#i128, actions, bind_tc_ok]
  rfl

end Max.SwitchedQuadraticReadSourceControls
