import Max.BackwardEuler.BackwardEulerWordCaptureResidue

/-! # Exact arithmetic on a successful backward Euler row -/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWordSource.euler_word
open Max.GuardFaceEulerWordCapture (mul_int widen_i64 widen_u32)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff checked_add_of_some checked_mul_of_some
  sum_loop_ok usize_add_of_ok usize_mul_of_ok)
open scoped BigOperators

set_option autoImplicit false

/-- On success the captured row traversal yields the sum of the supplied
entries, using the endpoint slice length as the row stride and column count. -/
theorem row_dot_value {g : Generator} {s : State} {i : Usize} {z : I128}
    (run : row_dot g s i = ok (some z)) :
    z.val = ∑ j ∈ Finset.range s.numerators.val.length,
      numerator g.numerators (i.val * s.numerators.val.length + j) * numerator s.numerators j := by
  unfold row_dot at run
  obtain ⟨offset, offsetRun, run⟩ := bind_ok_iff.mp run
  have offsetValue : offset.val = i.val * s.numerators.val.length := by
    simpa only [Slice.len_val] using usize_mul_of_ok offsetRun
  refine sum_loop_ok (fun q : Usize × I128 =>
    row_dot_loop.body g.numerators s.numerators (Slice.len s.numerators) offset q.1 q.2)
    (fun q => q.1.val) (fun q => q.2.val) s.numerators.val.length
    (fun j => numerator g.numerators (i.val * s.numerators.val.length + j) * numerator s.numerators j)
    ?_ (0#usize, 0#i128) rfl rfl run
  rintro ⟨column, total⟩ c bounded execution
  by_cases more : column.val < s.numerators.val.length
  · simp only [row_dot_loop.body, lift, bind_tc_ok, UScalar.lt_equiv, Slice.len_val, more,
      if_true] at execution
    obtain ⟨_, slotRun, execution⟩ := bind_ok_iff.mp execution
    obtain ⟨_, entryRun, execution⟩ := bind_ok_iff.mp execution
    obtain ⟨_, endpointRun, execution⟩ := bind_ok_iff.mp execution
    obtain ⟨term, termRun, execution⟩ := bind_ok_iff.mp execution
    cases sumRun : I128.checked_add total term with
    | none =>
      simp only [sumRun] at execution
      obtain rfl : c = done none := (Result.ok.inj execution).symm
      trivial
    | some sum =>
      simp only [sumRun] at execution
      obtain ⟨next, increment, execution⟩ := bind_ok_iff.mp execution
      obtain rfl : c = cont (next, sum) := (Result.ok.inj execution).symm
      refine ⟨more, by simpa using usize_add_of_ok increment, ?_⟩
      have entryValue := numerator_of_index entryRun
      rw [usize_add_of_ok slotRun, offsetValue] at entryValue
      simp only [checked_add_of_some sumRun, mul_int termRun, widen_i64,
        entryValue, numerator_of_index endpointRun]
  · simp only [row_dot_loop.body, UScalar.lt_equiv, Slice.len_val, more, if_false] at execution
    obtain rfl : c = done (some total) := (Result.ok.inj execution).symm
    exact ⟨Nat.le_antisymm bounded (Nat.le_of_not_gt more), rfl⟩

private theorem checked_row_sound {x : State} {s : Step} {i : Usize}
    (h : checked_row_identity x s i = ok (some true)) :
    RowIdentity s.next.numerators.val.length x s i.val := by
  simp only [checked_row_identity, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨_, scaleRun, _, currentNumRun, _, scaledCurrentRun, h⟩ := h
  split at h
  · cases h
  rename_i left leftRun
  obtain ⟨dotResult, dotRun, h⟩ := bind_ok_iff.mp h
  rcases dotResult with _ | dot
  · cases h
  dsimp only at h
  split at h
  · cases h
  rename_i drift driftRun
  simp only [bind_ok_iff] at h
  obtain ⟨_, nextNumRun, _, scaledNextRun, h⟩ := h
  split at h
  · cases h
  rename_i next nextRun
  split at h
  · cases h
  rename_i right rightRun
  have values := congrArg IScalar.val (of_decide_eq_true (Option.some.inj (Result.ok.inj h)))
  simp only [checked_mul_of_some leftRun, checked_mul_of_some rightRun, checked_mul_of_some driftRun,
    checked_add_of_some nextRun, mul_int scaleRun, mul_int scaledCurrentRun, mul_int scaledNextRun,
    widen_i64, widen_u32, ← numerator_of_index currentNumRun, ← numerator_of_index nextNumRun,
    row_dot_value dotRun] at values
  unfold RowIdentity
  linear_combination values

/-- Both successful branches of the captured coordinate check establish the
same exact integer equation. The dimension bound is needed for the residues. -/
theorem coordinate_checked {x : State} {s : Step} {index i : Usize}
    (hn : s.next.numerators.val.length ≤ 32) (hx : i.val < x.numerators.val.length)
    (hy : i.val < s.next.numerators.val.length)
    (matrix : s.generator.numerators.val.length =
      s.next.numerators.val.length * s.next.numerators.val.length)
    (h : check_step_coordinate x s index i = ok (.Ok ())) :
    RowIdentity s.next.numerators.val.length x s i.val := by
  simp only [check_step_coordinate, bind_ok_iff] at h
  obtain ⟨o, checked, b, rest, pass⟩ := h
  cases b <;> simp at pass
  cases o with
  | some equal =>
    cases Result.ok.inj rest
    exact checked_row_sound checked
  | none =>
    obtain ⟨_, run, exactness⟩ := residue_row_identity_exact hn hx hy matrix
    exact exactness.mp (Result.ok.inj (run.symm.trans rest))

end Max.BackwardEulerWordCapture
