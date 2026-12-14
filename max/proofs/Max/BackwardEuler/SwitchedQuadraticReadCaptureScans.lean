import Max.BackwardEuler.SwitchedQuadraticReadCaptureDecode
import Max.BackwardEuler.SwitchedQuadraticReadCaptureEntries
import Max.BackwardEuler.SwitchedQuadraticReadCaptureCompare

/-! # Scalar equations established by the successful native scans -/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxSwitchedQuadraticReadSource MaxSwitchedQuadraticReadSource.switched_quadratic_read
open scoped BigOperators

set_option autoImplicit false

theorem read_of_check_read (m : Model) (b : Basis) (shape : Shaped m b)
    (run : check_read m b = ok (.Ok ())) (j : Fin (columnCount b)) : ReadAt m b j := by
  let width := m.read.numerators.len
  let r := b.seed.numerators.len
  have wv : width.val = dimension m * dimension m := shape.read
  refine scan_ok r.val (ReadAt m b)
    (check_read_entries_loop.body m.read.numerators b.columns.numerators r width)
    ?_ 0#usize run j (Nat.zero_le _) j.isLt
  intro s more c step
  simp only [check_read_entries_loop.body, ge_iff_le, UScalar.le_equiv, not_le.mpr more,
    if_false] at step
  obtain ⟨start, mult, step⟩ := bind_ok_iff.mp step
  obtain ⟨o, dotRun, step⟩ := bind_ok_iff.mp step
  have offset := usize_mul_of_ok mult
  cases o with
  | none => cases step; trivial
  | some z =>
    by_cases zero : z = 0#i128
    · simp only [zero, bne_self_eq_false, Bool.false_eq_true, if_false] at step
      apply pass_increment ?_ step
      have exactSum := dot_of_ok dotRun
      rw [zero] at exactSum
      simpa [ReadAt, offset, wv] using exactSum.symm
    · simp [zero] at step
      cases step
      trivial

theorem seed_of_check_seed (m : Model) (b : Basis) (shape : Shaped m b)
    (run : check_seed m b = ok (.Ok ())) (a d : Fin (dimension m)) : SeedAt m b a d := by
  let n := m.initial.numerators.len
  have nv : n.val = dimension m := rfl
  obtain ⟨dl, dlRun, dlVal, dlPos⟩ := denominator_product_exact b.columns.denominator b.seed.denominator
  obtain ⟨dr, drRun, drVal, drPos⟩ := denominator_product_exact m.initial.denominator m.initial.denominator
  simp only [check_seed, dlRun, drRun, bind_tc_ok, check_seed_entries] at run
  obtain ⟨width, mult, run⟩ := bind_ok_iff.mp run
  have wv : width.val = dimension m * dimension m := usize_mul_of_ok mult
  let cell := a.val * dimension m + d.val
  have inWidth : cell < width.val := wv ▸ flat_index_lt a.isLt d.isLt
  refine scan_ok width.val (fun k => k = cell → SeedAt m b a d)
    (check_seed_entries_loop.body m.initial.numerators b.columns.numerators b.seed.numerators dl dr n width)
    ?_ 0#usize run cell (Nat.zero_le _) inWidth rfl
  intro s more c step
  simp only [check_seed_entries_loop.body, ge_iff_le, UScalar.le_equiv, not_le.mpr more,
    if_false, lift, bind_tc_ok] at step
  obtain ⟨row, rowRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨col, colRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨actual, dotRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨x, xRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨y, yRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨verdict, comparison, step⟩ := bind_ok_iff.mp step
  cases verdict with
  | Err err => cases step; trivial
  | Ok u =>
    apply pass_increment ?_ step
    intro here
    have rowVal : row.val = a.val := by
      rw [usize_div_of_ok (y := n) shape.positive rowRun, here, nv, flat_index_div d.isLt]
    have colVal : col.val = d.val := by
      rw [usize_rem_of_ok (y := n) shape.positive colRun, here, nv, Nat.mul_add_mod_of_lt d.isLt]
    obtain ⟨left, right, leftRun, product, equality⟩ := (compare_ok_iff _ dlPos drPos).mp comparison
    rw [leftRun] at dotRun
    have exactSum := dot_of_ok dotRun
    have xv := wordAt_of_index xRun
    have yv := wordAt_of_index yRun
    rw [rowVal] at xv
    rw [colVal] at yv
    rw [exactSum, checked_mul_of_some product, ← xv, ← yv, dlVal, drVal] at equality
    simpa [SeedAt, fraction, columnCount, here, cell, wv] using equality

theorem action_of_check_mode (m : Model) (b : Basis) (shape : Shaped m b)
    (mode : Usize) (g t : Square)
    (hg : m.generators.val[mode.val]? = some g) (ht : b.actions.val[mode.val]? = some t)
    (run : check_mode b.columns (m.initial.numerators.len, b.seed.numerators.len)
      m.generators b.actions mode = ok (.Ok ()))
    (j : Fin (columnCount b)) (a d : Fin (dimension m)) : ActionAt b g t (dimension m) j a d := by
  let n := m.initial.numerators.len
  let r := b.seed.numerators.len
  have nv : n.val = dimension m := rfl
  have rv : r.val = columnCount b := rfl
  unfold check_mode at run
  obtain ⟨gx, gRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨tx, tRun, run⟩ := bind_ok_iff.mp run
  have gEq := (index_of_ok gRun).symm.trans hg
  have tEq := (index_of_ok tRun).symm.trans ht
  cases gEq
  cases tEq
  obtain ⟨dl, dlRun, dlVal, dlPos⟩ := denominator_product_exact g.denominator b.columns.denominator
  obtain ⟨dr, drRun, drVal, drPos⟩ := denominator_product_exact b.columns.denominator t.denominator
  simp only [dlRun, drRun, bind_tc_ok, check_action_entries] at run
  obtain ⟨width, mult, run⟩ := bind_ok_iff.mp run
  have wv : width.val = dimension m * dimension m := usize_mul_of_ok mult
  have wp : 0 < width.val := wv ▸ Nat.mul_pos shape.positive shape.positive
  let cell := a.val * dimension m + d.val
  have inWidth : cell < width.val := wv ▸ flat_index_lt a.isLt d.isLt
  let index := j.val * width.val + cell
  have inside : index < b.columns.numerators.length := by
    rw [shape.columns, ← wv]
    exact flat_index_lt j.isLt inWidth
  refine scan_ok b.columns.numerators.length (fun k => k = index → ActionAt b g t (dimension m) j a d)
    (check_action_entries_loop.body b.columns.numerators n r mode g.numerators t.numerators dl dr width)
    ?_ 0#usize run index (Nat.zero_le _) inside rfl
  intro s more c step
  simp only [check_action_entries_loop.body, ge_iff_le, UScalar.le_equiv, Slice.len_val,
    not_le.mpr more, if_false] at step
  obtain ⟨column, columnRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨offset, offsetRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨aa, aRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨dd, dRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨start, startRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨actual, actualRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨claimed, claimedRun, step⟩ := bind_ok_iff.mp step
  obtain ⟨verdict, comparison, step⟩ := bind_ok_iff.mp step
  cases verdict with
  | Err err => cases step; trivial
  | Ok u =>
    apply pass_increment ?_ step
    intro here
    have cv : column.val = j.val := by rw [usize_div_of_ok wp columnRun, here, flat_index_div inWidth]
    have ov : offset.val = cell := by rw [usize_rem_of_ok wp offsetRun, here, Nat.mul_add_mod_of_lt inWidth]
    have av : aa.val = a.val := by rw [usize_div_of_ok (y := n) shape.positive aRun, ov, nv, flat_index_div d.isLt]
    have dv : dd.val = d.val := by rw [usize_rem_of_ok (y := n) shape.positive dRun, ov, nv, Nat.mul_add_mod_of_lt d.isLt]
    have sv := usize_mul_of_ok startRun
    obtain ⟨left, right, leftRun, rightRun, equality⟩ := (compare_ok_iff _ dlPos drPos).mp comparison
    rw [leftRun] at actualRun
    rw [rightRun] at claimedRun
    rw [generator_entry_of_ok actualRun, dot_of_ok claimedRun, dlVal, drVal] at equality
    simpa [ActionAt, fraction, av, dv, sv, cv, ov, cell, wv, nv, rv] using equality

end Max.SwitchedQuadraticReadCapture
