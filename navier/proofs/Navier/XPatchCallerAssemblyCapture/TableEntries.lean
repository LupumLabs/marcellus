import Navier.XPatchCallerAssemblyCapture.Publication
import Aeneas.Std.RangeIter
import Mathlib.Data.List.Forall2

/-! Successful preparation preserves the actual supplier outputs in
native row order. The numerical weight enclosures are supplier facts. -/

namespace Navier.XPatchCallerAssemblyCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierXPatchCallerAssemblyCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch
  (PeriodicPatch3 PatchTraction3Error prepare_weight prepare_table prepare_table_loop)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open Navier.Grid3.FaceTable (wordOfFin wordOfFin_val)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false

noncomputable section

private def budgetBack (before : WeightWork) (supplied : WeightWork → WeightWork)
    (current : WeightWork) : WeightWork :=
  { before with budget := (supplied current).budget }

/-- The exact original supplier event, following the debit of one weight row. -/
def WeightSupplied (point : PointCall) (integral : IntegralCall)
    (count index : Usize) (offset : U8) (normal : Bool) (tangent : Usize)
    (patch : PeriodicPatch3) (before : WeightWork) (out : PatchWeight3)
    (after : WeightWork) (back : WeightWork → WeightWork) : Prop :=
  ∃ (budget : Stokes3Budget) (supplierBack : WeightWork → WeightWork),
    cartesian.stokes3.Stokes3Budget.charge before.budget 1#usize = ok (.Ok (), budget) ∧
    (if normal then
      point count index offset patch.plane { before with budget } = ok (.Ok out, after, supplierBack)
    else
      ∃ start span,
        Std.Array.index_usize patch.starts tangent = ok start ∧
        Std.Array.index_usize patch.spans tangent = ok span ∧
        integral count index offset start span { before with budget } = ok (.Ok out, after, supplierBack)) ∧
    back = budgetBack before supplierBack

/-- Recover the returned weight word and the exact point or tangent call. -/
theorem prepare_weight_supplied (point : PointCall) (integral : IntegralCall)
    (count index : Usize) (offset : U8) (normal : Bool) (tangent : Usize)
    (patch : PeriodicPatch3) (before : WeightWork) (out : PatchWeight3)
    (after : WeightWork) (back : WeightWork → WeightWork)
    (actual : prepare_weight point integral count index offset normal tangent patch before =
      ok (.Ok out, after, back)) :
    WeightSupplied point integral count index offset normal tangent patch before out after back := by
  have finish (effect : WeightEffect)
      (ran : (do
        let (status, result, providerBack) ← effect
        ok (status, result, budgetBack before providerBack)) = ok (.Ok out, after, back)) :
      ∃ providerBack, effect = ok (.Ok out, after, providerBack) ∧ back = budgetBack before providerBack := by
    obtain ⟨⟨status, result, providerBack⟩, called, returned⟩ := bind_success effect _ _ ran
    have equal := Result.ok.inj returned
    have statusEq : status = .Ok out := congrArg Prod.fst equal
    have workEq : result = after := congrArg (fun t => t.2.1) equal
    have backEq : budgetBack before providerBack = back := congrArg (fun t => t.2.2) equal
    rw [statusEq, workEq] at called
    exact ⟨providerBack, called, backEq.symm⟩
  unfold prepare_weight at actual
  obtain ⟨⟨status, budget⟩, debited, continued⟩ :=
    bind_success (cartesian.stokes3.Stokes3Budget.charge before.budget 1#usize) _ _ actual
  cases status
  case Err refused => cases continued
  rename_i accepted
  cases accepted
  cases normal with
  | false =>
    obtain ⟨start, startRead, continued⟩ :=
      bind_success (Std.Array.index_usize patch.starts tangent) _ _ continued
    obtain ⟨span, spanRead, continued⟩ :=
      bind_success (Std.Array.index_usize patch.spans tangent) _ _ continued
    obtain ⟨providerBack, supplied, returned⟩ :=
      finish (integral count index offset start span { before with budget }) continued
    exact ⟨budget, providerBack, debited, ⟨start, span, startRead, spanRead, supplied⟩, returned⟩
  | true =>
    obtain ⟨providerBack, supplied, returned⟩ :=
      finish (point count index offset patch.plane { before with budget }) continued
    exact ⟨budget, providerBack, debited, supplied, returned⟩

/-- Both entries are the exact emitted calls at the same native row. Their
forward work state is shared in order, including when the offset is two. -/
def RowSupplied (point : PointCall) (integral : IntegralCall) (count index : Usize)
    (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3) (row : TableRow) : Prop :=
  ∃ (half whole : PatchWeight3) (before middle after : WeightWork)
    (halfBack wholeBack : WeightWork → WeightWork),
    row = Std.Array.make 2#usize [half, whole] ∧
    prepare_weight point integral count index 1#u8 normal tangent patch before = ok (.Ok half, middle, halfBack) ∧
    prepare_weight point integral count index 2#u8 normal tangent patch middle = ok (.Ok whole, after, wholeBack)

/-- The first retained column of a native table row. -/
def diagonalWeight (row : TableRow) : PatchWeight3 :=
  row.val[0]'(by rw [row.property]; decide)

theorem RowSupplied.diagonal (point : PointCall) (integral : IntegralCall) (count index : Usize)
    (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3) (row : TableRow)
    (supplied : RowSupplied point integral count index normal tangent patch row) :
    ∃ before after back,
      WeightSupplied point integral count index 1#u8 normal tangent patch before (diagonalWeight row) after back := by
  obtain ⟨half, whole, before, middle, after, halfBack, wholeBack, same, first, second⟩ := supplied
  subst row
  exact ⟨before, middle, halfBack,
    prepare_weight_supplied point integral count index 1#u8 normal tangent patch before half middle halfBack first⟩

private abbrev Cursor := core.ops.range.Range Usize
private abbrev BorrowBack := WeightWork → Stokes3Budget
private abbrev TableOutput := core.result.Result Unit PatchTraction3Error × Table ×
  WeightWork × (WeightWork → WeightWork)

private theorem table_unroll (point : PointCall) (integral : IntegralCall)
    (seed : WeightWork) (cursor : Cursor) (back : BorrowBack) (count : Usize)
    (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3) (start : Table) (work : WeightWork) :
    prepare_table_loop point integral seed cursor back count normal tangent patch start work =
      match prepare_table_loop.body point integral seed count normal tangent patch cursor back start work with
      | .ok (.cont (next, backNext, tableNext, after)) =>
        prepare_table_loop point integral seed next backNext count normal tangent patch tableNext after
      | .ok (.done output) => ok output
      | .fail error => .fail error
      | .div => .div := by
  unfold prepare_table_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases prepare_table_loop.body point integral seed count normal tangent patch cursor back start work with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done returned => rfl
    | cont state =>
      rcases state with ⟨next, backward, table, after⟩
      rfl

private theorem table_loop_rows (point : PointCall) (integral : IntegralCall)
    (seed : WeightWork) (count : Usize) (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3)
    (cursor : Cursor) (back : BorrowBack) (start out : Table)
    (work doneWork : WeightWork) (doneBack : WeightWork → WeightWork)
    (endAtCount : cursor.end = count) (prefixLength : start.val.length = cursor.start.val)
    (cursorBound : cursor.start.val ≤ count.val)
    (actual : prepare_table_loop point integral seed cursor back count normal tangent patch start work =
      ok (.Ok (), out, doneWork, doneBack)) :
    ∃ rows, out.val = start.val ++ rows ∧
      List.Forall₂ (fun index => RowSupplied point integral count (wordOfFin count index) normal tangent patch)
        ((List.finRange count.val).drop cursor.start.val) rows := by
  have walk : ∀ remaining : Nat, ∀ (range : Cursor) (prior : Table) (initial : WeightWork)
      (restore : BorrowBack), count.val - range.start.val = remaining →
      range.end = count → prior.val.length = range.start.val → range.start.val ≤ count.val →
      prepare_table_loop point integral seed range restore count normal tangent patch prior initial =
        ok (.Ok (), out, doneWork, doneBack) →
      ∃ rows, out.val = prior.val ++ rows ∧
        List.Forall₂ (fun index => RowSupplied point integral count (wordOfFin count index) normal tangent patch)
          ((List.finRange count.val).drop range.start.val) rows := by
    intro remaining
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro range prior initial restore rank rangeEnd prefixLength bounded ran
      rw [table_unroll] at ran
      by_cases inside : range.start.val < count.val
      · obtain ⟨⟨item, next⟩, read, itemEq, increment, nextEnd⟩ := spec_imp_exists
          (core.iter.range.IteratorRange.next_Usize_some_spec range (by simpa only [rangeEnd] using inside))
        subst item
        have nextLength : next.start.val ≤ count.val := by omega
        have less : count.val - next.start.val < remaining := by omega
        simp! only [prepare_table_loop.body, read, bind_tc_ok] at ran
        cases first : prepare_weight point integral count range.start 1#u8 normal tangent patch initial with
        | fail error => rw [first] at ran; cases ran
        | div => rw [first] at ran; cases ran
        | ok added =>
          obtain ⟨firstStatus, middle, firstBack⟩ := added
          rw [first] at ran
          cases firstStatus
          case Err reason => cases ran
          rename_i half
          simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at ran
          cases second : prepare_weight point integral count range.start 2#u8 normal tangent patch middle with
          | fail error => rw [second] at ran; cases ran
          | div => rw [second] at ran; cases ran
          | ok appended =>
            obtain ⟨secondStatus, after, secondBack⟩ := appended
            rw [second] at ran
            cases secondStatus
            case Err reason => cases ran
            rename_i whole
            let row := Std.Array.make 2#usize [half, whole]
            have vecRoom : prior.val.length < Usize.max := by
              rw [prefixLength]
              scalar_tac
            obtain ⟨grown, pushed, contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec prior row vecRoom)
            have appendCall : alloc.vec.Vec.push prior (Std.Array.make 2#usize [half, whole]) = ok grown := pushed
            simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at ran
            rw [appendCall] at ran
            have grownLength : grown.val.length = next.start.val := by
              rw [contents, List.length_append, prefixLength, increment]
              rfl
            obtain ⟨rows, exactList, retained⟩ :=
              smaller _ less next grown after _ rfl (nextEnd.trans rangeEnd) grownLength nextLength ran
            let index : Fin count.val := ⟨range.start.val, inside⟩
            have original : wordOfFin count index = range.start := UScalar.eq_of_val_eq (wordOfFin_val _ _)
            have nextIndex : (List.finRange count.val).drop range.start.val =
                index :: (List.finRange count.val).drop next.start.val := by
              rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using inside),
                List.getElem_finRange, increment]
              rfl
            have retainedRow : RowSupplied point integral count (wordOfFin count index) normal tangent patch row := by
              rw [original]
              exact ⟨half, whole, initial, middle, after, firstBack, secondBack, rfl, first, second⟩
            refine ⟨row :: rows, ?_, ?_⟩
            · rw [exactList, contents, List.append_assoc]
              rfl
            · rw [nextIndex]
              exact List.Forall₂.cons retainedRow retained
      · obtain ⟨⟨item, next⟩, read, itemEq, nextEq⟩ := spec_imp_exists
          (core.iter.range.IteratorRange.next_Usize_none_spec range (by rw [rangeEnd]; omega))
        subst item next
        simp only [prepare_table_loop.body, read, bind_tc_ok] at ran
        have returned := congrArg (fun value : TableOutput => value.2.1) (Result.ok.inj ran)
        have atEnd : (List.finRange count.val).drop range.start.val = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega)
        exact ⟨[], by simpa only [List.append_nil] using (show prior = out from returned).symm ▸ rfl,
          by rw [atEnd]; exact List.Forall₂.nil⟩
  exact walk _ cursor start work back rfl endAtCount prefixLength cursorBound actual

/-- Exact cell count and original native row order for a successful axis
preparation from the empty vector returned by reservation. -/
structure TableSupplied (point : PointCall) (integral : IntegralCall) (count : Usize)
    (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3) (table : Table) : Prop where
  length : table.val.length = count.val
  row : ∀ i : Fin count.val, RowSupplied point integral count (wordOfFin count i) normal tangent patch
    (table.val[i.val]'(by rw [length]; exact i.isLt))

theorem prepare_table_supplied (point : PointCall) (integral : IntegralCall)
    (count : Usize) (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3)
    (start out : Table) (empty : start.val = [])
    (before after : WeightWork) (back : WeightWork → WeightWork)
    (actual : prepare_table point integral count normal tangent patch start before =
      ok (.Ok (), out, after, back)) :
    TableSupplied point integral count normal tangent patch out := by
  obtain ⟨rows, exactList, ordered⟩ :=
    table_loop_rows point integral before count normal tangent patch ⟨0#usize, count⟩
      (fun current => current.budget) start out before after back rfl
      (by rw [empty]; rfl) (by change 0 ≤ count.val; omega) actual
  simp only [empty, List.nil_append] at exactList
  have sourceRows : List.Forall₂
      (fun index => RowSupplied point integral count (wordOfFin count index) normal tangent patch)
        (List.finRange count.val) out.val := by
    have zero : (0#usize).val = 0 := rfl
    simpa only [exactList, zero, List.drop_zero] using ordered
  have size : out.val.length = count.val := sourceRows.length_eq.symm.trans List.length_finRange
  refine ⟨size, fun i => ?_⟩
  have sourceInside : i.val < (List.finRange count.val).length := by rw [List.length_finRange]; exact i.isLt
  have storedInside : i.val < out.val.length := by rw [size]; exact i.isLt
  have row := sourceRows.get sourceInside storedInside
  simpa only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] using row

end
end Navier.XPatchCallerAssemblyCapture

/-- info: 'Navier.XPatchCallerAssemblyCapture.prepare_weight_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.prepare_weight_supplied

/-- info: 'Navier.XPatchCallerAssemblyCapture.prepare_table_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.prepare_table_supplied

/-- info: 'Navier.XPatchCallerAssemblyCapture.RowSupplied.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.RowSupplied.diagonal
