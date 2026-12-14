import Navier.XPatchCallerAssemblyCapture.AssemblyFuns
import Navier.PeriodicPatchTractionSource.SharedArithmetic
import Aeneas.Std.RangeIter
import Aeneas.Std.Scalar.CoreConvertNum

/-! The emitted table reborrows preserve the complete final forward budget
when the successful weight suppliers preserve each later budget. -/

namespace Navier.XPatchCallerAssemblyCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierXPatchCallerAssemblyCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch
  (PeriodicPatch3 PatchTraction3Error RationalTurn3 TurnSpan3
    prepare_weight prepare_table prepare_table_loop prepare_tables prepare_tables_loop)
open cartesian.stokes3.stress.patch.weights (PatchWeight3)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false

noncomputable section

abbrev TableRow := Std.Array PatchWeight3 2#usize
abbrev Table := alloc.vec.Vec TableRow

/-- The callback returns the later budget by word identity, including its
remaining debit allowance and cancellation observations. -/
def PreservesBudget (restore : WeightWork → WeightWork) : Prop :=
  ∀ later, (restore later).budget = later.budget

/-- Both successful supplier effects preserve every later budget through
their backward callback. -/
structure WeightBudgetLaws (point : PointCall) (integral : IntegralCall) : Prop where
  point : ∀ (count index : Usize) (offset : U8) (plane : RationalTurn3)
    (before after : WeightWork) (word : PatchWeight3) (restore : WeightWork → WeightWork),
    point count index offset plane before = ok (.Ok word, after, restore) → PreservesBudget restore
  integral : ∀ (count index : Usize) (offset : U8) (start : RationalTurn3) (span : TurnSpan3)
    (before after : WeightWork) (word : PatchWeight3) (restore : WeightWork → WeightWork),
    integral count index offset start span before = ok (.Ok word, after, restore) → PreservesBudget restore

/-- The wrapper retains the provider's action on a later budget. -/
theorem prepare_weight_preserves_budget (point : PointCall) (integral : IntegralCall)
    (laws : WeightBudgetLaws point integral) (count index : Usize) (offset : U8)
    (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3)
    (before after : WeightWork) (word : PatchWeight3) (back : WeightWork → WeightWork)
    (actual : prepare_weight point integral count index offset normal tangent patch before =
      ok (.Ok word, after, back)) : PreservesBudget back := by
  have finish (effect : WeightEffect)
      (preserves : ∀ restore, effect = ok (.Ok word, after, restore) → PreservesBudget restore)
      (ran : (do
        let (status, current, restore) ← effect
        ok (status, current, fun later => {before with budget := (restore later).budget})) =
        ok (.Ok word, after, back)) : PreservesBudget back := by
    obtain ⟨⟨status, current, restore⟩, called, returned⟩ := bind_success effect _ _ ran
    have same := Result.ok.inj returned
    have statusEq : status = .Ok word := congrArg Prod.fst same
    have afterEq : current = after := congrArg (fun r => r.2.1) same
    have backEq : (fun later => {before with budget := (restore later).budget}) = back :=
      congrArg (fun r => r.2.2) same
    rw [statusEq, afterEq] at called
    rw [← backEq]
    exact preserves restore called
  unfold prepare_weight at actual
  obtain ⟨⟨status, polled⟩, charged, rest⟩ :=
    bind_success (cartesian.stokes3.Stokes3Budget.charge before.budget 1#usize) _ _ actual
  cases status
  case Err reason => cases rest
  rename_i accepted
  cases accepted
  cases normal with
  | false =>
    obtain ⟨start, _, rest⟩ := bind_success (Std.Array.index_usize patch.starts tangent) _ _ rest
    obtain ⟨span, _, rest⟩ := bind_success (Std.Array.index_usize patch.spans tangent) _ _ rest
    exact finish (integral count index offset start span {before with budget := polled})
      (fun restore => laws.integral count index offset start span _ after word restore) rest
  | true =>
    exact finish (point count index offset patch.plane {before with budget := polled})
      (fun restore => laws.point count index offset patch.plane _ after word restore) rest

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

private theorem table_loop_preserves (point : PointCall) (integral : IntegralCall)
    (laws : WeightBudgetLaws point integral) (seed : WeightWork)
    (count : Usize) (normal : Bool) (tangent : Usize) (patch : PeriodicPatch3)
    (cursor : Cursor) (back : BorrowBack) (start out : Table)
    (work doneWork : WeightWork) (doneBack : WeightWork → WeightWork)
    (lawful : ∀ later, back later = later.budget)
    (actual : prepare_table_loop point integral seed cursor back count normal tangent patch start work =
      ok (.Ok (), out, doneWork, doneBack)) : PreservesBudget doneBack := by
  have walk : ∀ remaining : Nat, ∀ (range : Cursor) (prior : Table) (initial : WeightWork)
      (restore : BorrowBack), range.end.val - range.start.val = remaining →
      (∀ later, restore later = later.budget) →
      prepare_table_loop point integral seed range restore count normal tangent patch prior initial =
        ok (.Ok (), out, doneWork, doneBack) → PreservesBudget doneBack := by
    intro remaining
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro range prior initial restore rank preserves ran
      rw [table_unroll] at ran
      by_cases inside : range.start.val < range.end.val
      · obtain ⟨⟨item, next⟩, read, indexEq, increment, nextEnd⟩ := spec_imp_exists
          (core.iter.range.IteratorRange.next_Usize_some_spec range inside)
        subst item
        have less : next.end.val - next.start.val < remaining := by rw [nextEnd, increment]; omega
        simp! only [prepare_table_loop.body, read, bind_tc_ok] at ran
        cases first : prepare_weight point integral count range.start 1#u8 normal tangent patch initial with
        | fail reason => rw [first] at ran; cases ran
        | div => rw [first] at ran; cases ran
        | ok added =>
          obtain ⟨firstStatus, middle, firstBack⟩ := added
          rw [first] at ran
          cases firstStatus
          case Err reason => cases ran
          rename_i half
          simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at ran
          cases second : prepare_weight point integral count range.start 2#u8 normal tangent patch middle with
          | fail reason => rw [second] at ran; cases ran
          | div => rw [second] at ran; cases ran
          | ok appended =>
            obtain ⟨secondStatus, after, secondBack⟩ := appended
            rw [second] at ran
            cases secondStatus
            case Err reason => cases ran
            rename_i whole
            simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at ran
            cases push : alloc.vec.Vec.push prior (Std.Array.make 2#usize [half, whole]) with
            | fail reason => rw [push] at ran; cases ran
            | div => rw [push] at ran; cases ran
            | ok grown =>
              rw [push] at ran
              have firstLaw := prepare_weight_preserves_budget point integral laws count range.start 1#u8
                normal tangent patch initial middle half firstBack first
              have secondLaw := prepare_weight_preserves_budget point integral laws count range.start 2#u8
                normal tangent patch middle after whole secondBack second
              refine smaller _ less next grown after _ rfl ?_ ran
              intro later
              calc
                _ = (firstBack {middle with budget := (secondBack later).budget}).budget :=
                  preserves {initial with budget := (firstBack {middle with budget := (secondBack later).budget}).budget}
                _ = (secondBack later).budget := firstLaw _
                _ = later.budget := secondLaw later
      · obtain ⟨⟨item, next⟩, read, itemEq, nextEq⟩ := spec_imp_exists
          (core.iter.range.IteratorRange.next_Usize_none_spec range (by omega))
        subst item next
        simp only [prepare_table_loop.body, read, bind_tc_ok] at ran
        have same : (fun later : WeightWork =>
            {seed with budget := restore {initial with budget := later.budget}}) = doneBack :=
          congrArg (fun value : TableOutput => value.2.2.2) (Result.ok.inj ran)
        rw [← same]
        intro later
        exact preserves {initial with budget := later.budget}
  exact walk _ cursor start work back rfl lawful actual

/-- Each axis traversal preserves the later budget through both offsets of
each visited row, in the emitted iterator's order. -/
theorem prepare_table_preserves_budget (point : PointCall) (integral : IntegralCall)
    (laws : WeightBudgetLaws point integral) (count : Usize) (normal : Bool) (tangent : Usize)
    (patch : PeriodicPatch3) (start out : Table) (before after : WeightWork) (back : WeightWork → WeightWork)
    (actual : prepare_table point integral count normal tangent patch start before =
      ok (.Ok (), out, after, back)) : PreservesBudget back :=
  table_loop_preserves point integral laws before count normal tangent patch ⟨0#usize, count⟩
    (fun later => later.budget) start out before after back (fun _ => rfl) actual

private abbrev AxisTables := Std.Array Table 3#usize
private abbrev Shape := Std.Array Usize 3#usize
private abbrev TableResult := core.result.Result (U64 × U64) PatchTraction3Error × AxisTables × Stokes3Budget

private def arrayAt {T : Type} {n : Usize} (values : Std.Array T n) (index : Fin n.val) : T :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

private theorem array_read {T : Type} {n : Usize} (values : Std.Array T n) (index : Usize)
    (inside : index.val < n.val) :
    Std.Array.index_usize values index = ok (arrayAt values ⟨index.val, inside⟩) := by
  have bound : index.val < values.length := by rw [Std.Array.length, values.property]; exact inside
  obtain ⟨_, called, read⟩ := spec_imp_exists (Std.Array.index_usize_spec _ _ bound)
  simpa only [arrayAt, read] using called

private theorem set_at {T : Type} {n : Usize} (values : Std.Array T n) (index : Usize)
    (inside : index.val < n.val) (value : T) :
    arrayAt (values.set index value) ⟨index.val, inside⟩ = value := by
  simp only [arrayAt, Std.Array.set_val_eq, List.getElem_set_self]

private theorem set_other {T : Type} {n : Usize} (values : Std.Array T n) (index : Usize)
    (slot : Fin n.val) (value : T) (distinct : index.val ≠ slot.val) :
    arrayAt (values.set index value) slot = arrayAt values slot := by
  simp only [arrayAt, Std.Array.set_val_eq, List.getElem_set_ne distinct]

private abbrev slotX : Fin (3#usize).val := ⟨0, by decide⟩
private abbrev slotY : Fin (3#usize).val := ⟨1, by decide⟩
private abbrev slotZ : Fin (3#usize).val := ⟨2, by decide⟩

private def xTangents : Std.Array Usize 2#usize := Std.Array.make 2#usize [1#usize, 2#usize]

private theorem tables_unroll (point : PointCall) (integral : IntegralCall)
    (cursor : Cursor) (back : BorrowBack) (shape : Shape) (patch : PeriodicPatch3)
    (tables : AxisTables) (work : WeightWork) :
    prepare_tables_loop point integral cursor back shape 0#usize xTangents patch tables work =
      match prepare_tables_loop.body point integral shape 0#usize xTangents patch cursor back tables work with
      | .ok (.cont (next, backNext, tablesNext, after)) =>
        prepare_tables_loop point integral next backNext shape 0#usize xTangents patch tablesNext after
      | .ok (.done output) => ok output
      | .fail error => .fail error
      | .div => .div := by
  unfold prepare_tables_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases prepare_tables_loop.body point integral shape 0#usize xTangents patch cursor back tables work with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done returned => rfl
    | cont state =>
      rcases state with ⟨next, backward, result, after⟩
      rfl

private theorem advance_axis (point : PointCall) (integral : IntegralCall)
    (axis next : Usize) (inside : axis.val < (3#usize).val)
    (increment : next.val = axis.val + 1)
    (back : BorrowBack) (shape : Shape) (patch : PeriodicPatch3) (start : AxisTables)
    (work : WeightWork) (costs : U64 × U64) (out : AxisTables) (after : Stokes3Budget)
    (actual : prepare_tables_loop point integral ⟨axis, 3#usize⟩ back shape 0#usize xTangents
      patch start work = ok (.Ok costs, out, after)) :
    ∃ table passed restore,
      prepare_table point integral (arrayAt shape ⟨axis.val, inside⟩) (axis = 0#usize)
        (core.convert.num.FromUsizeBool.from (axis = 2#usize)) patch
        (arrayAt start ⟨axis.val, inside⟩) work = ok (.Ok (), table, passed, restore) ∧
      prepare_tables_loop point integral ⟨next, 3#usize⟩
        (fun ww => back { work with budget := (restore ww).budget }) shape 0#usize xTangents
        patch (start.set axis table) passed = ok (.Ok costs, out, after) := by
  have ran := actual
  rw [tables_unroll] at ran
  obtain ⟨⟨item, newRange⟩, read, itemEq, newStart, newEnd⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec (⟨axis, 3#usize⟩ : Cursor) inside)
  have sameStart : newRange.start = next := UScalar.eq_of_val_eq (newStart.trans increment.symm)
  have sameRange : newRange = (⟨next, 3#usize⟩ : Cursor) := by cases newRange; simp_all
  subst item newRange
  have readTangents : Std.Array.index_usize xTangents 1#usize = ok 2#usize := rfl
  have readTable : Std.Array.index_mut_usize start axis =
      ok (arrayAt start ⟨axis.val, inside⟩, start.set axis) := by
    simp only [Std.Array.index_mut_usize, array_read start axis inside, bind_tc_ok]
  simp! only [prepare_tables_loop.body, read, array_read shape axis inside, readTangents,
    readTable, lift, bind_tc_ok] at ran
  cases step : prepare_table point integral (arrayAt shape ⟨axis.val, inside⟩) (axis = 0#usize)
      (core.convert.num.FromUsizeBool.from (axis = 2#usize)) patch
      (arrayAt start ⟨axis.val, inside⟩) work with
  | fail reason => rw [step] at ran; cases ran
  | div => rw [step] at ran; cases ran
  | ok args =>
    obtain ⟨status, table, passed, restore⟩ := args
    rw [step] at ran
    cases status
    case Err reason => cases ran
    rename_i response
    cases response
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at ran
    exact ⟨table, passed, restore, rfl, ran⟩

private theorem finish_axes (point : PointCall) (integral : IntegralCall)
    (back : BorrowBack) (shape : Shape) (patch : PeriodicPatch3) (start out : AxisTables)
    (work : WeightWork) (costs : U64 × U64) (after : Stokes3Budget)
    (actual : prepare_tables_loop point integral ⟨3#usize, 3#usize⟩ back shape 0#usize xTangents
      patch start work = ok (.Ok costs, out, after)) : start = out ∧ costs = (work.modes, work.calls) ∧ after = back work := by
  have ran := actual
  rw [tables_unroll] at ran
  let cursor : Cursor := ⟨3#usize, 3#usize⟩
  obtain ⟨⟨item, next⟩, read, itemEq, nextEq⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_none_spec cursor (by decide))
  subst item next
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨3#usize, 3#usize⟩ : Cursor) = ok (none, cursor) at read
  simp only [prepare_tables_loop.body, read, bind_tc_ok] at ran
  have equal := Result.ok.inj ran
  exact ⟨congrArg (fun value : TableResult => value.2.1) equal,
    (core.result.Result.Ok.inj (congrArg Prod.fst equal)).symm,
    (congrArg (fun value : TableResult => value.2.2) equal).symm⟩

/-- The three actual calls in axis order and the final forward budget used
by sample preparation. -/
structure XTableScan (point : PointCall) (integral : IntegralCall)
    (shape : Shape) (patch : PeriodicPatch3) (startX startY startZ : Table)
    (initial after : Stokes3Budget) (costs : U64 × U64) (out : AxisTables) where
  afterX : WeightWork
  afterY : WeightWork
  afterZ : WeightWork
  backX : WeightWork → WeightWork
  backY : WeightWork → WeightWork
  backZ : WeightWork → WeightWork
  x : prepare_table point integral (arrayAt shape slotX) true 0#usize patch
    startX {budget := initial, modes := 0#u64, calls := 0#u64} =
      ok (.Ok (), arrayAt out slotX, afterX, backX)
  y : prepare_table point integral (arrayAt shape slotY) false 0#usize patch startY afterX =
    ok (.Ok (), arrayAt out slotY, afterY, backY)
  z : prepare_table point integral (arrayAt shape slotZ) false 1#usize patch startZ afterY =
    ok (.Ok (), arrayAt out slotZ, afterZ, backZ)
  counts : costs = (afterZ.modes, afterZ.calls)
  budget : after = afterZ.budget

/-- The successful emitted X table preparation transfers the actual final
forward budget to the caller, including its cancellation trace. -/
theorem prepare_x_tables_scan (point : PointCall) (integral : IntegralCall)
    (laws : WeightBudgetLaws point integral) (shape : Shape) (patch : PeriodicPatch3)
    (startX startY startZ : Table) (budget after : Stokes3Budget) (costs : U64 × U64) (out : AxisTables)
    (actual : prepare_tables point integral shape 0#usize xTangents patch
      (Std.Array.make 3#usize [startX, startY, startZ]) budget = ok (.Ok costs, out, after)) :
    Nonempty (XTableScan point integral shape patch startX startY startZ budget after costs out) := by
  let initial : WeightWork := {budget, modes := 0#u64, calls := 0#u64}
  let reserved : AxisTables := Std.Array.make 3#usize [startX, startY, startZ]
  obtain ⟨tableX, passedX, backX, calledX, nextY⟩ := advance_axis point integral
    0#usize 1#usize (by decide) rfl (fun ww => ww.budget) shape patch reserved initial costs out after actual
  obtain ⟨tableY, passedY, backY, calledY, nextZ⟩ := advance_axis point integral
    1#usize 2#usize (by decide) rfl _ shape patch _ passedX costs out after nextY
  obtain ⟨tableZ, passedZ, backZ, calledZ, nextEnd⟩ := advance_axis point integral
    2#usize 3#usize (by decide) rfl _ shape patch _ passedY costs out after nextZ
  obtain ⟨published, costsEq, budgetEq⟩ := finish_axes point integral _ shape patch _ out passedZ costs after nextEnd
  have stillY : arrayAt (reserved.set 0#usize tableX) slotY = startY :=
    (set_other reserved 0#usize slotY tableX (by decide)).trans rfl
  have stillZ : arrayAt ((reserved.set 0#usize tableX).set 1#usize tableY) slotZ = startZ :=
    (set_other _ 1#usize slotZ tableY (by decide)).trans
      ((set_other reserved 0#usize slotZ tableX (by decide)).trans rfl)
  change prepare_table point integral (arrayAt shape slotX) true 0#usize patch startX initial =
    ok (.Ok (), tableX, passedX, backX) at calledX
  change prepare_table point integral (arrayAt shape slotY) false 0#usize patch
    (arrayAt (reserved.set 0#usize tableX) slotY) passedX =
    ok (.Ok (), tableY, passedY, backY) at calledY
  change prepare_table point integral (arrayAt shape slotZ) false 1#usize patch
    (arrayAt ((reserved.set 0#usize tableX).set 1#usize tableY) slotZ) passedY =
    ok (.Ok (), tableZ, passedZ, backZ) at calledZ
  rw [stillY] at calledY
  rw [stillZ] at calledZ
  have keepX : arrayAt (((reserved.set 0#usize tableX).set 1#usize tableY).set 2#usize tableZ) slotX = tableX :=
    (set_other _ 2#usize slotX tableZ (by decide)).trans
      ((set_other _ 1#usize slotX tableY (by decide)).trans (set_at reserved 0#usize (by decide) tableX))
  have keepY : arrayAt (((reserved.set 0#usize tableX).set 1#usize tableY).set 2#usize tableZ) slotY = tableY :=
    (set_other _ 2#usize slotY tableZ (by decide)).trans (set_at _ 1#usize (by decide) tableY)
  have keepZ : arrayAt (((reserved.set 0#usize tableX).set 1#usize tableY).set 2#usize tableZ) slotZ = tableZ :=
    set_at _ 2#usize (by decide) tableZ
  have lawX := prepare_table_preserves_budget point integral laws _ true 0#usize patch
    startX tableX initial passedX backX calledX
  have lawY := prepare_table_preserves_budget point integral laws _ false 0#usize patch
    startY tableY passedX passedY backY calledY
  have lawZ := prepare_table_preserves_budget point integral laws _ false 1#usize patch
    startZ tableZ passedY passedZ backZ calledZ
  have forwarded : after = passedZ.budget := by
    change after = (backX {passedX with budget :=
      (backY {passedY with budget := (backZ passedZ).budget}).budget}).budget at budgetEq
    rw [budgetEq, lawX, lawY, lawZ]
  refine ⟨⟨passedX, passedY, passedZ, backX, backY, backZ, ?_, ?_, ?_, costsEq, forwarded⟩⟩
  · rw [← published, keepX]; exact calledX
  · rw [← published, keepY]; exact calledY
  · rw [← published, keepZ]; exact calledZ

end
end Navier.XPatchCallerAssemblyCapture

/-- info: 'Navier.XPatchCallerAssemblyCapture.prepare_x_tables_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.prepare_x_tables_scan
