import Max.Fracture.CollectiveFractureNativeCover
import Mathlib.Data.EReal.Basic

/-! The extracted ordered addition scan refines both source partitions. -/

namespace Max.CollectiveFracture.NativeOrdered

open Aeneas Aeneas.Std Result ControlFlow
open MaxCollectiveFractureSource.collective_fracture
open MaxCollectiveFractureSource.collective_fracture.interval
open Max.CollectiveFractureNativeInterval
open ReplayLogic NativeTrace NativeCover

set_option autoImplicit false
set_option maxHeartbeats 1000000

private noncomputable def lowerValue : Option Breakpoint → EReal
  | none => ⊥
  | some e => endpointValue e

private noncomputable def upperValue : Option Breakpoint → EReal
  | none => ⊤
  | some e => endpointValue e

private theorem within_values {lower upper : Option Breakpoint} {x : ℝ} :
    Within lower upper x ↔ lowerValue lower ≤ (x : EReal) ∧ (x : EReal) ≤ upperValue upper := by
  cases lower <;> cases upper <;> simp [Within, lowerValue, upperValue]

private theorem bounds_order {lower upper : Option Breakpoint} {last : Prop}
    (bounds : CellBounds lower upper last) : lowerValue lower < upperValue upper := by
  cases lower <;> cases upper <;> simp [lowerValue, upperValue, EReal.bot_lt_coe, EReal.coe_lt_top]
  exact bounds.ordered _ _ rfl rfl

private structure Cursor (readCell : Nat → Cell) (count index : Nat)
    (lower : Option Breakpoint) : Prop where
  inside : index < count
  lower_le : lowerValue (cellLower readCell index) ≤ lowerValue lower
  ahead : lowerValue lower < upperValue (readCell index).upper

private theorem Cursor.initial {readCell : Nat → Cell} {count : Nat}
    (partition : Partition readCell count) : Cursor readCell count 0 none := by
  exact ⟨partition.positive, le_rfl, bounds_order (partition.bounds 0 partition.positive)⟩

private theorem Cursor.advance {readCell : Nat → Cell} {count index : Nat} {cut : Breakpoint}
    (partition : Partition readCell count) (inside : index < count)
    (atCut : upperValue (readCell index).upper = (endpointValue cut : EReal)) :
    Cursor readCell count (index + 1) (some cut) := by
  have bounds := partition.bounds index inside
  have finite : (readCell index).upper ≠ none := by
    intro empty
    rw [empty, upperValue] at atCut
    exact (EReal.coe_lt_top _).ne' atCut
  have next : index + 1 < count := by
    have notLast := mt bounds.tail.mpr finite
    omega
  have lower : lowerValue (cellLower readCell (index + 1)) = (endpointValue cut : EReal) := by
    cases endp : (readCell index).upper with
    | none => exact (finite endp).elim
    | some e => simpa only [cellLower, endp, lowerValue, upperValue] using atCut
  refine ⟨next, lower.le, ?_⟩
  change (endpointValue cut : EReal) < _
  rw [← lower]
  exact bounds_order (partition.bounds _ next)

private theorem Cursor.stay {readCell : Nat → Cell} {count index : Nat}
    {lower : Option Breakpoint} {cut : Breakpoint}
    (cursor : Cursor readCell count index lower) (moved : lowerValue lower < (endpointValue cut : EReal))
    (ahead : (endpointValue cut : EReal) < upperValue (readCell index).upper) :
    Cursor readCell count index (some cut) :=
  ⟨cursor.inside, cursor.lower_le.trans moved.le, ahead⟩

private def cutUpper : ordered.Cut → Option Breakpoint
  | .Left e | .Right e | .Both e => some e
  | .Tail => none

private theorem cut_endpoint (cut : ordered.Cut) : cut.endpoint = ok (cutUpper cut) := by
  cases cut <;> rfl

private def CutHolds (left right : Option Breakpoint) : ordered.Cut → Prop
  | .Left e => EndpointValid e ∧ upperValue left = (endpointValue e : EReal) ∧
      (endpointValue e : EReal) < upperValue right
  | .Right e => EndpointValid e ∧ upperValue right = (endpointValue e : EReal) ∧
      (endpointValue e : EReal) < upperValue left
  | .Both e => EndpointValid e ∧ upperValue left = (endpointValue e : EReal) ∧
      upperValue right = (endpointValue e : EReal)
  | .Tail => left = none ∧ right = none

private theorem next_cut_sound {left right : Option Breakpoint} {cut : ordered.Cut}
    (hl : EndValid left) (hr : EndValid right)
    (run : ordered.next_cut left right = ok (some cut)) : CutHolds left right cut := by
  cases left with
  | none =>
    cases right with
    | none => cases run; exact ⟨rfl, rfl⟩
    | some r => cases run; exact ⟨hr r rfl, rfl, EReal.coe_lt_top _⟩
  | some l =>
    cases right with
    | none => cases run; exact ⟨hl l rfl, rfl, EReal.coe_lt_top _⟩
    | some r =>
      simp only [ordered.next_cut] at run
      obtain ⟨first, tested, run⟩ := bind_accept run
      cases first
      · cases run
      rename_i first
      have leftOrder := strictly_before_exact (hl l rfl) (hr r rfl) tested
      cases first with
      | true =>
        cases run
        exact ⟨hl l rfl, rfl, EReal.coe_lt_coe_iff.mpr (leftOrder.mp rfl)⟩
      | false =>
        simp only [Bool.false_eq_true, if_false] at run
        obtain ⟨second, tested, run⟩ := bind_accept run
        cases second
        · cases run
        rename_i second
        have rightOrder := strictly_before_exact (hr r rfl) (hl l rfl) tested
        cases second with
        | true =>
          cases run
          exact ⟨hr r rfl, rfl, EReal.coe_lt_coe_iff.mpr (rightOrder.mp rfl)⟩
        | false =>
          cases run
          have equal : endpointValue r = endpointValue l := le_antisymm
            (le_of_not_gt (fun h => by cases leftOrder.mpr h))
            (le_of_not_gt (fun h => by cases rightOrder.mpr h))
          exact ⟨hl l rfl, rfl, congrArg (fun x : ℝ => (x : EReal)) equal⟩

private theorem cut_bounds {left right : Option Breakpoint} {cut : ordered.Cut}
    (facts : CutHolds left right cut) : EndValid (cutUpper cut) ∧
      upperValue (cutUpper cut) = min (upperValue left) (upperValue right) := by
  cases cut with
  | Left e =>
    obtain ⟨valid, leftEnd, beforeRight⟩ := facts
    refine ⟨by simp [cutUpper, EndValid, valid], ?_⟩
    rw [min_eq_left (leftEnd.le.trans beforeRight.le), leftEnd]
    rfl
  | Right e =>
    obtain ⟨valid, rightEnd, beforeLeft⟩ := facts
    refine ⟨by simp [cutUpper, EndValid, valid], ?_⟩
    rw [min_eq_right (rightEnd.le.trans beforeLeft.le), rightEnd]
    rfl
  | Both e =>
    obtain ⟨valid, leftEnd, rightEnd⟩ := facts
    refine ⟨by simp [cutUpper, EndValid, valid], ?_⟩
    rw [leftEnd, rightEnd, min_self]
    rfl
  | Tail =>
    obtain ⟨rfl, rfl⟩ := facts
    simp [cutUpper, EndValid]

private theorem same_cut_sound {left right : Option Breakpoint}
    (run : ordered.same_cut left right = ok true) : left = right := by
  cases left with
  | none => cases right <;> simp_all [ordered.same_cut]
  | some left =>
    cases right with
    | none => simp [ordered.same_cut] at run
    | some right =>
      cases left <;> cases right <;> simp only [ordered.same_cut] at run
      · rename_i l r
        cases l
        cases r
        split at run <;> simp_all
      · cases run
      · cases run
      · split at run
        · split at run
          · split at run <;> simp_all
          · cases run
        · cases run

private abbrev outputCell (trace : Trace) (join : OrderedJoin) := coverCellAt trace (.Ordered join)

structure OrderedCellChecks (trace : Trace) (join : OrderedJoin) (left right : Envelope)
    (i l r : Nat) : Prop where
  winner : (outputCell trace join i).winner.val < branchCount (.Ordered join)
  valid : PolyValid (branchAt trace (.Ordered join) (outputCell trace join i).winner.val)
  sum : arithmetic.sum_matches (branchAt trace left (coverCellAt trace left l).winner.val)
    (branchAt trace right (coverCellAt trace right r).winner.val)
    (branchAt trace (.Ordered join) (outputCell trace join i).winner.val) = ok (some true)
  within : ∀ x, Within (cellLower (outputCell trace join) i) (outputCell trace join i).upper x →
    Within (cellLower (coverCellAt trace left) l) (coverCellAt trace left l).upper x ∧
      Within (cellLower (coverCellAt trace right) r) (coverCellAt trace right r).upper x

def OrderedRow (trace : Trace) (join : OrderedJoin) (left right : Envelope) (i : Nat) : Prop :=
  ∃ l r, l < coverCellCount left ∧ r < coverCellCount right ∧ OrderedCellChecks trace join left right i l r

structure OrderedChecks (trace : Trace) (join : OrderedJoin) (left right : Envelope) : Prop where
  partition : Partition (outputCell trace join) (coverCellCount (.Ordered join))
  positive : 0 < branchCount (.Ordered join)
  cell : ∀ i, i < coverCellCount (.Ordered join) → OrderedRow trace join left right i
  used : ∀ j, j < branchCount (.Ordered join) →
    ∃ i, i < coverCellCount (.Ordered join) ∧ (outputCell trace join i).winner.val = j
  cell_bound : coverCellCount (.Ordered join) + 1 ≤ coverCellCount left + coverCellCount right

private structure CheckedCell (trace : Trace) (join : OrderedJoin) (left right : Envelope)
    (i : Nat) : Prop where
  valid : EndValid (outputCell trace join i).upper
  order : lowerValue (cellLower (outputCell trace join) i) <
    upperValue (outputCell trace join i).upper
  row : OrderedRow trace join left right i

private theorem CheckedCell.bounds {trace : Trace} {join : OrderedJoin} {left right : Envelope}
    {i : Nat} (checked : CheckedCell trace join left right i)
    (tail : (outputCell trace join i).upper = none ↔ i + 1 = coverCellCount (.Ordered join)) :
    CellBounds (cellLower (outputCell trace join) i) (outputCell trace join i).upper
      (i + 1 = coverCellCount (.Ordered join)) := by
  refine ⟨checked.valid, tail, ?_⟩
  intro l u hl hu
  exact EReal.coe_lt_coe_iff.mp (by simpa only [hl, hu, lowerValue, upperValue] using checked.order)

private def WinnersSeen (readCell : Nat → Cell) (index seen : Nat) : Prop :=
  ∀ j, j < seen → ∃ k, k < index ∧ (readCell k).winner.val = j

private theorem mark_seen {readCell : Nat → Cell} {i seen nextSeen next : Usize} {cell : Cell}
    (previous : WinnersSeen readCell i.val seen.val) (here : readCell i.val = cell)
    (nextValue : next.val = i.val + 1)
    (updated : (if cell.winner = seen then seen + 1#usize else ok seen) = ok nextSeen) :
    WinnersSeen readCell next.val nextSeen.val := by
  have priorWinners : WinnersSeen readCell next.val seen.val := by
    intro j hj
    obtain ⟨k, hk, winner⟩ := previous j hj
    exact ⟨k, by omega, winner⟩
  by_cases fresh : cell.winner = seen
  · rw [if_pos fresh] at updated
    exact extend_prefix (ReplayLogic.add_value updated) priorWinners
      ⟨i.val, by omega, by rw [here, fresh]⟩
  · rw [if_neg fresh] at updated
    cases updated
    exact priorWinners

private def FiniteCell (trace : Trace) (join : OrderedJoin) (left right : Envelope)
    (i : Nat) : Prop :=
  (outputCell trace join i).upper ≠ none ∧ CheckedCell trace join left right i

private structure Scan (trace : Trace) (join : OrderedJoin) (left right : Envelope)
    (l r seen i : Nat) : Prop where
  leftCursor : Cursor (coverCellAt trace left) (coverCellCount left) l
    (cellLower (outputCell trace join) i)
  rightCursor : Cursor (coverCellAt trace right) (coverCellCount right) r
    (cellLower (outputCell trace join) i)
  previous : ∀ j, j < i → FiniteCell trace join left right j
  used : WinnersSeen (outputCell trace join) i seen
  advanced : i ≤ l + r

private theorem finish {trace : Trace} {join : OrderedJoin} {left right : Envelope} {i : Nat}
    (previous : ∀ j, j < i → FiniteCell trace join left right j)
    (here : CheckedCell trace join left right i)
    (tail : (outputCell trace join i).upper = none)
    (last : i + 1 = coverCellCount (.Ordered join)) (positive : 0 < branchCount (.Ordered join))
    (used : WinnersSeen (outputCell trace join) (coverCellCount (.Ordered join))
      (branchCount (.Ordered join)))
    (cellBound : coverCellCount (.Ordered join) + 1 ≤ coverCellCount left + coverCellCount right) :
    OrderedChecks trace join left right := by
  have cells (j : Nat) (hj : j < coverCellCount (.Ordered join)) :
      CellBounds (cellLower (outputCell trace join) j) (outputCell trace join j).upper
        (j + 1 = coverCellCount (.Ordered join)) ∧ OrderedRow trace join left right j := by
    by_cases atTail : j = i
    · subst j
      exact ⟨here.bounds (by simp [tail, last]), here.row⟩
    · obtain ⟨finite, checked⟩ := previous j (by omega)
      have notLast : j + 1 ≠ coverCellCount (.Ordered join) := by omega
      exact ⟨checked.bounds (by simp [finite, notLast]), checked.row⟩
  exact ⟨⟨by omega, fun j hj => (cells j hj).1⟩, positive, fun j hj => (cells j hj).2, used, cellBound⟩

private abbrev State := Usize × Usize × Usize × Usize

private def Invariant (trace : Trace) (join : OrderedJoin) (left right : Envelope) : State → Prop
  | (l, r, seen, i) => Scan trace join left right l.val r.val seen.val i.val

private abbrev Check := core.result.Result Usize Fault

private abbrev FlowHolds (trace : Trace) (join : OrderedJoin) (left right : Envelope) :
    ControlFlow State Check → Prop
  | .cont next => Invariant trace join left right next
  | .done result => okPost (fun _ => OrderedChecks trace join left right) result

private theorem check_step {trace : Trace} {join : OrderedJoin} {left right : Envelope}
    {fuel l r seen i : Usize} {flow : ControlFlow State Check}
    (leftPartition : Partition (coverCellAt trace left) (coverCellCount left))
    (rightPartition : Partition (coverCellAt trace right) (coverCellCount right))
    (scan : Scan trace join left right l.val r.val seen.val i.val)
    (run : ordered.check_add_loop.body trace.nodes trace.joins trace.polynomials trace.kept
      trace.cells join left right fuel l r seen i = ok flow) : FlowHolds trace join left right flow := by
  by_cases past : i ≥ join.cells.len
  · simp only [ordered.check_add_loop.body, past, if_true] at run
    cases run
    trivial
  simp only [ordered.check_add_loop.body, past, if_false] at run
  obtain ⟨leftCell, leftRead, run⟩ := bind_accept run
  obtain ⟨rightCell, rightRead, run⟩ := bind_accept run
  obtain ⟨choice, cutRun, run⟩ := bind_accept run
  cases choice
  · cases run
    trivial
  rename_i cut
  obtain ⟨cell, cellRead, run⟩ := bind_accept run
  obtain ⟨upper, endpointRun, run⟩ := bind_accept run
  rw [cut_endpoint] at endpointRun
  cases endpointRun
  obtain ⟨same, sameRun, run⟩ := bind_accept run
  cases same
  · cases run
    trivial
  by_cases outside : cell.winner ≥ join.branches.len
  · simp [outside] at run
    cases run
    trivial
  simp only [if_true, outside, if_false] at run
  by_cases skipped : cell.winner > seen
  · simp [skipped] at run
    cases run
    trivial
  simp only [skipped, if_false] at run
  obtain ⟨sum, sumRead, run⟩ := bind_accept run
  obtain ⟨valid, validRun, run⟩ := bind_accept run
  cases valid
  · cases run
    trivial
  obtain ⟨leftPoly, leftBranch, run⟩ := bind_accept run
  obtain ⟨rightPoly, rightBranch, run⟩ := bind_accept run
  obtain ⟨test, matchRun, run⟩ := bind_accept run
  obtain ⟨result, required, run⟩ := bind_accept run
  cases result
  case Err => cases run; trivial
  rename_i payload
  cases payload
  obtain ⟨nextSeen, mark, run⟩ := bind_accept run
  obtain ⟨next, increment, run⟩ := bind_accept run
  have nextValue : next.val = i.val + 1 := ReplayLogic.add_value increment
  have leftEq : coverCellAt trace left l.val = leftCell := cover_cell_sound leftRead
  have rightEq : coverCellAt trace right r.val = rightCell := cover_cell_sound rightRead
  have cellEq : outputCell trace join i.val = cell := cover_cell_sound cellRead
  have cutFacts : CutHolds (coverCellAt trace left l.val).upper
      (coverCellAt trace right r.val).upper cut :=
    next_cut_sound (leftPartition.bounds _ scan.leftCursor.inside).valid
      (rightPartition.bounds _ scan.rightCursor.inside).valid
      (by simpa only [leftEq, rightEq] using cutRun)
  have outUpper : (outputCell trace join i.val).upper = cutUpper cut := by
    rw [cellEq]
    exact same_cut_sound sameRun
  have winner : (outputCell trace join i.val).winner.val < branchCount (.Ordered join) := by
    rw [cellEq, count_ordered]
    exact lt_of_not_ge (fun h => outside ((UScalar.le_equiv _ _).mpr h))
  have selected := cut_bounds cutFacts
  have moved : lowerValue (cellLower (outputCell trace join) i.val) < upperValue (cutUpper cut) := by
    rw [selected.2]
    exact lt_min scan.leftCursor.ahead scan.rightCursor.ahead
  have checked : CheckedCell trace join left right i.val := by
    refine ⟨by rw [outUpper]; exact selected.1, by rw [outUpper]; exact moved,
      ⟨l.val, r.val, scan.leftCursor.inside, scan.rightCursor.inside, ⟨winner, ?_, ?_, ?_⟩⟩⟩
    · rw [cellEq, branch_sound sumRead]
      exact poly_valid_sound validRun
    · simpa only [leftEq, rightEq, cellEq, branch_sound leftBranch, branch_sound rightBranch,
        branch_sound sumRead, require_sound required] using matchRun
    · intro x inCell
      obtain ⟨above, below⟩ := within_values.mp inCell
      rw [outUpper, selected.2] at below
      exact ⟨within_values.mpr ⟨scan.leftCursor.lower_le.trans above, below.trans (min_le_left _ _)⟩,
        within_values.mpr ⟨scan.rightCursor.lower_le.trans above, below.trans (min_le_right _ _)⟩⟩
  have used : WinnersSeen (outputCell trace join) next.val nextSeen.val :=
    mark_seen scan.used cellEq nextValue mark
  have checkedPrefix (finite : cutUpper cut ≠ none) :
      ∀ j, j < next.val → FiniteCell trace join left right j :=
    extend_prefix nextValue scan.previous ⟨by rwa [outUpper], checked⟩
  have nextLower : cellLower (outputCell trace join) next.val = cutUpper cut := by
    simp only [nextValue, cellLower, outUpper]
  have advanced := scan.advanced
  cases cut with
  | Left endpoint =>
    obtain ⟨nextLeft, advance, run⟩ := bind_accept run
    cases run
    have advanceValue : nextLeft.val = l.val + 1 := ReplayLogic.add_value advance
    refine ⟨?_, ?_, checkedPrefix (by simp [cutUpper]), used, ?_⟩
    · rw [advanceValue, nextLower]
      exact Cursor.advance leftPartition scan.leftCursor.inside cutFacts.2.1
    · rw [nextLower]
      exact scan.rightCursor.stay moved cutFacts.2.2
    · omega
  | Right endpoint =>
    obtain ⟨nextRight, advance, run⟩ := bind_accept run
    cases run
    have advanceValue : nextRight.val = r.val + 1 := ReplayLogic.add_value advance
    refine ⟨?_, ?_, checkedPrefix (by simp [cutUpper]), used, ?_⟩
    · rw [nextLower]
      exact scan.leftCursor.stay moved cutFacts.2.2
    · rw [advanceValue, nextLower]
      exact Cursor.advance rightPartition scan.rightCursor.inside cutFacts.2.1
    · omega
  | Both endpoint =>
    obtain ⟨nextLeft, advanceLeft, run⟩ := bind_accept run
    obtain ⟨nextRight, advanceRight, run⟩ := bind_accept run
    cases run
    have leftValue : nextLeft.val = l.val + 1 := ReplayLogic.add_value advanceLeft
    have rightValue : nextRight.val = r.val + 1 := ReplayLogic.add_value advanceRight
    refine ⟨?_, ?_, checkedPrefix (by simp [cutUpper]), used, ?_⟩
    · rw [leftValue, nextLower]
      exact Cursor.advance leftPartition scan.leftCursor.inside cutFacts.2.1
    · rw [rightValue, nextLower]
      exact Cursor.advance rightPartition scan.rightCursor.inside cutFacts.2.2
    · omega
  | Tail =>
    by_cases last : next = join.cells.len
    · by_cases allSeen : nextSeen = join.branches.len
      · simp [last, allSeen] at run
        cases run
        have lastIndex : next.val = coverCellCount (.Ordered join) := congrArg UScalar.val last
        have seenCount : nextSeen.val = branchCount (.Ordered join) := congrArg UScalar.val allSeen
        have leftInside := scan.leftCursor.inside
        have rightInside := scan.rightCursor.inside
        exact finish scan.previous checked outUpper (nextValue.symm.trans lastIndex)
          ((Nat.zero_le _).trans_lt winner) (by simpa only [lastIndex, seenCount] using used) (by omega)
      · simp [last, allSeen] at run
        cases run
        trivial
    · simp [last] at run
      cases run
      trivial

/-- A successful ordered scan certifies a common refinement and every stored winning sum. -/
theorem check_add_sound {trace : Trace} {join : OrderedJoin} {left right : Envelope}
    {fuel remaining : Usize} (run : ordered.check_add trace join left right fuel = ok (.Ok remaining))
    (leftPartition : Partition (coverCellAt trace left) (coverCellCount left))
    (rightPartition : Partition (coverCellAt trace right) (coverCellCount right)) :
    OrderedChecks trace join left right := by
  unfold ordered.check_add at run
  obtain ⟨admitted, _, run⟩ := bind_accept run
  cases admitted with
  | Err _ => cases run
  | Ok fuel =>
    let body : State → Result (ControlFlow State Check) := fun (l, r, seen, i) =>
      ordered.check_add_loop.body trace.nodes trace.joins trace.polynomials trace.kept
        trace.cells join left right fuel l r seen i
    change loop body (0#usize, 0#usize, 0#usize, 0#usize) = ok (.Ok remaining) at run
    have initial : Invariant trace join left right (0#usize, 0#usize, 0#usize, 0#usize) :=
      ⟨Cursor.initial leftPartition, Cursor.initial rightPartition, by simp,
        by simp [WinnersSeen], by simp⟩
    apply loop_accept body (Invariant trace join left right)
      (okPost fun _ => OrderedChecks trace join left right) _ _ initial _ run
    rintro ⟨l, r, seen, i⟩ inv flow step
    cases flow <;> exact check_step leftPartition rightPartition inv step

end Max.CollectiveFracture.NativeOrdered
