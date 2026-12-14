import Max.Fracture.CollectiveFractureNativeTrace
import Max.Fracture.CollectiveFractureNativeInterval

/-! Successful native interval scans preserve the minimum of the candidate polynomials. -/

namespace Max.CollectiveFracture.NativeCover

open Aeneas Aeneas.Std Result ControlFlow
open MaxCollectiveFractureSource.collective_fracture
open MaxCollectiveFractureSource.collective_fracture.interval
open Max.CollectiveFractureNativeInterval
open ReplayLogic NativeTrace

set_option autoImplicit false
set_option maxHeartbeats 1000000

private abbrev Check := core.result.Result Unit Fault

private def OnOk (p : Prop) : Check → Prop
  | .Ok _ => p
  | .Err _ => True

private abbrev FlowHolds {S : Type} (inv : S → Prop) (p : Prop) :
    ControlFlow S Check → Prop
  | .cont next => inv next
  | .done result => OnOk p result

/-- Every kept offset has a corresponding reconstructed candidate. -/
def KeptInside (trace : Trace) (stage : Stage) : Prop :=
  ∀ j, j < stage.kept.len.val → keptAt trace stage j < stage.candidates.len.val

private theorem check_kept_sound {trace : Trace} {stage : Stage}
    (run : check_kept trace stage = ok (.Ok ())) : KeptInside trace stage := by
  let inv (i : Usize) : Prop :=
    ∀ j, j < i.val → keptAt trace stage j < stage.candidates.len.val
  have step (i : Usize) (hi : inv i) (flow : ControlFlow Usize Check)
      (r : check_kept_loop.body trace.kept stage i = ok flow) :
      FlowHolds inv (KeptInside trace stage) flow := by
    by_cases stop : i ≥ stage.kept.len
    · simp only [check_kept_loop.body, stop, if_true] at r
      cases r
      exact fun j hj => hi j (hj.trans_le ((UScalar.le_equiv _ _).mp stop))
    · simp only [check_kept_loop.body, stop, if_false] at r
      obtain ⟨slot, slotRun, r⟩ := bind_accept r
      obtain ⟨off, offRun, r⟩ := bind_accept r
      by_cases bad : off ≥ stage.candidates.len
      · simp only [bad, if_true] at r
        cases r
        trivial
      · simp only [bad, if_false] at r
        obtain ⟨next, nextRun, r⟩ := bind_accept r
        cases r
        have nextValue := add_value nextRun
        have slotValue := add_value slotRun
        have value := read_value offRun
        rw [slotValue] at value
        have here : keptAt trace stage i.val = off.val := by simp [keptAt, value]
        intro j hj
        change j < next.val at hj
        by_cases atRow : j = i.val
        · subst j
          rw [here]
          change ¬stage.candidates.len ≤ off at bad
          rw [UScalar.le_equiv] at bad
          omega
        · apply hi
          change next.val = i.val + 1 at nextValue
          omega
  change loop (check_kept_loop.body trace.kept stage) 0#usize = ok (.Ok ()) at run
  apply loop_accept _ inv (OnOk (KeptInside trace stage)) _ _ (by simp [inv]) _ run
  intro i hi flow r
  cases flow <;> exact step i hi _ r

private def RowChecks (trace : Trace) (stage : Stage) (winner : Polynomial)
    (lower upper : Option Breakpoint) (n : Nat) : Prop :=
  ∀ j, j < n → dominates winner (candidateAt trace stage j) lower upper = ok (some true)

private theorem interval_rows {trace : Trace} {stage : Stage} {winner : Polynomial}
    {lower upper : Option Breakpoint}
    (run : check_interval_loop trace.nodes trace.joins trace.polynomials trace.kept trace.cells
      stage.candidates stage.kept.start stage.kept.len stage.cells upper lower winner 0#usize =
        ok (.Ok ())) : RowChecks trace stage winner lower upper stage.candidates.len.val := by
  let body i := check_interval_loop.body trace.nodes trace.joins trace.polynomials trace.kept
    trace.cells stage.candidates stage.kept.start stage.kept.len stage.cells upper lower winner i
  let inv (i : Usize) := RowChecks trace stage winner lower upper i.val
  let post := RowChecks trace stage winner lower upper stage.candidates.len.val
  have step (i : Usize) (hi : inv i) (flow : ControlFlow Usize Check)
      (r : body i = ok flow) : FlowHolds inv post flow := by
    by_cases stop : i ≥ stage.candidates.len
    · simp only [body, check_interval_loop.body, stop, if_true] at r
      cases r
      exact fun j hj => hi j (hj.trans_le ((UScalar.le_equiv _ _).mp stop))
    · simp only [body, check_interval_loop.body, stop, if_false] at r
      obtain ⟨polynomial, lookup, r⟩ := bind_accept r
      obtain ⟨test, compares, r⟩ := bind_accept r
      obtain ⟨result, required, r⟩ := bind_accept r
      cases result with
      | Err _ => cases r; trivial
      | Ok payload =>
        cases payload
        obtain ⟨next, inc, r⟩ := bind_accept r
        cases r
        have nextValue := add_value inc
        change next.val = i.val + 1 at nextValue
        have value : candidateAt trace stage i.val = polynomial := candidate_sound lookup
        have passed := require_sound required
        intro j hj
        change j < next.val at hj
        by_cases atRow : j = i.val
        · subst j
          simpa only [value, passed] using compares
        · exact hi j (by omega)
  change loop body 0#usize = ok (.Ok ()) at run
  apply loop_accept body inv (OnOk post) _ _ (by simp [inv, RowChecks]) _ run
  intro i hi flow r
  cases flow <;> exact step i hi _ r

def cellLower (readCell : Nat → Cell) : Nat → Option Breakpoint
  | 0 => none
  | i + 1 => (readCell i).upper

def EndValid (endp : Option Breakpoint) : Prop :=
  ∀ e, endp = some e → EndpointValid e

structure CellBounds (lower upper : Option Breakpoint) (last : Prop) : Prop where
  valid : EndValid upper
  tail : upper = none ↔ last
  ordered : ∀ l u, lower = some l → upper = some u → endpointValue l < endpointValue u

structure Partition (readCell : Nat → Cell) (count : Nat) : Prop where
  positive : 0 < count
  bounds : ∀ i, i < count → CellBounds (cellLower readCell i) (readCell i).upper (i + 1 = count)

theorem Partition.exists_within {readCell : Nat → Cell} {count : Nat}
    (p : Partition readCell count) (x : ℝ) :
    ∃ i, i < count ∧ Within (cellLower readCell i) (readCell i).upper x := by
  classical
  let upperAllows (i : Nat) : Prop :=
    match (readCell i).upper with
    | none => True
    | some upper => x ≤ endpointValue upper
  have last_lt : count - 1 < count := by
    have := p.positive
    omega
  have tail : (readCell (count - 1)).upper = none :=
    (p.bounds _ last_lt).tail.mpr (by omega)
  have lastAllows : upperAllows (count - 1) := by simp [upperAllows, tail]
  have existsUpper : ∃ i, upperAllows i := ⟨count - 1, lastAllows⟩
  refine ⟨Nat.find existsUpper, (Nat.find_min' existsUpper lastAllows).trans_lt last_lt,
    ?_, Nat.find_spec existsUpper⟩
  cases chosen : Nat.find existsUpper with
  | zero => trivial
  | succ i =>
    have prev := Nat.find_min existsUpper (by omega : i < Nat.find existsUpper)
    change (match (readCell i).upper with | none => True | some lower => endpointValue lower ≤ x)
    cases lowerEq : (readCell i).upper with
    | none => trivial
    | some lower =>
      have notBelow : ¬x ≤ endpointValue lower := by simpa [upperAllows, lowerEq] using prev
      exact (lt_of_not_ge notBelow).le

/-- An admitted stage retains a candidate that is minimal among all reconstructed branches. -/
def Chooses (trace : Trace) (stage : Stage) (x : ℝ) : Prop :=
  ∃ j, j < stage.kept.len.val ∧ ∀ i, i < stage.candidates.len.val →
    polynomialValue (branchAt trace (.Stage stage) j) x ≤
      polynomialValue (candidateAt trace stage i) x

private def CellWinner (trace : Trace) (stage : Stage) (cell : Cell)
    (lower : Option Breakpoint) : Prop :=
  cell.winner.val < stage.kept.len.val ∧ ∀ x, Within lower cell.upper x →
    ∀ j, j < stage.candidates.len.val →
      polynomialValue (branchAt trace (.Stage stage) cell.winner.val) x ≤
        polynomialValue (candidateAt trace stage j) x

private theorem interval_sound {trace : Trace} {stage : Stage} {cell : Cell}
    {lower : Option Breakpoint} (kept : KeptInside trace stage)
    (positive : ∀ j, j < stage.candidates.len.val →
      0 < (candidateAt trace stage j).denominator.val)
    (hl : EndValid lower) (hu : EndValid cell.upper)
    (run : check_interval trace stage cell lower = ok (.Ok ())) :
    CellWinner trace stage cell lower := by
  by_cases outside : cell.winner ≥ stage.kept.len
  · simp [check_interval, outside] at run
  · simp only [check_interval, outside, if_false] at run
    obtain ⟨winner, wins, rows⟩ := bind_accept run
    have index : cell.winner.val < stage.kept.len.val := by
      change ¬stage.kept.len ≤ cell.winner at outside
      rw [UScalar.le_equiv] at outside
      omega
    have winnerValue := branch_sound wins
    have wPositive : 0 < winner.denominator.val := by
      rw [← winnerValue]
      exact positive _ (kept _ index)
    refine ⟨index, fun x inCell i hi => ?_⟩
    rw [winnerValue]
    exact dominates_sound wPositive (positive i hi) hl hu (interval_rows rows i hi) inCell

private def CheckedCell (trace : Trace) (stage : Stage) (i : Nat) : Prop :=
  CellBounds (cellLower (cellAt trace stage) i) (cellAt trace stage i).upper
    (i + 1 = stage.cells.len.val) ∧
  CellWinner trace stage (cellAt trace stage i) (cellLower (cellAt trace stage) i)

private def CoverInvariant (trace : Trace) (stage : Stage)
    (state : Option Breakpoint × Usize) : Prop :=
  state.1 = cellLower (cellAt trace stage) state.2.val ∧ EndValid state.1 ∧
    ∀ i, i < state.2.val → CheckedCell trace stage i

private theorem cover_loop_sound {trace : Trace} {stage : Stage}
    (kept : KeptInside trace stage)
    (positive : ∀ j, j < stage.candidates.len.val →
      0 < (candidateAt trace stage j).denominator.val)
    (run : check_cover_loop trace.nodes trace.joins trace.polynomials trace.kept trace.cells
      stage none 0#usize = ok (.Ok ())) :
    ∀ i, i < stage.cells.len.val → CheckedCell trace stage i := by
  let body (s : Option Breakpoint × Usize) :=
    check_cover_loop.body trace.nodes trace.joins trace.polynomials trace.kept trace.cells
      stage s.1 s.2
  let post := ∀ i, i < stage.cells.len.val → CheckedCell trace stage i
  have step (s : Option Breakpoint × Usize) (hs : CoverInvariant trace stage s)
      (flow : ControlFlow (Option Breakpoint × Usize) Check) (r : body s = ok flow) :
      FlowHolds (CoverInvariant trace stage) post flow := by
    obtain ⟨lower, i⟩ := s
    obtain ⟨lowerEq, validLower, previous⟩ := hs
    by_cases stop : i ≥ stage.cells.len
    · simp only [body, check_cover_loop.body, stop, if_true] at r
      cases r
      exact fun j hj => previous j (hj.trans_le ((UScalar.le_equiv _ _).mp stop))
    · simp only [body, check_cover_loop.body, stop, if_false] at r
      obtain ⟨pos, added, r⟩ := bind_accept r
      obtain ⟨cell, read, r⟩ := bind_accept r
      have cellEq : cellAt trace stage i.val = cell := by
        have value := read_value read
        rw [add_value added] at value
        simp [cellAt, value]
      have finish (next : Usize) (inc : i + 1#usize = ok next)
          (upper : Option Breakpoint) (upperEq : upper = cell.upper)
          (bounds : CellBounds lower upper (next = stage.cells.len))
          (tail : (do
            let result ← check_interval trace stage cell lower
            match result with
            | .Ok _ => ok (cont (upper, next))
            | .Err _ => ok (done result)) = ok flow) :
          FlowHolds (CoverInvariant trace stage) post flow := by
        subst upper
        obtain ⟨result, checked, tail⟩ := bind_accept tail
        cases result with
        | Err _ => cases tail; trivial
        | Ok payload =>
          cases payload
          cases tail
          have incValue : next.val = i.val + 1 := add_value inc
          refine ⟨?_, bounds.valid, extend_prefix incValue previous ?_⟩
          · change cell.upper = cellLower _ next.val
            simp [incValue, cellLower, cellEq]
          · change lower = cellLower (cellAt trace stage) i.val at lowerEq
            unfold CheckedCell
            rw [← lowerEq, cellEq]
            exact ⟨⟨bounds.valid, by simpa only [UScalar.eq_equiv, incValue] using bounds.tail,
              bounds.ordered⟩, interval_sound kept positive validLower bounds.valid checked⟩
      cases hu : cell.upper with
      | none =>
        rw [hu] at r
        obtain ⟨next, inc, r⟩ := bind_accept r
        by_cases last : next = stage.cells.len
        · subst next
          simp at r
          exact finish stage.cells.len inc none hu.symm
            ⟨by simp [EndValid], by simp, by simp⟩ r
        · simp [last] at r
          cases r
          trivial
      | some upper =>
        rw [hu] at r
        obtain ⟨next, inc, r⟩ := bind_accept r
        by_cases last : next = stage.cells.len
        · simp only [last, if_true] at r
          cases r
          trivial
        · simp only [last, if_false] at r
          obtain ⟨test, tested, r⟩ := bind_accept r
          obtain ⟨result, required, r⟩ := bind_accept r
          cases result with
          | Err _ => cases r; trivial
          | Ok payload =>
            cases payload
            have validUpper : EndpointValid upper :=
              valid_sound (by simpa only [require_sound required] using tested)
            have cellBounds
                (ordered : ∀ l, lower = some l → endpointValue l < endpointValue upper) :
                CellBounds lower (some upper) (next = stage.cells.len) := by
              refine ⟨by simp [EndValid, validUpper], by simp [last], ?_⟩
              intro l u hl eq
              cases eq
              exact ordered l hl
            cases lower with
            | none => exact finish next inc (some upper) hu.symm (cellBounds (by simp)) r
            | some left =>
              obtain ⟨test, tested, r⟩ := bind_accept r
              obtain ⟨ord, required, r⟩ := bind_accept r
              cases ord with
              | Err _ => cases r; trivial
              | Ok payload =>
                cases payload
                have ordered := strictly_before_sound (validLower left rfl) validUpper
                  (by simpa only [require_sound required] using tested)
                refine finish next inc (some upper) hu.symm (cellBounds ?_) r
                intro l eq
                cases eq
                exact ordered
  change loop body (none, 0#usize) = ok (.Ok ()) at run
  have init : CoverInvariant trace stage (none, 0#usize) := by
    simp [CoverInvariant, cellLower, EndValid]
  apply loop_accept body (CoverInvariant trace stage) (OnOk post) _ _ init _ run
  intro state inv flow r
  cases flow <;> exact step state inv _ r

/-- Successful coverage certifies the stored bounds and winners. -/
theorem check_cover_sound {trace : Trace} {stage : Stage} (shape : StageShape trace stage)
    (positive : ∀ j, j < stage.candidates.len.val →
      0 < (candidateAt trace stage j).denominator.val)
    (run : check_cover trace stage = ok (.Ok ())) :
    KeptInside trace stage ∧ Partition (cellAt trace stage) stage.cells.len.val ∧
      ∀ i, i < stage.cells.len.val → (cellAt trace stage i).winner.val < stage.kept.len.val ∧
        ∀ x, Within (cellLower (cellAt trace stage) i) (cellAt trace stage i).upper x →
          ∀ j, j < stage.candidates.len.val →
            polynomialValue (branchAt trace (.Stage stage) (cellAt trace stage i).winner.val) x ≤
              polynomialValue (candidateAt trace stage j) x := by
  unfold check_cover at run
  obtain ⟨result, kept, loopRun⟩ := bind_accept run
  cases result with
  | Err _ => cases loopRun
  | Ok payload =>
    cases payload
    have inside := check_kept_sound kept
    have rows := cover_loop_sound inside positive loopRun
    exact ⟨inside, ⟨shape.cells_nonempty, fun i hi => (rows i hi).1⟩, fun i hi => (rows i hi).2⟩

end Max.CollectiveFracture.NativeCover
