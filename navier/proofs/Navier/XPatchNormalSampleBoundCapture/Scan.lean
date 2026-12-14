import Navier.XPatchNormalSampleBoundCapture.Push
import Navier.PeriodicPatchTractionSource.PressureSum

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierXPatchNormalSampleBoundCapture
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable

namespace Navier.XPatchNormalSampleBoundCapture.Scan

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.stress.patch.arithmetic (Interval)
open cartesian.stokes3.stress.patch.normal_sample_bound (push_cell within_absolute_limit_loop)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Navier.PeriodicPatchTractionSource
open Push (TablesFit ContainsDyadic retainedWeights)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private abbrev BoundError := cartesian.stokes3.stress.patch.normal_sample_bound.Error

private theorem unroll (obs : PatchTraction3) (cells cell : Usize)
    (budget : Stokes3Budget) (sum : Interval) (status : Option BoundError) :
    within_absolute_limit_loop obs budget cells sum cell status =
      match within_absolute_limit_loop.body obs cells budget sum cell status with
      | .ok (.cont (next, value, cursor, refused)) =>
        within_absolute_limit_loop obs next cells value cursor refused
      | .ok (.done result) => ok result
      | .fail error => .fail error
      | .div => .div := by
  unfold within_absolute_limit_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases within_absolute_limit_loop.body obs cells budget sum cell status with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done result => rfl
    | cont state =>
      rcases state with ⟨next, value, cursor, refused⟩
      rfl

private theorem finished_call (obs : PatchTraction3) (cells cell : Usize)
    (budget : Stokes3Budget) (sum : Interval) (status : Option BoundError)
    (finished : ¬cell < cells) :
    within_absolute_limit_loop obs budget cells sum cell status = ok (budget, sum, status) := by
  rw [unroll]
  simp only [within_absolute_limit_loop.body, if_neg finished]

/-- Each advancing step is one successful native call at the next consecutive
source index. Refusal terminates at the native end cursor with the last sum. -/
inductive Prefix (obs : PatchTraction3) (cells : Usize) :
    Usize → Stokes3Budget → Interval → Stokes3Budget → Interval → Option BoundError → Prop where
  | finished (cell : Usize) (budget : Stokes3Budget) (sum : Interval)
      (exhausted : cells ≤ cell) : Prefix obs cells cell budget sum budget sum none
  | refused (cell : Usize) (budget after : Stokes3Budget) (sum : Interval) (reason : BoundError)
      (active : cell < cells) (called : push_cell obs sum cell budget = ok (.Err reason, after)) :
      Prefix obs cells cell budget sum after sum (some reason)
  | advanced (cell next : Usize) (budget after final : Stokes3Budget) (sum added out : Interval)
      (status : Option BoundError) (active : cell < cells)
      (called : push_cell obs sum cell budget = ok (.Ok added, after))
      (increment : cell + 1#usize = ok next) (value : next.val = cell.val + 1)
      (rest : Prefix obs cells next after added final out status) :
      Prefix obs cells cell budget sum final out status

theorem trace (obs : PatchTraction3) (cells cell : Usize) (budget final : Stokes3Budget)
    (sum out : Interval) (status : Option BoundError)
    (actual : within_absolute_limit_loop obs budget cells sum cell none = ok (final, out, status)) :
    Prefix obs cells cell budget sum final out status := by
  have byRank : ∀ rank : Nat, ∀ (cursor : Usize) (current : Stokes3Budget) (prior : Interval),
      cells.val - cursor.val = rank →
      within_absolute_limit_loop obs current cells prior cursor none = ok (final, out, status) →
      Prefix obs cells cursor current prior final out status := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | h rank smaller =>
      intro cursor current prior rankEq called
      by_cases active : cursor < cells
      · rw [unroll] at called
        cases event : push_cell obs prior cursor current with
        | fail error =>
          simp only [within_absolute_limit_loop.body, if_pos active, event] at called
          cases called
        | div =>
          simp only [within_absolute_limit_loop.body, if_pos active, event] at called
          cases called
        | ok returned =>
          rcases returned with ⟨returned, after⟩
          cases returned with
          | Err error =>
            have step : within_absolute_limit_loop.body obs cells current prior cursor none =
                ok (.cont (after, prior, cells, some error)) := by
              simp only [within_absolute_limit_loop.body, if_pos active, event, bind_tc_ok]
              rfl
            rw [step] at called
            change within_absolute_limit_loop obs after cells prior cells (some error) = _ at called
            rw [finished_call obs _ _ _ _ _ (lt_irrefl _)] at called
            have same := Result.ok.inj called
            have hBudget : after = final := congrArg Prod.fst same
            have hSum : prior = out := congrArg (fun result => result.2.1) same
            have hStatus : some error = status := congrArg (fun result => result.2.2) same
            subst final out status
            exact Prefix.refused _ _ _ _ _ active event
          | Ok added =>
            obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
            have step : within_absolute_limit_loop.body obs cells current prior cursor none =
                ok (.cont (after, added, next, none)) := by
              simp only [within_absolute_limit_loop.body, if_pos active, event, bind_tc_ok, increment]
              rfl
            rw [step] at called
            have inside : cursor.val < cells.val := active
            have valueExact : next.val = cursor.val + 1 := by scalar_tac
            have less : cells.val - next.val < rank := by omega
            exact Prefix.advanced _ _ _ _ _ _ _ _ _ active event increment valueExact
              (smaller _ less next after added rfl called)
      · rw [finished_call obs _ _ _ _ _ active] at called
        have same := Result.ok.inj called
        have hBudget : current = final := congrArg Prod.fst same
        have hSum : prior = out := congrArg (fun result => result.2.1) same
        have hStatus : none = status := congrArg (fun result => result.2.2) same
        subst final out status
        exact Prefix.finished _ _ _ (le_of_not_gt active)
  exact byRank _ cell budget sum rfl actual

def FactorsEnclosed (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (tables : TablesFit p obs)
    (factors : Cells (sourceLayout p) → ℝ × ℝ × ℝ) : Prop :=
  ∀ cell,
    let bounds := retainedWeights p inputs obs tables cell
    Term.Q48Contains bounds.x (factors cell).1 ∧
      Term.Q48Contains bounds.y (factors cell).2.1 ∧
      Term.Q48Contains bounds.z (factors cell).2.2

def contribution (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs)
    (factors : Cells (sourceLayout p) → ℝ × ℝ × ℝ) (cell : Cells (sourceLayout p)) : ℝ :=
  Push.defect p inputs obs fits cell * (factors cell).1 * (factors cell).2.1 * (factors cell).2.2

private theorem prefix_encloses (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (tables : TablesFit p obs)
    (factors : Cells (sourceLayout p) → ℝ × ℝ × ℝ)
    (weights : FactorsEnclosed p inputs obs tables factors)
    (finite : ∀ cell, XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))
    (cell : Usize) (budget final : Stokes3Budget) (sum out : Interval) (status : Option BoundError)
    (ran : Prefix obs (sourceLayout p).cells cell budget sum final out status)
    (clear : status = none) (prior : ℝ) (inside : ContainsDyadic sum prior) :
    ContainsDyadic out
      (prior + (((List.finRange (sourceLayout p).cells.val).drop cell.val).map
        (contribution p inputs obs fits factors)).sum) := by
  induction ran generalizing prior with
  | finished cursor remaining sum exhausted =>
    have endReached : (sourceLayout p).cells.val ≤ cursor.val := exhausted
    have noneLeft : (List.finRange (sourceLayout p).cells.val).drop cursor.val = [] :=
      List.drop_eq_nil_of_le (by simpa only [List.length_finRange] using endReached)
    simpa only [noneLeft, List.map_nil, List.sum_nil, add_zero] using inside
  | refused cursor remaining after sum reason active called => cases clear
  | advanced cursor next remaining after final sum added out status active called increment value rest induction =>
    have before : cursor.val < (sourceLayout p).cells.val := active
    let current : Cells (sourceLayout p) := ⟨cursor.val, before⟩
    have sourceWord : wordOfFin (sourceLayout p).cells current = cursor :=
      UScalar.eq_of_val_eq (wordOfFin_val _ _)
    obtain ⟨x, y, z⟩ := weights current
    have update := (Push.push_cell_encloses p inputs obs fits tables current (finite current)
      sum added remaining after prior _ _ _ inside x y z (sourceWord.symm ▸ called)).2
    have order : (List.finRange (sourceLayout p).cells.val).drop cursor.val =
        current :: (List.finRange (sourceLayout p).cells.val).drop next.val := by
      rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using before),
        List.getElem_finRange, value]
      rfl
    have addedInside : ContainsDyadic added (prior + contribution p inputs obs fits factors current) := by
      simpa only [contribution] using update
    simpa only [order, List.map_cons, List.sum_cons, ← add_assoc] using
      induction clear (prior + contribution p inputs obs fits factors current) addedInside

theorem zero_call : Interval.zero = ok (⟨PressureSum.initial, PressureSum.initial⟩ : Interval) := rfl

theorem zero_encloses :
    ContainsDyadic (⟨PressureSum.initial, PressureSum.initial⟩ : Interval) 0 := by
  have zero : Gauge.realDenote PressureSum.initial = 0 := by
    simp only [Gauge.realDenote, PressureSum.initial_exact, Int.cast_zero]
  simp only [ContainsDyadic, Gauge.dyadic, zero, zero_div, le_refl, and_self]

/-- A clear full scan gives one signed enclosure for the sum over the entire
source layout. Applying magnitude occurs after this signed accumulation. -/
theorem enclosure (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (tables : TablesFit p obs)
    (factors : Cells (sourceLayout p) → ℝ × ℝ × ℝ)
    (weights : FactorsEnclosed p inputs obs tables factors)
    (finite : ∀ cell, XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))
    (budget final : Stokes3Budget) (out : Interval)
    (actual : within_absolute_limit_loop obs budget (sourceLayout p).cells
      ⟨PressureSum.initial, PressureSum.initial⟩ 0#usize none = ok (final, out, none)) :
    ContainsDyadic out (∑ cell, contribution p inputs obs fits factors cell) := by
  have ran := trace obs (sourceLayout p).cells 0#usize budget final _ out none actual
  have enclosed := prefix_encloses p inputs obs fits tables factors weights finite _
    budget final _ out none ran rfl 0 zero_encloses
  simpa only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, zero_add,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using enclosed

end
end Navier.XPatchNormalSampleBoundCapture.Scan

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Scan.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Scan.trace

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Scan.enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Scan.enclosure
