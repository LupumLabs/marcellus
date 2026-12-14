import Navier.Channel3.Certificate.SourceSquaresMeaning

/-! Actual public constructor, mutable advance and consuming finish. Every
state-mutating entry point preserves the owner invariant; completion derives
coverage. Compiler adequacy and native shared-borrow custody remain boundaries. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Arithmetic
open Navier.Channel3.Certificate.SourceSquaresBridge
open Navier.Channel3.Certificate.SourceSquaresPrefix

namespace Navier.Channel3.Certificate.SourceSquaresAPI

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000

abbrev Inspection := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.StageMomentumSquares3
abbrev Complete := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.CompleteStageMomentumSquares3
abbrev Budget := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.AccuracyRowBudget3
abbrev Outcome := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.StageMomentumSquares3Outcome
abbrev start := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.PreparedChannelTransport3.stage_momentum_squares
abbrev advance := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.StageMomentumSquares3.advance
abbrev finish := NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.StageMomentumSquares3.finish

def Valid (inspection : Inspection) : Prop :=
  OwnerPrefix inspection.prepared inspection.stage inspection.sum

def CompleteValid (complete : Complete) : Prop :=
  OwnerPrefix complete.prepared complete.stage complete.sum ∧ complete.sum.count = complete.sum.limit

theorem start_spec (prepared : Prepared) (stage : Usize) :
    start prepared stage ⦃ returned => match returned with
      | .Ok inspection => inspection.prepared = prepared ∧ inspection.stage = stage ∧
          Valid inspection ∧ inspection.sum.count = 0#u64
      | .Err _ => True ⦄ := by
  obtain ⟨result, called, meaning⟩ := spec_imp_exists (begin_spec prepared stage)
  unfold start NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.PreparedChannelTransport3.stage_momentum_squares
  rw [called, bind_tc_ok]
  cases result with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
  | Ok sum =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
    exact ⟨trivial, trivial, meaning.1, meaning.2⟩

theorem started (prepared : Prepared) (stage : Usize) (inspection : Inspection)
    (actual : start prepared stage = ok (.Ok inspection)) :
    inspection.prepared = prepared ∧ inspection.stage = stage ∧ Valid inspection ∧
      inspection.sum.count = 0#u64 := by
  have meaning := start_spec prepared stage
  simpa only [actual, spec_ok] using meaning

theorem clone_sum (sum : Sum) :
    NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.Insts.CoreCloneClone.clone sum = ok sum := by
  unfold NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.Insts.CoreCloneClone.clone
  rw [SourceSquaresCalls.call_45, QuarticShared.clone, clone_spec, bind_tc_ok]
  simp only [core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

private theorem bind_success {α β : Type} (input : Result α) (next : α → Result β) (returned : β)
    (actual : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

/-- The emitted wrapper restores the actual owned transition on both result
branches. Owner, stage and cancellation handle stay bound to their inputs. -/
theorem advance_preserves (inspection next : Inspection) (quota : Usize) (budget next_budget : Budget)
    (result : core.result.Result Unit Core.StageMomentumSquares3Error) (prior : Valid inspection)
    (actual : advance inspection quota budget = ok (result, next, next_budget)) :
    next.prepared = inspection.prepared ∧ next.stage = inspection.stage ∧
      next_budget.cancellation = budget.cancellation ∧ Valid next ∧
      next_budget.remaining.val ≤ budget.remaining.val ∧
      inspection.sum.count.val ≤ next.sum.count.val ∧
      next.sum.count.val ≤ inspection.sum.count.val + quota.val ∧
      next_budget.remaining.val + next.sum.count.val ≤ budget.remaining.val + inspection.sum.count.val := by
  unfold advance NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.StageMomentumSquares3.advance at actual
  rw [clone_sum, bind_tc_ok] at actual
  obtain ⟨transition, ran, restored⟩ := bind_success _ _ _ actual
  have invariant := SourceSquaresTrace.advance_preserves inspection.prepared inspection.stage inspection.sum
    budget.remaining quota budget.cancellation transition prior ran
  have charged := SourceSquaresTrace.advance_charged inspection.prepared inspection.stage inspection.sum
    budget.remaining quota budget.cancellation transition prior ran
  cases status : transition.result with
  | Ok _ =>
    simp only [status] at restored
    cases restored
    exact ⟨rfl, rfl, rfl, invariant.1, invariant.2.1, invariant.2.2.1, invariant.2.2.2, charged⟩
  | Err _ =>
    simp only [status] at restored
    cases restored
    exact ⟨rfl, rfl, rfl, invariant.1, invariant.2.1, invariant.2.2.1, invariant.2.2.2, charged⟩

def FinishMeaning (inspection : Inspection) (returned : Outcome) : Prop :=
  match returned with
  | .Pending next => next = inspection ∧ inspection.sum.count ≠ inspection.sum.limit
  | .Complete complete => complete.prepared = inspection.prepared ∧ complete.stage = inspection.stage ∧
      complete.sum = inspection.sum ∧ CompleteValid complete

theorem finish_spec (inspection : Inspection) (prior : Valid inspection) :
    finish inspection ⦃ returned => FinishMeaning inspection returned ⦄ := by
  unfold finish NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.StageMomentumSquares3.finish
  rw [complete_call, bind_tc_ok]
  by_cases full : inspection.sum.count = inspection.sum.limit
  · rw [decide_eq_true full, if_pos rfl, spec_ok]
    exact ⟨rfl, rfl, rfl, prior, full⟩
  · rw [decide_eq_false full, if_neg (by decide), spec_ok]
    exact ⟨rfl, full⟩

/-- This history uses only the actual public constructor and mutating method.
No arithmetic row, residual equation or declared face list is an input. -/
inductive Reachable (prepared : Prepared) (stage : Usize) : Inspection → Prop
  | start {inspection : Inspection} (actual : start prepared stage = ok (.Ok inspection)) :
      Reachable prepared stage inspection
  | advance {inspection next : Inspection} {quota : Usize} {budget next_budget : Budget}
      {result : core.result.Result Unit Core.StageMomentumSquares3Error}
      (prior : Reachable prepared stage inspection)
      (actual : advance inspection quota budget = ok (result, next, next_budget)) :
      Reachable prepared stage next

theorem reachable_valid (prepared : Prepared) (stage : Usize) (inspection : Inspection)
    (history : Reachable prepared stage inspection) :
    inspection.prepared = prepared ∧ inspection.stage = stage ∧ Valid inspection := by
  induction history with
  | start actual =>
    obtain ⟨owner, selected, valid, _⟩ := started prepared stage _ actual
    exact ⟨owner, selected, valid⟩
  | advance _ actual induction =>
    obtain ⟨owner, selected, valid⟩ := induction
    obtain ⟨retained, retained_stage, _, next_valid, _, _, _, _⟩ := advance_preserves _ _ _ _ _ _ valid actual
    exact ⟨retained.trans owner, retained_stage.trans selected, next_valid⟩

theorem completed (prepared : Prepared) (stage : Usize) (inspection : Inspection) (complete : Complete)
    (history : Reachable prepared stage inspection) (actual : finish inspection = ok (.Complete complete)) :
    complete.prepared = prepared ∧ complete.stage = stage ∧ CompleteValid complete := by
  obtain ⟨owner, selected, valid⟩ := reachable_valid prepared stage inspection history
  have meaning := finish_spec inspection valid
  rw [actual, spec_ok] at meaning
  exact ⟨meaning.1.trans owner, meaning.2.1.trans selected, meaning.2.2.2⟩

theorem completed_raw_squares (prepared : Prepared) (stage : Usize) (inspection : Inspection) (complete : Complete)
    (history : Reachable prepared stage inspection) (actual : finish inspection = ok (.Complete complete)) :
    (denote complete.sum.numerator : ℚ) / 2 ^ 8592 =
      ∑ face : Fin (faceCount prepared), SourceSquaresMeaning.sourceRowQ prepared stage
        (SourceSquaresMeaning.faceWord prepared face) ^ 2 := by
  obtain ⟨owner, selected, valid, full⟩ := completed prepared stage inspection complete history actual
  have invariant : OwnerPrefix prepared stage complete.sum := by simpa only [owner, selected] using valid
  apply SourceSquaresMeaning.complete_raw_squares prepared stage complete.sum invariant
  rw [complete_call, decide_eq_true full]

theorem completed_scaled_squares (prepared : Prepared) (admitted : AdmittedIntegerLayout (SourceHost.grid prepared))
    (stage : Fin (StageAlgebra.count (SourceTemporal.method (SourceHost.method prepared))))
    (selected : SourceHost.Selection)
    (chosen : SourceHost.selection prepared (SourceTemporal.stageWord (SourceHost.method prepared) stage) = some selected)
    (domain : SourceHost.Domain prepared selected.first) (inspection : Inspection) (complete : Complete)
    (history : Reachable prepared (SourceTemporal.stageWord (SourceHost.method prepared) stage) inspection)
    (actual : finish inspection = ok (.Complete complete)) :
    (denote complete.sum.numerator : ℝ) / 2 ^ 8592 =
      16 * ∑ face : FaceTable.Faces (SourceHost.grid prepared),
        SourceSquaresMeaning.originalScaled prepared admitted selected domain stage face ^ 2 := by
  obtain ⟨owner, selected_stage, valid, full⟩ := completed prepared _ inspection complete history actual
  have invariant : OwnerPrefix prepared (SourceTemporal.stageWord (SourceHost.method prepared) stage) complete.sum := by
    simpa only [owner, selected_stage] using valid
  apply SourceSquaresMeaning.complete_scaled_squares prepared admitted stage selected chosen domain complete.sum invariant
  rw [complete_call, decide_eq_true full]

end Navier.Channel3.Certificate.SourceSquaresAPI
