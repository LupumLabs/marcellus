import Navier.Channel3.Certificate.SourceSquaresPrefix

/-! Every ordinary result of the actual owner-reading row transition preserves
its canonical prefix. Cancellation is an explicit Boolean observation here. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Arithmetic
open Navier.Channel3.Certificate.SourceSquaresBridge
open Navier.Channel3.Certificate.SourceSquaresPrefix

namespace Navier.Channel3.Certificate.SourceSquaresStep

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000

def StepMeaning (prepared : Prepared) (stage : Usize) (sum : Sum) (work : U64)
    (returned : Core.Transition3) : Prop :=
  OwnerPrefix prepared stage returned.sum ∧ returned.work.val ≤ work.val ∧
    work.val ≤ returned.work.val + 1 ∧
    sum.count.val ≤ returned.sum.count.val ∧ returned.sum.count.val ≤ sum.count.val + 1 ∧
    (returned.result = .Ok true → returned.sum.count.val = sum.count.val + 1 ∧
      returned.work.val + 1 = work.val) ∧
    (returned.result ≠ .Ok true → returned.sum = sum)

private theorem unchanged (prepared : Prepared) (stage : Usize) (sum : Sum) (work next_work : U64)
    (prior : OwnerPrefix prepared stage sum) (below : next_work.val ≤ work.val)
    (one : work.val ≤ next_work.val + 1)
    (result : core.result.Result Bool Core.StageMomentumSquares3Error) (not_advanced : result ≠ .Ok true) :
    StepMeaning prepared stage sum work ⟨sum, next_work, result⟩ := by
  exact ⟨prior, below, one, le_rfl, Nat.le_succ _, fun impossible => False.elim (not_advanced impossible),
    fun _ => rfl⟩

private theorem retained (prepared : Prepared) (stage : Usize) (sum : Sum) (work : U64)
    (prior : OwnerPrefix prepared stage sum)
    (result : core.result.Result Bool Core.StageMomentumSquares3Error) (not_advanced : result ≠ .Ok true) :
    StepMeaning prepared stage sum work ⟨sum, work, result⟩ :=
  unchanged prepared stage sum work work prior le_rfl (Nat.le_succ _) result not_advanced

theorem step_preserves (prepared : Prepared) (stage : Usize) (sum : Sum) (work : U64)
    (cancelled : Bool) (returned : Core.Transition3) (prior : OwnerPrefix prepared stage sum)
    (actual : Core.step_row prepared stage sum work cancelled = ok returned) :
    StepMeaning prepared stage sum work returned := by
  unfold Core.step_row at actual
  simp only [NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.impl.count,
    NavierChannel3SquaresSource.reference.quartic_squares.RowSquares.impl.limit, bind_tc_ok] at actual
  by_cases full : sum.count = sum.limit
  · rw [if_pos full] at actual
    cases actual
    exact retained prepared stage sum work prior (.Ok false) (by intro impossible; cases impossible)
  · rw [if_neg full] at actual
    obtain ⟨cast, cast_call, cursor⟩ := cursor_cast sum.count
    rw [cast_call, bind_tc_ok] at actual
    cases cast with
    | Err _ =>
      simp only [] at actual
      cases actual
      exact retained prepared stage sum work prior _ (by simp)
    | Ok face =>
      dsimp only at cursor actual
      cases cancelled with
      | true =>
        simp only [↓reduceIte] at actual
        cases actual
        exact retained prepared stage sum work prior _ (by simp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at actual
        by_cases empty : work = 0#u64
        · rw [if_pos empty] at actual
          cases actual
          exact retained prepared stage sum work prior _ (by simp)
        · rw [if_neg empty] at actual
          obtain ⟨next_work, debited, spent⟩ := spec_imp_exists
            (U64.sub_spec (x := work) (y := 1#u64) (by scalar_tac))
          have below : next_work.val ≤ work.val := by scalar_tac
          have one : work.val ≤ next_work.val + 1 := by scalar_tac
          rw [debited, bind_tc_ok, capture_call] at actual
          cases captured : SourceHost.call prepared stage face with
          | fail error => simp only [captured, bind_tc_fail] at actual; cases actual
          | div => simp only [captured, bind_tc_div] at actual; cases actual
          | ok possible =>
            rw [captured, bind_tc_ok] at actual
            cases possible with
            | none =>
              simp only [] at actual
              cases actual
              exact unchanged prepared stage sum work next_work prior below one _ (by simp)
            | some captured_row =>
              simp only [] at actual
              rw [arithmetic_terms_call, bind_tc_ok, evaluate_call] at actual
              obtain ⟨evaluated, evaluation, _⟩ := spec_imp_exists (QuarticRow.evaluate_spec (converted captured_row))
              rw [evaluation, bind_tc_ok] at actual
              cases evaluated with
              | Err error =>
                cases error <;> simp only [] at actual <;> cases actual
                all_goals exact unchanged prepared stage sum work next_work prior below one _ (by simp)
              | Ok row =>
                dsimp only at actual
                have within : sum.count.val < sum.limit.val := by
                  have bounded := count_bound prepared stage sum prior
                  have unequal : sum.count.val ≠ sum.limit.val := by
                    intro same
                    exact full (UScalar.eq_of_val_eq same)
                  omega
                obtain ⟨next, pushed, _, count, _, _⟩ := QuarticSquares.push_admitted sum row
                  (arithmetic_valid prepared stage sum prior)
                  (QuarticSquares.evaluated_valid (converted captured_row) row evaluation) within
                rw [square_push_call, pushed, bind_tc_ok] at actual
                cases actual
                have appended := append_prefix prepared stage sum next ⟨face, captured_row, row⟩
                  prior ⟨captured, evaluation⟩ cursor pushed
                refine ⟨appended.1, below, one, ?_, ?_, ?_, ?_⟩
                · rw [count]; omega
                · rw [count]
                · intro _
                  exact ⟨count, by scalar_tac⟩
                · intro impossible
                  exact False.elim (impossible rfl)

end Navier.Channel3.Certificate.SourceSquaresStep
