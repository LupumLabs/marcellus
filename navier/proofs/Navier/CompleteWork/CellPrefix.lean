import Navier.CompleteWork.CellOutput

/-! Inversion of the actual validation and checked absolute-clock prefix.
This retains the source's order and never reads arithmetic success as validation. -/
namespace Navier.CompleteWork.CellPrefix

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
noncomputable section

theorem try_success {α β ε : Type} (first : Result (core.result.Result α ε))
    (next : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) α →
      Result (core.result.Result β ε)) (out : β)
    (actual : (do
      let reply ← first
      let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
      next branch)=ok (.Ok out))
    (refuses : ∀ error,next (.Break (.Err error))=ok (.Err error)) :
    ∃ value,first=ok (.Ok value) ∧ next (.Continue value)=ok (.Ok out) := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok reply =>
    cases reply with
    | Ok value => exact ⟨value,rfl,actual⟩
    | Err error =>
      change next (.Break (.Err error))=ok (.Ok out) at actual
      rw [refuses] at actual
      cases actual

theorem validate_success (raw : free_surface.complete_work.RawRatio)
    (field : free_surface.complete_work.Field) (out : free_surface.complete_work.RawRatio)
    (actual : free_surface.complete_work.validate raw field=ok (.Ok out)) :
    raw.denominator≠0#u64 ∧ out=InitialLeaves.normalizedRatio raw := by
  rw [InitialLeaves.validate_ratio_exact] at actual
  by_cases zero : raw.denominator=0#u64
  · simp only [if_pos zero] at actual
    cases actual
  · simp only [if_neg zero] at actual
    cases actual
    exact ⟨zero,rfl⟩

theorem validate_initial_success (input : free_surface.complete_work.TriadCellInput)
    (actual : free_surface.complete_work.validate_initial input=ok (.Ok ())) :
    ∀ i,(InitialLeaves.initialWords input i).denominator≠0#u64 := by
  rw [InitialLeaves.validate_initial_exact] at actual
  by_cases zero : (InitialLeaves.initialWords input 0).denominator=0#u64
  · simp only [if_pos zero] at actual
    cases actual
  · simp only [if_neg zero] at actual
    by_cases one : (InitialLeaves.initialWords input 1).denominator=0#u64
    · simp only [if_pos one] at actual
      cases actual
    · simp only [if_neg one] at actual
      by_cases two : (InitialLeaves.initialWords input 2).denominator=0#u64
      · simp only [if_pos two] at actual
        cases actual
      · intro i
        fin_cases i
        · exact zero
        · exact one
        · exact two

theorem success_prefix (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell input=ok (.Ok out)) :
    CellOutput.ValidInput input ∧ ∃ endTime,
      free_surface.complete_work.absolute_end (InitialLeaves.normalizedRatio input.start_time) input.duration=ok (.Ok endTime) := by
  unfold free_surface.complete_work.check_triad_cell at actual
  obtain ⟨start,start_call,actual⟩ := try_success _ _ out actual (by intro error; rfl)
  obtain ⟨start_den,rfl⟩ := validate_success _ _ _ start_call
  obtain ⟨duration,duration_call,actual⟩ := try_success _ _ out actual (by intro error; rfl)
  obtain ⟨duration_den,rfl⟩ := validate_success _ _ _ duration_call
  by_cases duration_zero : input.duration.numerator=0#u64
  · simp only [InitialLeaves.normalizedRatio,if_pos duration_zero] at actual
    cases actual
  · simp only [InitialLeaves.normalizedRatio,if_neg duration_zero] at actual
    obtain ⟨tolerance,tolerance_call,actual⟩ := try_success _ _ out actual (by intro error; rfl)
    obtain ⟨tolerance_den,rfl⟩ := validate_success _ _ _ tolerance_call
    obtain ⟨endTime,end_call,actual⟩ := try_success _ _ out actual (by intro error; rfl)
    obtain ⟨initial,initial_call,_⟩ := try_success _ _ out actual (by intro error; rfl)
    cases initial
    exact ⟨⟨start_den,duration_den,duration_zero,tolerance_den,validate_initial_success input initial_call⟩,
      endTime,end_call⟩

end
end Navier.CompleteWork.CellPrefix
