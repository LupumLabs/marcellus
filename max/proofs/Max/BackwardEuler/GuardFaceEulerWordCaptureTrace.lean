import Max.BackwardEuler.GuardFaceEulerWordCaptureStep

/-! # Chronological replay through the captured slice loop -/

namespace Max.GuardFaceEulerWordCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxGuardFaceEulerWordSource MaxGuardFaceEulerWordSource.guard_face_euler_word
open Max.SwitchedQuadraticReadCapture (bind_ok_iff usize_add_of_ok)
open Max.GuardFaceEuler (eulerStep)
open Max.LossRelative (wordMap)

set_option autoImplicit false

/-- Adjacent submitted states follow the corresponding bounded implicit Euler
steps. The empty suffix ends at the current state. -/
inductive EulerTrace (δ : Ratio) : State → List Step → State → Prop
  | nil (x : State) : EulerTrace δ x [] x
  | cons {x terminal : State} {s : Step} {rest : List Step}
      (positive : 0 < s.next.denominator.val) (duration : 0 < s.duration.denominator.val)
      (bound : decodeRatio s.duration ≤ decodeRatio δ)
      (step : decodeState s.next = eulerStep (decodeStep s) (decodeState x))
      (tail : EulerTrace δ s.next rest terminal) : EulerTrace δ x (s :: rest) terminal

theorem EulerTrace.terminal_positive {δ : Ratio} {x terminal : State} {ss : List Step}
    (h : EulerTrace δ x ss terminal) (hx : 0 < x.denominator.val) : 0 < terminal.denominator.val := by
  induction h with
  | nil => exact hx
  | cons positive _ _ _ _ ih => exact ih positive

theorem EulerTrace.terminal_eq {δ : Ratio} {x terminal : State} {ss : List Step}
    (h : EulerTrace δ x ss terminal) :
    decodeState terminal = wordMap eulerStep (ss.map decodeStep) (decodeState x) := by
  induction h with
  | nil => rfl
  | cons _ _ _ step _ ih => rw [ih, step]; rfl

theorem EulerTrace.duration_bound {δ : Ratio} {x terminal : State} {ss : List Step}
    (h : EulerTrace δ x ss terminal) :
    ∀ k ∈ ss.map decodeStep, k.2 ≤ decodeRatio δ := by
  induction h with
  | nil => simp
  | cons _ _ bound _ _ ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | rest
    · exact bound
    · exact ih k rest

private theorem index_checked {steps : Slice Step} {index : Usize}
    (hi : index.val < steps.val.length) : steps.index_usize index = ok steps.val[index.val] := by
  obtain ⟨_, checked, rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec steps index hi)
  exact checked

private theorem successful_iteration {S T : Type} {body : S → Result (ControlFlow S T)}
    {start : S} {out : T} (h : loop body start = ok out) :
    ∃ flow, body start = ok flow ∧ (match flow with
      | cont next => loop body next
      | done result => ok result) = ok out := by
  rw [loop.eq_1] at h
  cases hb : body start with
  | ok flow =>
    refine ⟨flow, rfl, ?_⟩
    cases flow <;> simpa only [hb] using h
  | fail error => simp [hb] at h
  | div => simp [hb] at h

/-- Successful traversal from any index replays exactly its remaining suffix. -/
private theorem trace_of_loop (steps : Slice Step) (δ : Ratio) (index : Usize) (x terminal : State)
    (hδ : 0 < δ.denominator.val) (hx : 0 < x.denominator.val)
    (h : replay_steps_loop steps δ index x = ok (.Ok terminal)) :
    EulerTrace δ x (steps.val.drop index.val) terminal := by
  unfold replay_steps_loop at h
  obtain ⟨flow, body, continued⟩ := successful_iteration h
  by_cases inside : index < steps.len
  · have hi : index.val < steps.val.length := inside
    let s := steps.val[index.val]'hi
    have atIndex : steps.index_usize index = ok s := index_checked hi
    simp only [replay_steps_loop.body, if_pos inside, atIndex, bind_tc_ok] at body
    obtain ⟨verdict, tested, next⟩ := bind_ok_iff.mp body
    cases verdict with
    | Err error =>
      cases next
      cases continued
    | Ok _ =>
      obtain ⟨j, increment, next⟩ := bind_ok_iff.mp next
      cases next
      have hj : j.val = index.val + 1 := by simpa using usize_add_of_ok increment
      obtain ⟨hy, hq, bounded, solved⟩ := step_checked hx hδ tested
      rw [List.drop_eq_getElem_cons hi, ← hj]
      exact .cons hy hq bounded solved (trace_of_loop steps δ j s.next terminal hδ hy continued)
  · have last : steps.val.length ≤ index.val := le_of_not_gt (show ¬ index.val < steps.val.length from inside)
    simp only [replay_steps_loop.body, if_neg inside] at body
    cases body
    cases continued
    rw [List.drop_eq_nil_of_le last]
    exact .nil x
termination_by steps.val.length - index.val
decreasing_by omega

theorem trace_of_replay {steps : Slice Step} {δ : Ratio} {x terminal : State}
    (hδ : 0 < δ.denominator.val) (hx : 0 < x.denominator.val)
    (h : replay_steps x steps δ = ok (.Ok terminal)) : EulerTrace δ x steps.val terminal := by
  exact trace_of_loop steps δ 0#usize x terminal hδ hx h

end Max.GuardFaceEulerWordCapture
