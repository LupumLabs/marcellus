import Max.BackwardEuler.BackwardEulerWordCaptureArithmetic
import Max.BackwardEuler.BackwardEulerWordCapturePacked
import Max.BackwardEuler.BackwardEulerWordCaptureTrace

/-! # Successful row and step scans of the captured verifier -/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWordSource.euler_word
open Max.GuardFaceEulerWordCapture (passed_guard positive_u32)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff scan_ok pass_increment)
open scoped NNReal

set_option autoImplicit false

/-- Every continuation in either native scan follows a successful check and
increments the cursor by one. A Rust error exits the scan. -/
private theorem scan_body_pass {f : Result (core.result.Result Unit MaxBackwardEulerWordSource.euler_word.Error)}
    {k : Usize} {c : ControlFlow Usize (core.result.Result Unit MaxBackwardEulerWordSource.euler_word.Error)}
    {P : Prop} (pass : f = ok (.Ok ()) → P)
    (run : (do
        let r ← f
        match r with
        | .Ok _ => let j ← k + 1#usize; ok (cont j)
        | .Err _ => ok (done r)) = ok c) : SwitchedQuadraticReadCapture.RowPass k P c := by
  obtain ⟨r, tested, run⟩ := bind_ok_iff.mp run
  cases r with
  | Ok _ => exact pass_increment (pass tested) run
  | Err _ => cases run; trivial

/-- The mathematical row equations follow from the successful coordinate
scan, the checked denominators, and the slice dimensions. -/
theorem step_checked {n : ℕ} {x : State} {s : Step} {index : Usize}
    (bound : n ≤ 32)
    (start : x.numerators.val.length = n) (next : s.next.numerators.val.length = n)
    (matrix : s.generator.numerators.val.length = n*n) (hx : 0 < x.denominator.val)
    (h : check_step x s index = ok (.Ok ())) : CheckedStep n x s := by
  unfold check_step at h
  obtain ⟨hstate, h⟩ := passed_guard h
  obtain ⟨hgen, h⟩ := passed_guard h
  obtain ⟨hdur, h⟩ := passed_guard h
  have hy := positive_u32 hstate
  have hL := positive_u32 hgen
  have hq := positive_u32 hdur
  refine ⟨next, matrix, hy, hL, hq, equation_of_rows _ _ _ hx hy hL hq ?_⟩
  intro i hi
  refine scan_ok n (RowIdentity n x s)
    (check_step_loop.body x.numerators x.denominator s.generator.numerators s.generator.denominator
      s.duration.numerator s.duration.denominator s.next.numerators s.next.denominator index
      x.numerators.len) ?_ 0#usize h i (Nat.zero_le _) hi
  intro k more c run
  have inside : k < x.numerators.len := by change k.val < x.numerators.val.length; omega
  simp only [check_step_loop.body, if_pos inside] at run
  apply scan_body_pass (f := check_step_coordinate x s index k) ?_ run
  intro tested
  simpa only [next] using coordinate_checked (next ▸ bound) (start ▸ more) (next ▸ more)
    (by simpa only [next] using matrix) tested

private theorem index_of_replay {w : Word} {n width : Usize}
    (h : replay_steps w n width = ok (.Ok ())) (i : Fin w.steps.val.length) :
    ∃ k : Usize, k.val = i.val ∧ check_at w n width k = ok (.Ok ()) := by
  refine scan_ok w.steps.val.length (fun j => ∃ k : Usize, k.val = j ∧ check_at w n width k = ok (.Ok ()))
    (replay_steps_loop.body w.initial.numerators w.initial.denominator w.steps w.generators
      w.endpoints n width) ?_ 0#usize h i.val (Nat.zero_le _) i.isLt
  intro k more c run
  have inside : k < w.steps.len := more
  simp only [replay_steps_loop.body, if_pos inside] at run
  exact scan_body_pass (f := check_at w n width k) (fun tested => ⟨k, rfl, tested⟩) run

private theorem trace_from (w : Word)
    (checked : ∀ i : Fin w.steps.val.length, (stateAt w i.val).numerators.val.length = dimension w →
      0 < (stateAt w i.val).denominator.val → CheckedStep (dimension w) (stateAt w i.val) (stepAt w i))
    (k : ℕ) (bounded : k ≤ w.steps.val.length)
    (shape : (stateAt w k).numerators.val.length = dimension w) (positive : 0 < (stateAt w k).denominator.val) :
    EulerTrace (dimension w) (stateAt w k) ((submittedSteps w).drop k) (stateAt w w.steps.val.length) := by
  by_cases more : k < w.steps.val.length
  · let i : Fin w.steps.val.length := ⟨k, more⟩
    have head := checked i shape positive
    have here : k < (submittedSteps w).length := by simpa [submittedSteps] using more
    rw [List.drop_eq_getElem_cons here]
    have entry : (submittedSteps w)[k] = stepAt w i := List.getElem_ofFn here
    rw [entry]
    apply EulerTrace.cons head
    rw [← stateAt_succ w i]
    apply trace_from w checked (k+1) more
    · rw [stateAt_succ w i]
      exact head.state_shape
    · rw [stateAt_succ w i]
      exact head.next_positive
  · have last : k = w.steps.val.length := by omega
    subst k
    have endLength : (submittedSteps w).length ≤ w.steps.val.length := by simp [submittedSteps]
    rw [List.drop_eq_nil_of_le endLength]
    exact .nil _
termination_by w.steps.val.length - k

/-- Successful replay solves the equations for every consecutive pair of
submitted states, from the initial vector to the last packed endpoint. -/
theorem trace_of_replay {w : Word} {n width : Usize} (hn : n.val = dimension w)
    (bound : dimension w ≤ 32)
    (hw : width.val = dimension w * dimension w)
    (generators : w.generators.val.length = w.steps.val.length * (dimension w * dimension w))
    (endpoints : w.endpoints.val.length = w.steps.val.length * dimension w)
    (hx : 0 < w.initial.denominator.val) (h : replay_steps w n width = ok (.Ok ())) :
    EulerTrace (dimension w) w.initial (submittedSteps w) (stateAt w w.steps.val.length) := by
  apply trace_from w ?_ 0 (Nat.zero_le _) rfl hx
  intro i start positive
  obtain ⟨k, same, tested⟩ := index_of_replay h i
  have hk : k.val < w.steps.val.length := same ▸ i.isLt
  have run := check_step_of_check_at hn hw hk tested
  have next := packedBlock_length endpoints i.isLt
  have matrix := packedBlock_length generators i.isLt
  have index : (⟨k.val, hk⟩ : Fin w.steps.val.length) = i := Fin.ext same
  rw [index, same] at run
  exact step_checked bound start next matrix positive run

end Max.BackwardEulerWordCapture
