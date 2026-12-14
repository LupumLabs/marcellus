import Max.BackwardEuler.BackwardEulerWordCaptureDecode

/-! # Adjacent submitted states and chronological backward Euler products -/

namespace Max.BackwardEulerWordCapture

open MaxBackwardEulerWordSource.euler_word
open Max.LossRelative (implicitEuler implicitEuler_solve_iff wordMap)
open scoped NNReal

set_option autoImplicit false

/-- A zero-duration transition fixes the decoded state, including when the
two states use different rational representations. -/
theorem CheckedStep.zero_duration {n : ℕ} {x : State} {s : Step} (h : CheckedStep n x s)
    (zero : s.duration.numerator.val = 0) : decodeState n s.next = decodeState n x := by
  simpa [decodeDuration_coe, zero, Matrix.toEuclideanLin] using h.equation

/-- Each checked equation starts at the preceding submitted endpoint.
The empty trace ends at its initial state. -/
inductive EulerTrace (n : ℕ) : State → List Step → State → Prop
  | nil (x : State) : EulerTrace n x [] x
  | cons {x terminal : State} {s : Step} {rest : List Step}
      (head : CheckedStep n x s) (tail : EulerTrace n s.next rest terminal) :
      EulerTrace n x (s :: rest) terminal

/-- At each position the state before the step is the endpoint of the
preceding prefix, using the initial state at position zero. -/
theorem EulerTrace.step_at {n : ℕ} {x terminal : State} {ss : List Step}
    (h : EulerTrace n x ss terminal) :
    ∀ k : Fin ss.length,
      CheckedStep n (((ss.take k.val).map Step.next).getLast?.getD x) ss[k.val] := by
  induction h with
  | nil => intro k; exact Fin.elim0 k
  | cons head _ ih =>
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact head
    · simpa only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.getLast?_cons,
        Option.getD_some, List.getElem_cons_succ] using ih j

theorem EulerTrace.terminal_eq_last {n : ℕ} {x terminal : State} {ss : List Step}
    (h : EulerTrace n x ss terminal) :
    terminal = (ss.map Step.next).getLast?.getD x := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.map_cons, List.getLast?_cons, Option.getD_some] using ih

theorem EulerTrace.terminal_valid {n : ℕ} {x terminal : State} {ss : List Step}
    (h : EulerTrace n x ss terminal) (shape : x.numerators.val.length = n)
    (positive : 0 < x.denominator.val) :
    terminal.numerators.val.length = n ∧ 0 < terminal.denominator.val := by
  induction h with
  | nil => exact ⟨shape, positive⟩
  | cons head _ ih => exact ih head.state_shape head.next_positive

/-- For PSD submitted generators the row equations uniquely determine the
returned state as the ordered product of the submitted resolvents. -/
theorem EulerTrace.terminal_eq {n : ℕ} {x terminal : State} {ss : List Step}
    (h : EulerTrace n x ss terminal)
    (psd : ∀ L ∈ (ss.map (decodeStep n)).map Prod.fst, L.PosSemidef) :
    decodeState n terminal =
      wordMap (fun k : LossMatrix n × ℝ≥0 => implicitEuler k.1 k.2)
        (ss.map (decodeStep n)) (decodeState n x) := by
  induction h with
  | nil => rfl
  | @cons x terminal s rest head tail ih =>
    have generator : (decodeGenerator n s.generator).PosSemidef := psd _ List.mem_cons_self
    have solved := (implicitEuler_solve_iff generator _ _ _).mp head.equation
    rw [ih (fun L inRest => psd L (List.mem_cons_of_mem _ inRest)), solved]
    rfl

end Max.BackwardEulerWordCapture
