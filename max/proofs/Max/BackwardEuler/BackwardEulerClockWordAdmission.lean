import Max.BackwardEuler.BackwardEulerClockReplay
import Max.BackwardEuler.BackwardEulerWordAdmission

/-! # Exponential-clock heat for a Rust-admitted chronological Euler word -/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result Matrix
open Max.BackwardEulerClock
open MaxBackwardEulerWordSource.euler_word
open scoped Matrix NNReal

set_option autoImplicit false

private noncomputable def scaledStep (n : ℕ) (s : Step) : LossMatrix n :=
  (decodeDuration s.duration : ℝ) • decodeGenerator n s.generator

/-- The clock for each submitted duration `h` uses the generator scaled by `h`
and the unit-rate law, including when the submitted duration is zero. -/
noncomputable def decodeClockWord (w : Word) : List (LossMatrix (dimension w)) :=
  (submittedSteps w).map (scaledStep (dimension w))

/-- Second moment of a deterministic Euclidean state. -/
def stateSecondMoment {n : ℕ} (x : Coordinates n) : LossMatrix n :=
  Matrix.vecMulVec x.ofLp x.ofLp

private theorem stateSecondMoment_psd {n : ℕ} (x : Coordinates n) :
    (stateSecondMoment x).PosSemidef := by
  simpa only [stateSecondMoment, Pi.star_def, star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star x.ofLp

private theorem trace_stateSecondMoment {n : ℕ} (x : Coordinates n) :
    (stateSecondMoment x).trace = ‖x‖ ^ 2 := by
  rw [stateSecondMoment, Matrix.trace_vecMulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

private theorem CheckedStep.secondMoment {n : ℕ} {x : State} {s : Step}
    (h : CheckedStep n x s) :
    (1 + scaledStep n s) * stateSecondMoment (decodeState n s.next) * (1 + scaledStep n s)ᵀ =
      stateSecondMoment (decodeState n x) := by
  have next : (1 + scaledStep n s) *ᵥ (decodeState n s.next).ofLp = (decodeState n x).ofLp :=
    congrArg (fun z : Coordinates n => z.ofLp) h.equation
  simp only [stateSecondMoment, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, next]

private theorem EulerTrace.secondMoment {n : ℕ} {x y : State} {ss : List Step}
    (h : EulerTrace n x ss y)
    (accretive : ∀ A ∈ ss.map (scaledStep n), (A + Aᵀ).PosSemidef) :
    eulerMomentReplay (ss.map (scaledStep n)) (stateSecondMoment (decodeState n x)) =
      stateSecondMoment (decodeState n y) := by
  induction h with
  | nil => rfl
  | @cons x y step rest head tail ih =>
    rw [List.map_cons, eulerMomentReplay_cons_of_equation
      (accretive _ List.mem_cons_self) head.secondMoment]
    exact ih (fun A member => accretive A (List.mem_cons_of_mem _ member))

/-- A clock trace for the same decoded word and initial state determines the
chronological expected heats. Their sum plus the excess terminal trace equals
the Euler energy drop, with a positive semidefinite excess second moment. -/
theorem clock_heat_of_verify {w : Word} {out : Admitted} (h : verify w = ok (.Ok out))
    {C : LossMatrix (dimension w)} {qs : List ℝ}
    (accretive : ∀ A ∈ decodeClockWord w, (A + Aᵀ).PosSemidef)
    (clock : ClockTrace (decodeClockWord w)
      (stateSecondMoment (decodeState (dimension w) w.initial)) C qs) :
    let x := decodeState (dimension w) w.initial
    let y := decodeState (dimension w) out.terminal
    clockReplay (decodeClockWord w) (stateSecondMoment x) = (C, qs) ∧
      (∀ q ∈ qs, 0 ≤ q) ∧
      (C - stateSecondMoment y).PosSemidef ∧
      qs.sum + (C - stateSecondMoment y).trace = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  intro x y
  have replay := clock.sound accretive
  have initial := stateSecondMoment_psd x
  have heat := clockReplay_heat_nonneg initial accretive
  rw [replay] at heat
  have terminal : eulerMomentReplay (decodeClockWord w) (stateSecondMoment x) =
      stateSecondMoment y := (checked_of_verify h).trace.secondMoment accretive
  have gap := clockReplay_terminal_defect initial accretive
  rw [replay, terminal] at gap
  have balance := clockReplay_balance (decodeClockWord w) (stateSecondMoment x)
  rw [replay, trace_stateSecondMoment] at balance
  refine ⟨replay, heat, gap, ?_⟩
  rw [Matrix.trace_sub, trace_stateSecondMoment]
  dsimp only at balance
  linarith only [balance]

/-- info: 'Max.BackwardEulerWordCapture.clock_heat_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clock_heat_of_verify

end Max.BackwardEulerWordCapture
