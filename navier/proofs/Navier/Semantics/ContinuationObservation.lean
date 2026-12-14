import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A continuation summary must preserve each reached outcome, including the
returned state, the stop flag, and any receipt. Per-operation checks suffice
when they use the same summary for every operation. -/

namespace Navier.Semantics.ContinuationObservation

set_option autoImplicit false

inductive Attempt (State Receipt : Type*) where
  | advanced (state : State) (receipt : Receipt)
  | stopped (returned : State) (receipt : Receipt)

namespace Attempt

variable {State Summary Receipt : Type*}

def mapState (f : State → Summary) : Attempt State Receipt → Attempt Summary Receipt
  | .advanced state receipt => .advanced (f state) receipt
  | .stopped returned receipt => .stopped (f returned) receipt

def prepend (receipt : Receipt) : Attempt State (List Receipt) → Attempt State (List Receipt)
  | .advanced state rest => .advanced state (receipt :: rest)
  | .stopped returned rest => .stopped returned (receipt :: rest)

private theorem mapState_prepend (f : State → Summary) (receipt : Receipt)
    (result : Attempt State (List Receipt)) :
    (result.prepend receipt).mapState f = (result.mapState f).prepend receipt := by
  cases result <;> rfl

end Attempt

/-- Return each reached receipt in order, including the receipt that stopped the run. -/
def run {State Action Receipt : Type*} (step : State → Action → Attempt State Receipt) :
    List Action → State → Attempt State (List Receipt)
  | [], state => .advanced state []
  | action :: rest, state =>
    match step state action with
    | .advanced next receipt => (run step rest next).prepend receipt
    | .stopped returned receipt => .stopped returned [receipt]

theorem run_map {State Summary Action Receipt : Type*}
    (summarize : State → Summary) (step : State → Action → Attempt State Receipt)
    (summaryStep : Summary → Action → Attempt Summary Receipt)
    (factors : ∀ state action, (step state action).mapState summarize =
      summaryStep (summarize state) action)
    (word : List Action) (state : State) :
    (run step word state).mapState summarize = run summaryStep word (summarize state) := by
  induction word generalizing state with
  | nil => rfl
  | cons action rest ih =>
    have agrees := factors state action
    cases reached : step state action with
    | advanced next receipt =>
      simp only [reached, Attempt.mapState] at agrees
      simp [run, reached, ← agrees, Attempt.mapState_prepend, ih]
    | stopped returned receipt =>
      simp only [reached, Attempt.mapState] at agrees
      simp [run, reached, ← agrees, Attempt.mapState]

/-- The returned readout and reached receipt sequence factor through the same summary. -/
theorem observed_run {State Summary Action Receipt Readout : Type*}
    (summarize : State → Summary) (step : State → Action → Attempt State Receipt)
    (summaryStep : Summary → Action → Attempt Summary Receipt)
    (read : State → Readout) (summaryRead : Summary → Readout)
    (stepFactors : ∀ state action, (step state action).mapState summarize =
      summaryStep (summarize state) action)
    (readFactors : ∀ state, read state = summaryRead (summarize state))
    (word : List Action) (state : State) :
    (run step word state).mapState read =
      (run summaryStep word (summarize state)).mapState summaryRead := by
  rw [← run_map summarize step summaryStep stepFactors]
  cases run step word state <;> simp [Attempt.mapState, readFactors]

/-- An exact matrix identity can certify step factorization for a linear action. -/
theorem matrix_factors {states summaries : ℕ}
    (observe : Matrix (Fin summaries) (Fin states) ℚ)
    (step : Matrix (Fin states) (Fin states) ℚ)
    (summaryStep : Matrix (Fin summaries) (Fin summaries) ℚ)
    (commutes : observe * step = summaryStep * observe) (state : Fin states → ℚ) :
    observe.mulVec (step.mulVec state) = summaryStep.mulVec (observe.mulVec state) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commutes]

namespace Controls

abbrev Mass := Fin 4 → ℚ

def first (state : Mass) : ℚ := state 0
def total (state : Mass) : ℚ := state 0 + state 1 + state 2 + state 3
def swapMiddle (state : Mass) : Mass := ![state 0, state 2, state 1, state 3]
def swapFirst (state : Mass) : Mass := ![state 1, state 0, state 2, state 3]
def x : Mass := ![1/8, 1/8, 5/8, 1/8]
def y : Mass := ![1/8, 1/8, 1/8, 5/8]

def iterate (step : Mass → Mass) (state : Mass) : ℕ → Mass
  | 0 => state
  | n + 1 => step (iterate step state n)

theorem swaps_preserve_total (state : Mass) :
    total (swapMiddle state) = total state ∧ total (swapFirst state) = total state := by
  constructor
  · change state 0 + state 2 + state 1 + state 3 = _
    unfold total
    ring
  · change state 1 + state 0 + state 2 + state 3 = _
    unfold total
    ring

private theorem middle_first (state : Mass) (n : ℕ) :
    first (iterate swapMiddle state n) = first state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change first (iterate swapMiddle state n) = first state
    exact ih

private theorem first_fixed (state : Mass) (fixed : swapFirst state = state) (n : ℕ) :
    iterate swapFirst state n = state := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, ih, fixed]

theorem single_operation_agreement (n : ℕ) :
    first (iterate swapMiddle x n) = first (iterate swapMiddle y n) ∧
      first (iterate swapFirst x n) = first (iterate swapFirst y n) := by
  have x_fixed : swapFirst x = x := by
    funext i
    fin_cases i <;> decide +kernel
  have y_fixed : swapFirst y = y := by
    funext i
    fin_cases i <;> decide +kernel
  constructor
  · rw [middle_first, middle_first]
    decide +kernel
  · rw [first_fixed x x_fixed, first_fixed y y_fixed]
    decide +kernel

/-- A mixed word distinguishes the two positive conserved mass states at an inclusive guard. -/
theorem mixed_operations_separate :
    (∀ i, 0 < x i ∧ 0 < y i) ∧ total x = 1 ∧ total y = 1 ∧
      first (swapFirst (swapMiddle x)) = 5/8 ∧ first (swapFirst (swapMiddle y)) = 1/8 ∧
      1/2 ≤ first (swapFirst (swapMiddle x)) ∧ first (swapFirst (swapMiddle y)) < 1/2 := by
  decide +kernel

private def workStep (stop : Bool) (_ : Unit) : Attempt Bool ℕ :=
  if stop then .stopped false 1 else .advanced false 1

/-- The same returned state and debit cannot hide a difference in admission. -/
theorem forgetting_stop_prevents_factorization :
    ¬ ∃ summaryStep : Unit → Unit → Attempt Unit ℕ,
      ∀ state, (workStep state ()).mapState (fun _ => ()) = summaryStep () () := by
  rintro ⟨_, agrees⟩
  have contradiction := (agrees true).trans (agrees false).symm
  simp [workStep, Attempt.mapState] at contradiction

end Controls

end Navier.Semantics.ContinuationObservation

/-- info: 'Navier.Semantics.ContinuationObservation.run_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuationObservation.run_map

/-- info: 'Navier.Semantics.ContinuationObservation.observed_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuationObservation.observed_run

/-- info: 'Navier.Semantics.ContinuationObservation.matrix_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuationObservation.matrix_factors

/-- info: 'Navier.Semantics.ContinuationObservation.Controls.mixed_operations_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ContinuationObservation.Controls.mixed_operations_separate
