import Max.Remeshing.RemeshingQuadraticEnvelopeFlowReadBlock
import Mathlib.Data.Rat.Star

/-! # A finite Euler word that exceeds the proposed implicit Euler cap

The fixed rational generators, metric, and read give an exact counterexample.
The chronological order is three first-mode steps followed by twenty
second-mode steps, all at step size one quarter.
-/

namespace Max.ImplicitEulerStepObstruction

set_option autoImplicit false

open Matrix
open scoped Matrix
open RemeshingQuadraticEnvelope (run)
open RemeshingQuadraticEnvelope.Projectors (G3 f3)
open RemeshingQuadraticEnvelope.FlowReadBlock (A3 B3)

abbrev State := Fin 3 → ℚ
abbrev Mode := Fin 2
abbrev Operator := Matrix (Fin 3) (Fin 3) ℚ

def generator (mode : Mode) : Operator := ![A3, B3] mode

def stepSize : ℚ := 1 / 4

theorem step_size_positive : 0 < stepSize := by decide +kernel

def stepMatrix (mode : Mode) : Operator := 1 - stepSize • generator mode

def step (mode : Mode) (x : State) : State := stepMatrix mode *ᵥ x

private def upper (a b c : ℚ) : Operator := !![1, a, b; 0, 1, c; 0, 0, 1]

private theorem upper_injective (a b c : ℚ) : Function.Injective (upper a b c).mulVec := by
  apply Matrix.mulVec_injective_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det]
  have determinant : (upper a b c).det = 1 := by
    simp [upper, Matrix.det_fin_three]
  rw [determinant]
  exact isUnit_one

private def factor (d : State) (a b c : ℚ) : Operator :=
  (upper a b c)ᴴ * diagonal d * upper a b c

private theorem factor_posDef (d : State) (a b c : ℚ) (hd : ∀ i, 0 < d i) :
    (factor d a b c).PosDef :=
  (Matrix.PosDef.diagonal hd).conjTranspose_mul_mul_same (upper_injective a b c)

private theorem factor_posSemidef (d : State) (a b c : ℚ) (hd : ∀ i, 0 ≤ d i) :
    (factor d a b c).PosSemidef :=
  (Matrix.PosSemidef.diagonal hd).conjTranspose_mul_mul_same _

theorem metric_posDef : G3.PosDef := by
  rw [show G3 = factor ![11/14, 118/99, 38/59] (-14/33) (14/33) (40/59) by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel]
  apply factor_posDef
  intro i
  fin_cases i <;> decide +kernel

theorem generator_posSemidef (mode : Mode) : (G3 * generator mode).PosSemidef := by
  fin_cases mode
  · change (G3 * generator 0).PosSemidef
    rw [show G3 * generator 0 = factor ![1, 8/9, 0] (-2/3) (2/3) 2 by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel]
    apply factor_posSemidef
    intro i
    fin_cases i <;> decide +kernel
  · change (G3 * generator 1).PosSemidef
    rw [show G3 * generator 1 = factor ![1, 32/9, 0] (-2/3) (2/3) (1/2) by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel]
    apply factor_posSemidef
    intro i
    fin_cases i <;> decide +kernel

/-- The strict Euler step test, in the form `G * (I - h L) ≻ 0`. -/
theorem step_metric_posDef (mode : Mode) : (G3 * stepMatrix mode).PosDef := by
  fin_cases mode
  · change (G3 * stepMatrix 0).PosDef
    rw [show G3 * stepMatrix 0 = factor ![15/28, 128/135, 1/8] (-14/45) (14/45) (13/32) by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel]
    apply factor_posDef
    intro i
    fin_cases i <;> decide +kernel
  · change (G3 * stepMatrix 1).PosDef
    rw [show G3 * stepMatrix 1 = factor ![15/28, 38/135, 8/19] (-14/45) (14/45) (26/19) by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel]
    apply factor_posDef
    intro i
    fin_cases i <;> decide +kernel

def word : List Mode := List.replicate 3 0 ++ List.replicate 20 1

def initial : State := ![17, 16, -1]

def cap : ℚ := 955209 / 20900000

def energy (x : State) : ℚ := x ⬝ᵥ (G3 *ᵥ x)

def read (x : State) : ℚ := f3 ⬝ᵥ x

def output : State := run step word initial

def energyDrop : ℚ := energy initial - energy output

def readChange : ℚ := read output - read initial

theorem loss_positive : 0 < energyDrop := by decide +kernel

theorem violates_cap : cap * energyDrop < readChange ^ 2 := by decide +kernel

/-- Any bound asserted for all rational states and all finite Euler words
fails at the indicated step and cap. -/
theorem no_word_bound :
    ¬ ∀ (w : List Mode) (x : State),
      (read (run step w x) - read x) ^ 2 ≤ cap * (energy x - energy (run step w x)) := by
  intro bound
  exact (not_le_of_gt violates_cap) (bound word initial)

/-- info: 'Max.ImplicitEulerStepObstruction.step_metric_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_metric_posDef
/-- info: 'Max.ImplicitEulerStepObstruction.loss_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loss_positive
/-- info: 'Max.ImplicitEulerStepObstruction.violates_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms violates_cap
/-- info: 'Max.ImplicitEulerStepObstruction.no_word_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_word_bound

end Max.ImplicitEulerStepObstruction
