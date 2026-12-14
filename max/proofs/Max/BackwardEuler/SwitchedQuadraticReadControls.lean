import Max.BackwardEuler.SwitchedQuadraticReadFlow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Controls for exact switched quadratic-read replay

The first model distinguishes derivative depth four from depth five. The
second model distinguishes the certified exponential from one physical
implicit-midpoint step using the same initial vector, generator, and read.
-/

namespace Max.SwitchedQuadraticRead.Controls

open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false

namespace DepthFive

private def rates : Bool → Fin 3 → ℚ
  | false => ![0, 1, 3]
  | true => ![3, 2, 0]

def model : Model (Fin 3) Bool where
  initial := fun _ => 1
  generator i := diagonal (rates i)
  read := !![-5, 12, 20; 12, -45, -15/2; 20, -15/2, 1]

private def factor (i : Bool) (p : Fin 3 × Fin 3) : ℚ := -(rates i p.1 + rates i p.2)

private def moment (a b : ℕ) (p : Fin 3 × Fin 3) : ℚ := factor false p ^ a * factor true p ^ b

private theorem generator_moment (i : Bool) (a b : ℕ) :
    generatorAction (model.generator i) (moment a b) =
      if i then moment a (b+1) else moment (a+1) b := by
  funext p
  have diagonal_action : generatorAction (model.generator i) (moment a b) p =
      factor i p * moment a b p := by
    simp [model, generatorAction, Matrix.diagonal_apply, ite_mul, factor]
    ring
  rw [diagonal_action]
  cases i <;> simp only [Bool.false_eq_true, if_false, if_true, moment, pow_succ] <;> ring

private theorem jets_moment (word : List Bool) (a b : ℕ) :
    jets model.generator (moment a b) word = moment (a + word.count false) (b + word.count true) := by
  induction word generalizing a b with
  | nil => simp [jets]
  | cons i rest ih =>
    change jets model.generator (generatorAction (model.generator i) (moment a b)) rest = _
    rw [generator_moment]
    cases i <;> simp [ih] <;> congr 1 <;> omega

private theorem initial_moment : outer model.initial = moment 0 0 := by
  funext p
  simp [outer, model, moment]

private theorem counts (word : List Bool) : word.count false + word.count true = word.length := by
  induction word with
  | nil => rfl
  | cons i rest ih => cases i <;> simp <;> omega

private theorem short_moments : ∀ a b : Fin 5, a.val + b.val ≤ 4 →
    readout model.read (moment a b) = 0 := by decide +kernel

/-- All 31 infinitesimal words of total length zero through four pass the read check. -/
theorem short_jets_zero (word : List Bool) (short : word.length ≤ 4) :
    readout model.read (jets model.generator (outer model.initial) word) = 0 := by
  have total := counts word
  rw [initial_moment, jets_moment, zero_add, zero_add]
  exact short_moments ⟨word.count false, by omega⟩ ⟨word.count true, by omega⟩ (total.trans_le short)

/-- The pure first-generator word at length five has the exact read −720. -/
theorem fifth_jet : readout model.read
    (jets model.generator (outer model.initial) (List.replicate 5 false)) = -720 := by
  rw [initial_moment, jets_moment]
  decide +kernel

/-- The actual closure equations exclude every possible submitted basis, including overcomplete ones. -/
theorem no_accepted_witness {C : Type*} [Fintype C] (w : Witness (Fin 3) Bool C) :
    check model w ≠ true := by
  intro accepted
  have h := check_implies_jet_zero model w accepted (List.replicate 5 false)
  rw [fifth_jet] at h
  norm_num at h

/-- The signed read on a pure first-generator exponential has an order-five
zero at duration zero, then is strictly negative at every positive duration. -/
theorem physical_first_step_negative (t : ℝ) (positive : 0 < t) :
    readout (realMatrix model.read) (outer (RemeshingQuadraticEnvelope.Flow.transition
      (realMatrix (model.generator false)) t (fun k => (model.initial k : ℝ)))) < 0 := by
  have cast_generator : realMatrix (model.generator false) = diagonal ![(0 : ℝ), 1, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [model, realMatrix, rates, diagonal_apply]
  have endpoint : RemeshingQuadraticEnvelope.Flow.transition (realMatrix (model.generator false)) t
      (fun k => (model.initial k : ℝ)) = ![1, Real.exp (-t), Real.exp (-t) ^ 3] := by
    rw [RemeshingQuadraticEnvelope.Flow.transition, cast_generator, ← Matrix.diagonal_smul,
      Matrix.exp_diagonal]
    funext i
    rw [Matrix.mulVec_diagonal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    fin_cases i <;> simp [model, Pi.smul_apply, ← Real.exp_nat_mul, mul_comm]
  rw [endpoint]
  have value : readout (realMatrix model.read) (outer ![1, Real.exp (-t), Real.exp (-t) ^ 3]) =
      -(1 - Real.exp (-t)) ^ 5 * (Real.exp (-t) + 5) := by
    simp [readout, outer, model, realMatrix, Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  rw [value]
  have gap : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos gap 5)) (by positivity)

end DepthFive

namespace Midpoint

/-- The two symmetric half entries together give the cross term. -/
def model : Model (Fin 3) Unit where
  initial := fun _ => 1
  generator _ := diagonal ![0, 1, 2]
  read := !![0, 0, 1/2; 0, -1, 0; 1/2, 0, 0]

/-- One column for each value of the summed diagonal rates. -/
def witness : Witness (Fin 3) Unit (Fin 5) where
  vectors p c := if p.1.val + p.2.val = c.val then 1 else 0
  seed _ := 1
  coefficients _ := diagonal (fun c => -(c.val : ℚ))

theorem accepted : check model witness = true := by decide +kernel

theorem exact_flow_read_zero (word : List (Unit × {t : ℝ // 0 ≤ t})) :
    readout (realMatrix model.read) (outer (evolve (fun i => realMatrix (model.generator i))
      (fun k => (model.initial k : ℝ)) word)) = 0 := check_sound model witness accepted word

/-- The endpoint solves the physical midpoint equation with duration one and is its unique solution. -/
theorem midpoint_equation_iff (z : Fin 3 → ℚ) :
    (∀ i, z i - model.initial i =
      -(1/2 : ℚ) * (model.generator () *ᵥ (z + model.initial)) i) ↔ z = ![1, 1/3, 0] := by
  constructor
  · intro h
    have coord (i : Fin 3) := h i
    simp only [model, Matrix.mulVec_diagonal, Pi.add_apply] at coord
    funext i
    fin_cases i
    · have h0 : z 0 - 1 = -(1/2 : ℚ) * (0 * (z 0 + 1)) := coord 0
      change z 0 = 1
      linarith only [h0]
    · have h1 : z 1 - 1 = -(1/2 : ℚ) * (1 * (z 1 + 1)) := coord 1
      change z 1 = 1/3
      linarith only [h1]
    · have h2 : z 2 - 1 = -(1/2 : ℚ) * (2 * (z 2 + 1)) := coord 2
      change z 2 = 0
      linarith only [h2]
  · rintro rfl
    decide +kernel

/-- The same read on that physical midpoint endpoint is −1/9. -/
theorem midpoint_read : readout model.read (outer ![1, 1/3, 0]) = -1/9 := by decide +kernel

end Midpoint

end Max.SwitchedQuadraticRead.Controls
