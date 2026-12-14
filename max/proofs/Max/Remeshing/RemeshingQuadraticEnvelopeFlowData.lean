import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full coordinates for the projector short-flow witness

The metric, read load, second loss matrix, and projectors are the full
five-dimensional data of Instance B. The rational generator is checked against
the loss matrix before it is used in an exponential.
-/

namespace Max.RemeshingQuadraticEnvelope.FlowData

set_option autoImplicit false

open Matrix
open scoped Matrix

abbrev Index := Fin 5
abbrev Vec := Index → ℝ
abbrev Mat := Matrix Index Index ℝ

noncomputable section

def G : Mat :=
  !![1159/5544, -19/198, 19/198, 19/198, -19/198;
    -19/198, 52/99, 1/6, 14/99, 1/6;
    19/198, 1/6, 52/99, 1/6, 14/99;
    19/198, 14/99, 1/6, 52/99, 1/6;
    -19/198, 1/6, 14/99, 1/6, 52/99]

def f : Vec := ![-1/28, -1/12, -1/12, -1/12, -1/12]

def Q2 : Mat :=
  !![1/6, 1/6, 1/3, 1/6, 0;
    1/6, 1, 1/3, 1, 1/3;
    1/3, 1/3, 2/3, 1/3, 0;
    1/6, 1, 1/3, 1, 1/3;
    0, 1/3, 0, 1/3, 2/3]

def P : Mat :=
  (1/66 : ℝ) • !![38, -28, -56, -28, -56;
    -7, 26, -14, -40, -14;
    -19, 14, 28, 14, 28;
    7, -26, 14, 40, 14;
    0, 0, 0, 0, 0]

def Q : Mat :=
  (1/66 : ℝ) • !![38, 56, 28, 56, 28;
    19, 28, 14, 28, 14;
    7, -14, 26, -14, -40;
    0, 0, 0, 0, 0;
    -7, 14, -26, 14, 40]

def B : Mat :=
  !![14/19, 28/19, 28/19, 28/19, 28/19;
    20/57, 116/57, 40/57, 116/57, 40/57;
    5/12, -40/57, 5/6, -40/57, -103/114;
    -1/57, 74/57, -2/57, 74/57, -2/57;
    -1/12, 2/57, -1/6, 2/57, 179/114]

theorem metric_symmetric : G.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.cons_val]

private theorem metric_energy_squares (x : Vec) :
    x ⬝ᵥ (G *ᵥ x) =
      (19/168) * (x 0)^2 +
      (1/6) * ((x 1 + x 3)^2 + (x 2 + x 4)^2 + (x 1 + x 3 + (x 2 + x 4))^2) +
      (19/99) * ((x 1 - x 3 - x 0 / 2)^2 + (x 2 - x 4 + x 0 / 2)^2) := by
  norm_num [G, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val]
  rw [show (2 : Fin 4).succ = 3 from rfl, show (2 : Fin 3).succ.succ = 4 from rfl]
  ring

theorem metric_posDef : G.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simpa using metric_symmetric) ?_
  intro x hx
  rw [star_trivial, metric_energy_squares]
  by_contra! h
  have h0 := sq_nonneg (x 0)
  have h13 := sq_nonneg (x 1 + x 3)
  have h24 := sq_nonneg (x 2 + x 4)
  have hsum := sq_nonneg (x 1 + x 3 + (x 2 + x 4))
  have hd13 := sq_nonneg (x 1 - x 3 - x 0 / 2)
  have hd24 := sq_nonneg (x 2 - x 4 + x 0 / 2)
  have hz0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) h0)
  have hz13 : x 1 + x 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) h13)
  have hz24 : x 2 + x 4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) h24)
  have hzd13 : x 1 - x 3 - x 0 / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hd13)
  have hzd24 : x 2 - x 4 + x 0 / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hd24)
  have hz1 : x 1 = 0 := by linarith only [hz0, hz13, hzd13]
  have hz2 : x 2 = 0 := by linarith only [hz0, hz24, hzd24]
  have hz3 : x 3 = 0 := by linarith only [hz1, hz13]
  have hz4 : x 4 = 0 := by linarith only [hz2, hz24]
  apply hx
  funext i
  fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2
  · exact hz3
  · exact hz4

private theorem loss_energy_squares (x : Vec) :
    x ⬝ᵥ (Q2 *ᵥ x) =
      (1/6) * (x 0 + x 1 + 2 * x 2 + x 3)^2 +
      (5/6) * (x 1 + x 3 + (2/5) * x 4)^2 + (8/15) * (x 4)^2 := by
  norm_num [Q2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val]
  rw [show (2 : Fin 4).succ = 3 from rfl, show (2 : Fin 3).succ.succ = 4 from rfl]
  ring

theorem loss_posSemidef : Q2.PosSemidef := by
  have hsym : Q2.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q2, Matrix.cons_val]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hsym) (fun x => ?_)
  rw [star_trivial, loss_energy_squares]
  positivity

theorem metric_mul_generator : G * B = Q2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G, B, Q2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val]

theorem generator_eq : B = G⁻¹ * Q2 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det G).mp metric_posDef.isUnit
  rw [← metric_mul_generator, G.nonsing_inv_mul_cancel_left B hdet]

end

end Max.RemeshingQuadraticEnvelope.FlowData

/-- info: 'Max.RemeshingQuadraticEnvelope.FlowData.generator_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FlowData.generator_eq

/-- info: 'Max.RemeshingQuadraticEnvelope.FlowData.loss_posSemidef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FlowData.loss_posSemidef
