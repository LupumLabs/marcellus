import Max.Remeshing.RemeshingQuadraticEnvelopeRationalViolation
import Max.Frontiers.QuadraticEnvelopeAlgebraicControls
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A rational envelope violation can require a different winning piece

Use state coordinates `(x,y,t)` and a fixed multiplier. The selected piece is
`H = (t²−y²)/2`. Four companions subtract the guards `t² ± (x²−2y²)` and
`t² ± ty` from `H`. The generator fixes `x` and dissipates `y,t` at unit rate.
At `t = 0` the first pair forces `x² = 2y²`. At `t ≠ 0` the second pair gives
`y² ≤ t²`.
-/

namespace Max.RationalEnvelopeViolationControls

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix

abbrev Coord := Fin 3
abbrev Aug := Coord ⊕ Unit
abbrev Piece := Fin 5

def generator : Form Coord := diagonal ![0, 1, 1]

private def selected : Form Coord := diagonal ![0, -1/2, 1/2]

private def mixed : Form Coord := !![0, 0, 0; 0, 0, 1/2; 0, 1/2, 0]

private def guards : Fin 4 → Form Coord :=
  ![diagonal ![1, -2, 1], diagonal ![-1, 2, 1],
    diagonal ![0, 0, 1] + mixed, diagonal ![0, 0, 1] - mixed]

/-- Piece zero is `H`, and piece `k.succ` subtracts guard `k`. -/
def pieces (i : Piece) : Form Aug :=
  fromBlocks (Fin.cases selected (fun k => selected - guards k) i) 0 0 0

private def point {K : Type*} [Zero K] (x y t : K) : Aug → K := Sum.elim ![x, y, t] 0

def strictPoint : Aug → ℚ := point 0 0 1
noncomputable def irrationalPoint : Aug → ℝ := point (Real.sqrt 2) 1 0
def companionPoint : Aug → ℚ := point (3/2) 1 0

private theorem selected_derivative :
    generatorDerivative generator (pieces 0) =
      (fromBlocks (diagonal ![0, 1, -1] : Form Coord) 0 0 0 : Form Aug) := by
  decide +kernel

private def guardValues (x y t : ℝ) : Fin 4 → ℝ :=
  ![t ^ 2 + (x ^ 2 - 2 * y ^ 2), t ^ 2 - (x ^ 2 - 2 * y ^ 2), t ^ 2 + t * y, t ^ 2 - t * y]

private theorem eval_state_block (a : Form Coord) (z : Aug → ℝ) :
    eval (fromBlocks a 0 0 0 : Form Aug) z = eval a (fun i => z (.inl i)) := by
  simp [eval, mulVec, dotProduct, Fintype.sum_sum_type]

private theorem comparison (k : Fin 4) (z : Aug → ℝ) :
    eval (pieces 0) z - eval (pieces k.succ) z =
      guardValues (z (.inl 0)) (z (.inl 1)) (z (.inl 2)) k := by
  have matrix : pieces 0 - pieces k.succ = fromBlocks (guards k) 0 0 0 := by
    fin_cases k <;> decide +kernel
  rw [← eval_sub, matrix, eval_state_block]
  fin_cases k <;>
    norm_num [eval, guards, mixed, guardValues, mulVec, dotProduct, Fin.sum_univ_three,
      diagonal_apply, Matrix.cons_val_two, Matrix.cons_val_three] <;> simp +decide <;> ring

private theorem derivative_value (z : Aug → ℝ) :
    eval (generatorDerivative generator (pieces 0)) z = z (.inl 1) ^ 2 - z (.inl 2) ^ 2 := by
  rw [selected_derivative, eval_state_block]
  norm_num [eval, mulVec, dotProduct, Fin.sum_univ_three, diagonal_apply, Matrix.cons_val_two]
  simp +decide
  ring

/-- The selected piece wins every comparison strictly at a rational state. -/
theorem named_strict_activity :
    ∀ j : Piece, j ≠ 0 → evalRat (pieces j) strictPoint < evalRat (pieces 0) strictPoint := by
  decide +kernel

/-- Every comparison is an equality at this irrational point, and the selected derivative is one. -/
theorem named_irrational_violation :
    (∀ j, eval (pieces j) irrationalPoint ≤ eval (pieces 0) irrationalPoint) ∧
      0 < eval (generatorDerivative generator (pieces 0)) irrationalPoint := by
  have tie (j : Piece) : eval (pieces j) irrationalPoint = eval (pieces 0) irrationalPoint := by
    refine Fin.cases rfl (fun k => ?_) j
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [comparison]
    fin_cases k <;>
      norm_num [guardValues, irrationalPoint, point, Matrix.cons_val_two, Matrix.cons_val_three]
  have one : eval (generatorDerivative generator (pieces 0)) irrationalPoint = 1 := by
    rw [derivative_value]
    norm_num [irrationalPoint, point, Matrix.cons_val_two]
  exact ⟨fun j => (tie j).le, one ▸ zero_lt_one⟩

/-- The selected row admits no rational violating point, including at ties. -/
theorem named_no_rational_violation (r : Aug → ℚ) :
    checkRationalGeneratorViolation generator pieces 0 r = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨active, bad⟩ := (checkRationalGeneratorViolation_iff generator pieces 0 r).1 accepted
  let x := r (.inl 0)
  let y := r (.inl 1)
  let t := r (.inl 2)
  have feasible (k : Fin 4) : 0 ≤ guardValues (x : ℝ) y t k := by
    rw [← comparison k (fun i => (r i : ℝ))]
    exact sub_nonneg.mpr (active _)
  have sign : 0 < (y : ℝ) ^ 2 - (t : ℝ) ^ 2 := by rwa [derivative_value] at bad
  by_cases ht : t = 0
  · have left : 0 ≤ (t : ℝ) ^ 2 + ((x : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2) := feasible 0
    have right : 0 ≤ (t : ℝ) ^ 2 - ((x : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2) := feasible 1
    rw [ht, Rat.cast_zero] at left right
    have eq : (x : ℝ) ^ 2 = 2 * (y : ℝ) ^ 2 := by linarith
    have eqRat : x ^ 2 = 2 * y ^ 2 := by exact_mod_cast eq
    have hy := (QuadraticEnvelopeAlgebraicControls.rational_equality_only_zero eqRat).2
    simp [ht, hy] at sign
  · have left : 0 ≤ (t : ℝ) ^ 2 + t * (y : ℝ) := feasible 2
    have right : 0 ≤ (t : ℝ) ^ 2 - t * (y : ℝ) := feasible 3
    have nonzero : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    nlinarith only [mul_nonneg left right, mul_pos (sq_pos_of_ne_zero nonzero) sign]

/-- At this rational state piece two is a strict winner with derivative five. -/
theorem companion_violation :
    checkRationalGeneratorViolation generator pieces 2 companionPoint = true ∧
    (∀ j : Piece, j ≠ 2 →
      evalRat (pieces j) companionPoint < evalRat (pieces 2) companionPoint) ∧
    evalRat (generatorDerivative generator (pieces 2)) companionPoint = 5 := by
  decide +kernel

/-- info: 'Max.RationalEnvelopeViolationControls.named_irrational_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms named_irrational_violation

/-- info: 'Max.RationalEnvelopeViolationControls.named_no_rational_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms named_no_rational_violation

/-- info: 'Max.RationalEnvelopeViolationControls.companion_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms companion_violation

end Max.RationalEnvelopeViolationControls
