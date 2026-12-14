import Max.BackwardEuler.OneModeEnvelope
import Max.BackwardEuler.OneModeEnvelopeRates

/-! # Truth redundancy can enlarge the rational rate set -/

namespace Max.OneModeEnvelope

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix

set_option autoImplicit false

/-- The three local pieces H, J, P. -/
def localPieces : Fin 3 → Form Aug := ![pieces 0, pieces 1, pieces 2]

/-- The local list with a zero piece appended. -/
def localWithZero : Fin 4 → Form Aug := ![pieces 0, pieces 1, pieces 2, 0]

private theorem H_derivative (y : Aug → ℝ) :
    -eval (generatorDerivative generator (pieces 0)) y = eval (pieces 0) y := by
  let x : Coord → ℝ := fun i => y (.inl i)
  let b := y (.inr ())
  have hy : augment x b = y := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => cases i; rfl
  rw [← hy, negative_derivative_eval, piece_eval]
  rfl

/-- The zero piece leaves the complete closed comparison region of H intact. -/
theorem local_active_iff_with_zero (y : Aug → ℝ) :
    (∀ j, eval (localPieces j) y ≤ eval (localPieces 0) y) ↔
      (∀ j, eval (localWithZero j) y ≤ eval (localWithZero 0) y) := by
  constructor
  · intro old j
    fin_cases j
    · exact old 0
    · exact old 1
    · exact old 2
    · have q₁ : eval (pieces 1) y ≤ eval (pieces 0) y := old 1
      have q₂ : eval (pieces 2) y ≤ eval (pieces 0) y := old 2
      let x : Coord → ℝ := fun i => y (.inl i)
      let b := y (.inr ())
      have hy : augment x b = y := by
        funext k
        cases k with
        | inl k => rfl
        | inr k => cases k; rfl
      rw [← hy] at q₁ q₂
      have derivative := selected_derivative_nonpos_of_two_guards x b q₁ q₂
      rw [hy] at derivative
      have aboveZero := neg_nonneg.mpr derivative
      rw [H_derivative] at aboveZero
      change eval (0 : Form Aug) y ≤ eval (pieces 0) y
      simpa [eval] using aboveZero
  · intro extended j
    fin_cases j
    · exact extended 0
    · exact extended 1
    · exact extended 2

/-- The local pair of guards admits no rational rate witness. -/
theorem local_generator_row_rejected (row : GeneratorRow (Fin 3) Coord) :
    checkGeneratorRow generator localPieces 0 row = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨_, bound⟩ := generator_bound_of_checkGeneratorRow accepted
  apply no_rational_full_rate (row.rates 1) (row.rates 2) 0 0 le_rfl le_rfl
  intro y
  have hy := bound y
  simp only [localPieces, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self, mul_zero, zero_add] at hy
  simp only [selectedFullResidual, selectedGuard, Rat.cast_zero, zero_mul, sub_zero]
  linarith only [hy]

/-- On the same active region the extra comparison certifies the row with an
integer rate and zero residual. -/
theorem with_zero_rate_checked :
    checkGeneratorRow generator localWithZero 0 ⟨![0, 0, 0, 1], ⟨0, 0⟩⟩ = true := by
  decide +kernel

/-- info: 'Max.OneModeEnvelope.local_active_iff_with_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_active_iff_with_zero

end Max.OneModeEnvelope
