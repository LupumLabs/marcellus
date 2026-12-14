import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorWord
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The rational five-piece, one-mode envelope data

The physical order is `(a,u,w)`, with an additional fixed multiplier `b`.
The scalar formulas take arguments in the report's order `(a,b,u,w)`.
The matrices encode the actual generator and payoffs of the envelope.
-/

namespace Max.OneModeEnvelope

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix

abbrev Coord := Fin 3
abbrev Aug := Coord ⊕ Unit
abbrev Piece := Fin 5

def gram : Form Coord := diagonal ![4096, 16384, 16384]

def load : Coord → ℚ := ![16384, 0, 0]

def generator : Form Coord := diagonal ![0, 1, 1]

def budget : ℚ := 10 * 16384

def model : GeneratorModel Coord Unit := ⟨gram, load, fun _ => generator, budget⟩

/-- The piece order is `H,J,P,K,Q`. The fifth piece is the model's anchor. -/
def pieces : Piece → Form Aug := ![
  payoffForm !![0, 1, 0; 1, 0, 0; 0, 0, 0] ![0, 0, 1] 0,
  payoffForm !![1, 1, 0; 1, 0, 1; 0, 1, 0] ![0, 0, 1] (1/2),
  payoffForm (diagonal ![0, 1, 2]) ![1, 0, 0] 0,
  payoffForm !![1, -2, 0; -2, 1, 3; 0, 3, 1] ![0, 0, -2] (1/2),
  payoffForm gram load 0]

theorem pieces_symmetric (i : Piece) : (pieces i).IsSymm := by
  fin_cases i <;> decide +kernel

theorem anchor_eq : pieces 4 = payoffForm gram load 0 := rfl

theorem gram_posDef : (gram.map (Rat.castHom ℝ)).PosDef := by
  rw [gram, diagonal_map (map_zero (Rat.castHom ℝ))]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Matrix.cons_val]

theorem metric_loss_diagonal :
    (gram * generator).map (Rat.castHom ℝ) = diagonal (![0, 16384, 16384] : Coord → ℝ) := by
  have h : gram * generator = diagonal (![0, 16384, 16384] : Coord → ℚ) := by decide +kernel
  rw [h, diagonal_map (map_zero (Rat.castHom ℝ))]
  congr 1
  funext i
  fin_cases i <;> norm_num [Matrix.cons_val]

theorem metric_loss_posSemidef : ((gram * generator).map (Rat.castHom ℝ)).PosSemidef := by
  rw [metric_loss_diagonal]
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [Matrix.cons_val]

theorem metric_loss_rank : ((gram * generator).map (Rat.castHom ℝ)).rank = 2 := by
  classical
  rw [metric_loss_diagonal, Matrix.rank_diagonal]
  have support (i : Coord) : (![0, 16384, 16384] i : ℝ) ≠ 0 ↔ i ≠ 0 := by
    fin_cases i <;> norm_num [Matrix.cons_val, Fin.ext_iff]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight support)).trans
    (by rw [Fintype.card_subtype_compl]; simp)

/-- The kernel is precisely the stationary physical `a` axis. -/
theorem generator_kernel (x : Coord → ℝ) :
    generator.map (Rat.castHom ℝ) *ᵥ x = 0 ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [generator, diagonal_map (map_zero (Rat.castHom ℝ))]
  constructor
  · intro h
    constructor
    · simpa [Matrix.mulVec_diagonal] using congrFun h 1
    · simpa [Matrix.mulVec_diagonal, Matrix.cons_val] using congrFun h 2
  · rintro ⟨hu, hw⟩
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec_diagonal, Matrix.cons_val, hu, hw]
    exact hw

/-- Exact scalar payoffs in the report's argument order. -/
noncomputable def pieceValue (i : Piece) (a b u w : ℝ) : ℝ :=
  match i.val with
  | 0 => 2*(a*u+b*w)
  | 1 => a^2+b^2/2+2*(a*u+b*w)+2*u*w
  | 2 => 2*a*b+u^2+2*w^2
  | 3 => a^2+b^2/2-4*(a*u+b*w)+u^2+6*u*w+w^2
  | _ => 16384*(a^2/4+2*a*b+u^2+w^2)

/-- The `F` rows in the report are the negatives of the exact flow derivatives. -/
noncomputable def negativeDerivativeValue (i : Piece) (a b u w : ℝ) : ℝ :=
  match i.val with
  | 0 => 2*(a*u+b*w)
  | 1 => 2*(a*u+b*w)+4*u*w
  | 2 => 2*u^2+4*w^2
  | 3 => -4*(a*u+b*w)+2*(u^2+6*u*w+w^2)
  | _ => 32768*(u^2+w^2)

theorem piece_eval (i : Piece) (x : Coord → ℝ) (b : ℝ) :
    eval (pieces i) (augment x b) = pieceValue i (x 0) b (x 1) (x 2) := by
  fin_cases i <;> simp only [pieces, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    rw [eval_payoffForm] <;> norm_num [pieceValue, eval, gram, load, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.cons_val_two, Matrix.cons_val] <;>
    try simp +decide
  all_goals ring

theorem negative_derivative_eval (i : Piece) (x : Coord → ℝ) (b : ℝ) :
    -eval (generatorDerivative generator (pieces i)) (augment x b) =
      negativeDerivativeValue i (x 0) b (x 1) (x 2) := by
  rw [eval_generatorDerivative]
  fin_cases i <;> norm_num [negativeDerivativeValue, generator, liftGenerator, pieces, gram, load,
    payoffForm, augment, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    Matrix.diagonal_apply, Matrix.cons_val] <;> simp +decide <;> ring

/-- The selected derivative has a global two-square residual at the rates
`(√2,1)` on the `J,P` comparisons. -/
theorem selected_residual (a b u w : ℝ) :
    negativeDerivativeValue 0 a b u w -
      Real.sqrt 2 * (pieceValue 0 a b u w - pieceValue 1 a b u w) -
      (pieceValue 0 a b u w - pieceValue 2 a b u w) =
      Real.sqrt 2 * (a + Real.sqrt 2 * b / 2)^2 + (u + Real.sqrt 2*w)^2 := by
  change 2*(a*u+b*w) -
    Real.sqrt 2*(2*(a*u+b*w)-(a^2+b^2/2+2*(a*u+b*w)+2*u*w)) -
    (2*(a*u+b*w)-(2*a*b+u^2+2*w^2)) = _
  linear_combination -(a*b + Real.sqrt 2*b^2/4 + w^2) *
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- At zero multiplier the anchor strictly wins at every nonzero physical state. -/
theorem anchor_strict_at_zero_multiplier (x : Coord → ℝ) (hne : x ≠ 0) (i : Piece)
    (hi : i ≠ 4) : eval (pieces i) (augment x 0) < eval (pieces 4) (augment x 0) := by
  have hnorm : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra! h
    apply hne
    funext k
    fin_cases k
    · exact sq_eq_zero_iff.mp (show x 0 ^ 2 = 0 by
        linarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
    · exact sq_eq_zero_iff.mp (show x 1 ^ 2 = 0 by
        linarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
    · exact sq_eq_zero_iff.mp (show x 2 ^ 2 = 0 by
        linarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)])
  rw [piece_eval, piece_eval]
  fin_cases i <;> norm_num [pieceValue] at hi ⊢
  case «4» => exact hi rfl
  all_goals nlinarith only [hnorm, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
    sq_nonneg (x 0-x 1), sq_nonneg (x 0+x 1), sq_nonneg (x 1-x 2)]

end Max.OneModeEnvelope

/-- info: 'Max.OneModeEnvelope.selected_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OneModeEnvelope.selected_residual

/-- info: 'Max.OneModeEnvelope.anchor_strict_at_zero_multiplier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OneModeEnvelope.anchor_strict_at_zero_multiplier
