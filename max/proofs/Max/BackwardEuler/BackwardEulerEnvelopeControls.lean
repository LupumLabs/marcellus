import Max.BackwardEuler.ImplicitEulerLossRelative
import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorReplay

/-! # Exact-flow descent does not force backward Euler envelope descent -/

namespace Max.BackwardEulerEnvelopeControls

open Matrix LossRelative RemeshingQuadraticEnvelope
open scoped Matrix NNReal

set_option autoImplicit false

private abbrev Coord := Fin 3
private abbrev Mode := Fin 2
private abbrev Piece := Fin 4

private def rates : Mode → Coord → ℚ := ![![1, 2, 0], ![0, 1, 1]]

/-- Both modes fix one coordinate, with different stationary lines. -/
def generator (m : Mode) : Form Coord := diagonal (rates m)

noncomputable def lossMatrix (m : Mode) : Matrix Coord Coord ℝ :=
  (generator m).map (Rat.castHom ℝ)

private theorem lossMatrix_diag (m : Mode) :
    lossMatrix m = diagonal fun i => (rates m i : ℝ) :=
  diagonal_map (map_zero (Rat.castHom ℝ))

theorem lossMatrix_psd (m : Mode) : (lossMatrix m).PosSemidef := by
  rw [lossMatrix_diag]
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases m <;> fin_cases i <;> norm_num [rates, Matrix.cons_val_two]

theorem lossMatrix_rank (m : Mode) : (lossMatrix m).rank = 2 := by
  classical
  let fixedCoordinate : Mode → Coord := ![2, 0]
  have support (i : Coord) : (rates m i : ℝ) ≠ 0 ↔ i ≠ fixedCoordinate m := by
    fin_cases m <;> fin_cases i <;>
      norm_num [rates, fixedCoordinate, Matrix.cons_val_two, Fin.ext_iff]
  rw [lossMatrix_diag, Matrix.rank_diagonal]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight support)).trans
    (by rw [Fintype.card_subtype_compl]; simp)

private def form (a b c r s : ℚ) : Form (Coord ⊕ Unit) :=
  payoffForm (diagonal ![a, b, c]) ![0, r, 0] s

/-- The pieces are the anchor, unread energy, the multiplier square, and the
piece touching it when the second state coordinate equals the first squared
at multiplier one. -/
def pieces : Piece → Form (Coord ⊕ Unit) :=
  ![form 1 1 1 (1/2) 0, form 1 0 1 0 0, form 0 0 0 0 4, form (-1) 0 0 (1/2) 4]

noncomputable def envelope (x : Coord → ℝ) (lam : ℝ) : ℝ :=
  maxValue (fun i y => eval (pieces i) (augment y lam)) x

private theorem form_eval (a b c r s : ℚ) (x : Coord → ℝ) (lam : ℝ) :
    eval (form a b c r s) (augment x lam) =
      (a : ℝ) * x 0 ^ 2 + (b : ℝ) * x 1 ^ 2 + (c : ℝ) * x 2 ^ 2 +
        2 * lam * (r : ℝ) * x 1 + (s : ℝ) * lam ^ 2 := by
  rw [form, eval_payoffForm]
  simp [eval, diagonal_map (map_zero (Rat.castHom ℝ)), mulVec_diagonal, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_two, pow_two]
  ring

private theorem piece_eval (i : Piece) (x : Coord → ℝ) (lam : ℝ) :
    eval (pieces i) (augment x lam) =
      ![x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + lam * x 1,
        x 0 ^ 2 + x 2 ^ 2, 4 * lam ^ 2, 4 * lam ^ 2 + lam * x 1 - x 0 ^ 2] i := by
  fin_cases i <;>
    simp only [pieces, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    rw [form_eval] <;> push_cast <;> ring

theorem envelope_cap (x : Coord → ℝ) (lam : ℝ) :
    envelope x lam ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + lam * x 1 + (17 / 4) * lam ^ 2 := by
  apply (maxValue_le_iff _ _ _).2
  intro i
  rw [piece_eval]
  fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three] <;>
    nlinarith only [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg lam,
      sq_nonneg (x 1 + lam / 2)]

private def derivativeForms : Mode → Piece → Form (Coord ⊕ Unit) :=
  ![![form (-2) (-4) 0 (-1) 0, form (-2) 0 0 0 0, form 0 0 0 0 0, form 2 0 0 (-1) 0],
    ![form 0 (-2) (-2) (-1/2) 0, form 0 0 (-2) 0 0, form 0 0 0 0 0, form 0 0 0 (-1/2) 0]]

private theorem derivative_form (m : Mode) (i : Piece) :
    generatorDerivative (generator m) (pieces i) = derivativeForms m i := by
  fin_cases m <;> fin_cases i <;> decide +kernel

private theorem derivative_eval (m : Mode) (i : Piece) (x : Coord → ℝ) (lam : ℝ) :
    eval (generatorDerivative (generator m) (pieces i)) (augment x lam) =
      ![![-2 * x 0 ^ 2 - 4 * x 1 ^ 2 - 2 * lam * x 1,
          -2 * x 0 ^ 2, 0, 2 * x 0 ^ 2 - 2 * lam * x 1],
        ![-2 * x 1 ^ 2 - 2 * x 2 ^ 2 - lam * x 1,
          -2 * x 2 ^ 2, 0, -lam * x 1]] m i := by
  rw [derivative_form]
  fin_cases m <;> fin_cases i <;>
    simp only [derivativeForms, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    rw [form_eval] <;> push_cast <;> ring

/-- Every maximizing piece has nonpositive derivative in either mode. -/
theorem active_derivative_nonpos (m : Mode) (i : Piece) (x : Coord → ℝ) (lam : ℝ)
    (active : ∀ j, eval (pieces j) (augment x lam) ≤ eval (pieces i) (augment x lam)) :
    eval (generatorDerivative (generator m) (pieces i)) (augment x lam) ≤ 0 := by
  have dominatesUnread := active 1
  have dominatesMultiplier := active 2
  simp only [piece_eval] at dominatesUnread dominatesMultiplier
  rw [derivative_eval]
  fin_cases m <;> fin_cases i <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three] at dominatesUnread dominatesMultiplier ⊢ <;>
    nlinarith only [dominatesUnread, dominatesMultiplier,
      sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Each exact segment decreases the four-piece maximum. -/
theorem exact_descent (m : Mode) (x : EuclideanSpace ℝ Coord) (lam : ℝ) (t : ℝ≥0) :
    envelope (exactFlow (lossMatrix m) t x).ofLp lam ≤ envelope x.ofLp lam := by
  change envelope (Flow.transition (lossMatrix m) t x.ofLp) lam ≤ envelope x.ofLp lam
  unfold envelope
  apply maxValue_le_of_activeGeneratorDerivatives (g := generator m)
  · intro i y active
    have hy : augment (fun j => y (.inl j)) (y (.inr ())) = y := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => cases j; rfl
    rw [← hy] at active ⊢
    exact active_derivative_nonpos m i _ _ active
  · exact t.coe_nonneg

theorem exact_word_descent (w : List (Mode × ℝ≥0)) (x : EuclideanSpace ℝ Coord) (lam : ℝ) :
    envelope (wordMap (fun k => exactFlow (lossMatrix k.1) k.2) w x).ofLp lam ≤
      envelope x.ofLp lam := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons k tail ih =>
      exact (ih (exactFlow (lossMatrix k.1) k.2 x)).trans (exact_descent k.1 x lam k.2)

def initial : Coord → ℝ := ![1, 1, 0]

private noncomputable def resolved : Coord → ℝ := ![1/2, 1/3, 0]

private theorem resolvent_at_initial :
    (implicitEuler (lossMatrix 0) 1 (WithLp.toLp 2 initial)).ofLp = resolved := by
  have h : WithLp.toLp 2 resolved = implicitEuler (lossMatrix 0) 1 (WithLp.toLp 2 initial) := by
    apply (implicitEuler_solve_iff (lossMatrix_psd 0) 1 _ _).mp
    apply WithLp.ofLp_injective 2
    change (1 + (1 : ℝ) • lossMatrix 0) *ᵥ resolved = initial
    rw [one_smul, add_mulVec, one_mulVec, lossMatrix_diag]
    funext i
    fin_cases i <;>
      norm_num [resolved, initial, rates, Pi.add_apply, mulVec_diagonal, Matrix.cons_val_two]
  exact congrArg WithLp.ofLp h.symm

private theorem initial_value : envelope initial 1 = 4 := by
  apply le_antisymm
  · apply (maxValue_le_iff _ _ _).2
    intro i
    fin_cases i <;> norm_num [piece_eval, initial, Matrix.cons_val_two, Matrix.cons_val_three]
  · have lower := piece_le_maxValue (fun i y => eval (pieces i) (augment y 1)) initial 2
    simpa [piece_eval, initial, envelope, Matrix.cons_val_two, Matrix.cons_val_three] using lower

private theorem resolved_value : envelope resolved 1 = 49 / 12 := by
  apply le_antisymm
  · apply (maxValue_le_iff _ _ _).2
    intro i
    fin_cases i <;> norm_num [piece_eval, resolved, Matrix.cons_val_two, Matrix.cons_val_three]
  · have lower := piece_le_maxValue (fun i y => eval (pieces i) (augment y 1)) resolved 3
    have eq : eval (pieces 3) (augment resolved 1) = 49 / 12 := by
      norm_num [piece_eval, resolved, Matrix.cons_val_two, Matrix.cons_val_three]
    exact (le_of_eq eq.symm).trans lower

/-- The unit backward Euler step raises the same envelope from four to 49/12. -/
theorem backward_euler_increases :
    envelope initial 1 = 4 ∧
      envelope (implicitEuler (lossMatrix 0) 1 (WithLp.toLp 2 initial)).ofLp 1 = 49 / 12 ∧
      envelope initial 1 <
        envelope (implicitEuler (lossMatrix 0) 1 (WithLp.toLp 2 initial)).ofLp 1 := by
  rw [resolvent_at_initial, initial_value, resolved_value]
  norm_num

/-- info: 'Max.BackwardEulerEnvelopeControls.exact_word_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_word_descent

/-- info: 'Max.BackwardEulerEnvelopeControls.backward_euler_increases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms backward_euler_increases

end Max.BackwardEulerEnvelopeControls
