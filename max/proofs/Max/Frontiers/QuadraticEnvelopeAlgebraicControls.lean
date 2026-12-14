import Max.Frontiers.ActiveQuadraticQuartic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! # Quadratic envelope controls for irrational rates and algebraic violations -/

namespace Max.QuadraticEnvelopeAlgebraicControls

set_option autoImplicit false

open RemeshingQuadraticEnvelope
open ActiveQuadraticQuartic

/-- The generic one-guard example, with nonsquare parameter two. -/
noncomputable def guard (a b c d : ℝ) : ℝ := -a ^ 2 - b ^ 2 / 2 - 2 * c * d

def derivative (a b c d : ℝ) : ℝ := -2 * a * b - c ^ 2 - 2 * d ^ 2

noncomputable def residual (r a b c d : ℝ) : ℝ := -derivative a b c d - r * guard a b c d

private theorem sqrtTwoSq : (Real.sqrt 2 : ℝ) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem sqrtTwoResidual (a b c d : ℝ) :
    residual (Real.sqrt 2) a b c d =
      Real.sqrt 2 / 2 * (Real.sqrt 2 * a + b) ^ 2 + (c + Real.sqrt 2 * d) ^ 2 := by
  unfold residual derivative guard
  linear_combination -(Real.sqrt 2 / 2 * a ^ 2 + a * b + d ^ 2) * sqrtTwoSq

/-- A globally nonnegative residual forces exactly the rate `sqrt 2`. -/
theorem real_rate_iff (r : ℝ) :
    (∀ a b c d : ℝ, 0 ≤ residual r a b c d) ↔ r = Real.sqrt 2 := by
  constructor
  · intro h
    have first : residual r 1 (-Real.sqrt 2) 0 0 = 2 * r - 2 * Real.sqrt 2 := by
      unfold residual derivative guard
      linear_combination (r / 2) * sqrtTwoSq
    have second : residual r 0 0 (-r) 1 = 2 - r ^ 2 := by
      unfold residual derivative guard
      ring
    have lower : Real.sqrt 2 ≤ r := by
      have bound := h 1 (-Real.sqrt 2) 0 0
      rw [first] at bound
      linarith only [bound]
    have upperSq : r ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      have bound := h 0 0 (-r) 1
      rw [second] at bound
      linarith only [bound, sqrtTwoSq]
    have sqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    exact le_antisymm ((sq_le_sq₀ (sqrt_nonneg.trans lower) sqrt_nonneg).mp upperSq) lower
  · rintro rfl a b c d
    rw [sqrtTwoResidual]
    positivity

/-- The obstruction is rational representation, since the unique real rate exists. -/
theorem no_rational_rate (r : ℚ) :
    ¬ (∀ a b c d : ℝ, 0 ≤ residual (r : ℝ) a b c d) := by
  intro h
  exact irrational_sqrt_two ⟨r, (real_rate_iff (r : ℝ)).mp h⟩

/-- Two opposite guards admit a strict derivative violation in a quadratic field. -/
theorem algebraic_violation :
    ∃ x y : ℝ, 0 ≤ x ^ 2 - 2 * y ^ 2 ∧ 0 ≤ 2 * y ^ 2 - x ^ 2 ∧ 0 < x * y := by
  refine ⟨Real.sqrt 2, 1, ?_, ?_, ?_⟩
  · norm_num [sqrtTwoSq]
  · norm_num [sqrtTwoSq]
  · simpa only [mul_one] using Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)

/-- The same two guards force a rational feasible point to be zero. -/
theorem rational_equality_only_zero {x y : ℚ} (h : x ^ 2 = 2 * y ^ 2) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · simpa [hy] using h
  have ratio_sq : (x / y) ^ 2 = 2 := by
    rw [div_pow, h]
    field_simp
  have ratioRealSq : ((x / y : ℚ) : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [sqrtTwoSq]
    exact_mod_cast ratio_sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ratioRealSq with hpos | hneg
  · exact (irrational_sqrt_two ⟨x / y, hpos⟩).elim
  · exact (irrational_sqrt_two ⟨-(x / y), by simp only [Rat.cast_neg, hneg, neg_neg]⟩).elim

theorem rational_guards_only_zero {x y : ℚ} (h₁ : 0 ≤ x ^ 2 - 2 * y ^ 2)
    (h₂ : 0 ≤ 2 * y ^ 2 - x ^ 2) : x = 0 ∧ y = 0 :=
  rational_equality_only_zero (le_antisymm (sub_nonneg.mp h₂) (sub_nonneg.mp h₁))

def guardForm : Form (Fin 4) :=
  !![-1, 0, 0, 0; 0, -1/2, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]

def derivativeForm : Form (Fin 4) :=
  !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -2]

theorem eval_guardForm (y : Fin 4 → ℝ) :
    eval guardForm y = guard (y 0) (y 1) (y 2) (y 3) := by
  norm_num [guardForm, guard, eval, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

theorem eval_derivativeForm (y : Fin 4 → ℝ) :
    eval derivativeForm y = derivative (y 0) (y 1) (y 2) (y 3) := by
  norm_num [derivativeForm, derivative, eval, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

def quarticTerms : List (Term (Fin 4) Unit) :=
  [.product 2 (.guard ()) (.guard ()),
   .square 2 (Matrix.diagonal ![1, -1/2, 0, 0]),
   .square 1 (Matrix.diagonal ![0, 0, 1, -2]),
   .linearSquareMul 2 ![0, 0, 1, 0] .derivative,
   .linearSquareMul 4 ![0, 0, 0, 1] .derivative,
   .linearSquareMul 4 ![1, 0, 0, 0] (.guard ()),
   .linearSquareMul 2 ![0, 1, 0, 0] (.guard ())]

/-- A rational degree-four witness proves the row despite the irrational rate. -/
theorem quartic_check : check derivativeForm (fun _ : Unit => guardForm) quarticTerms = true := by
  decide +kernel

theorem derivative_nonpos_of_guard (a b c d : ℝ) (h : 0 ≤ guard a b c d) :
    derivative a b c d ≤ 0 := by
  let y : Fin 4 → ℝ := ![a, b, c, d]
  have hy : 0 ≤ eval guardForm y := by
    simpa [y, eval_guardForm] using h
  have hp := eval_nonpos_of_check quartic_check y (fun _ => hy)
  simpa [y, eval_derivativeForm] using hp

/-- info: 'Max.QuadraticEnvelopeAlgebraicControls.no_rational_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_rational_rate

/-- info: 'Max.QuadraticEnvelopeAlgebraicControls.algebraic_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms algebraic_violation

/-- info: 'Max.QuadraticEnvelopeAlgebraicControls.rational_guards_only_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_guards_only_zero

/-- info: 'Max.QuadraticEnvelopeAlgebraicControls.derivative_nonpos_of_guard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derivative_nonpos_of_guard

end Max.QuadraticEnvelopeAlgebraicControls
