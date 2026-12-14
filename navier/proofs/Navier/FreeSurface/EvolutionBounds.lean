import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Joint two-phase estimates in raw Q44 units. -/

namespace Navier.FreeSurface.EvolutionBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

abbrev Vector := EuclideanSpace ℝ (Fin 2)

theorem norm_sq (value : Vector) : ‖value‖ ^ 2 = value 0 ^ 2 + value 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem rounding_norm (error : Vector) (half : ∀ index, |error index| ≤ 1 / 2) :
    ‖error‖ ≤ 1 := by
  have first := (sq_le_sq₀ (abs_nonneg (error 0)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (half 0)
  have second := (sq_le_sq₀ (abs_nonneg (error 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (half 1)
  rw [sq_abs] at first second
  have identity := norm_sq error
  have nonnegative := norm_nonneg error
  nlinarith

theorem rounding_component (before after numerator : ℤ) (beta denominator : ℕ)
    (positive : 0 < denominator)
    (half : 2 * ((after - before) * (denominator * 2 ^ 53 : ℕ) - numerator * beta).natAbs ≤
      denominator * 2 ^ 53) :
    |(after : ℝ) - before - (numerator : ℝ) * beta / ((denominator : ℝ) * 2 ^ 53)| ≤ 1 / 2 := by
  have denominatorPositive : (0 : ℝ) < denominator := by exact_mod_cast positive
  have scaledPositive : (0 : ℝ) < (denominator : ℝ) * 2 ^ 53 := by positivity
  have nonzero : (denominator : ℝ) ≠ 0 := ne_of_gt denominatorPositive
  have absolute :
      (((after - before) * (denominator * 2 ^ 53 : ℕ) - numerator * beta).natAbs : ℝ) =
        |((after : ℝ) - before) * ((denominator : ℝ) * 2 ^ 53) - (numerator : ℝ) * beta| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast
    norm_num
  have realHalf : 2 *
      |((after : ℝ) - before) * ((denominator : ℝ) * 2 ^ 53) - (numerator : ℝ) * beta| ≤
        (denominator : ℝ) * 2 ^ 53 := by
    rw [← absolute]
    exact_mod_cast half
  have identity :
      ((after : ℝ) - before - (numerator : ℝ) * beta / ((denominator : ℝ) * 2 ^ 53)) *
          ((denominator : ℝ) * 2 ^ 53) =
        ((after : ℝ) - before) * ((denominator : ℝ) * 2 ^ 53) - (numerator : ℝ) * beta := by
    field_simp
  have absoluteIdentity := congrArg abs identity
  rw [abs_mul, abs_of_pos scaledPositive] at absoluteIdentity
  apply (mul_le_mul_iff_right₀ scaledPositive).mp
  norm_num at realHalf absoluteIdentity ⊢
  nlinarith only [realHalf, absoluteIdentity]

theorem step_ball (q change error : Vector) (coefficient kappa : ℝ)
    (qBound : ‖q‖ ≤ 5 * 2 ^ 32) (changeBound : ‖change‖ ≤ 2 ^ 27)
    (errorBound : ‖error‖ ≤ 1) (lower : 7 / 1000 ≤ coefficient)
    (upper : coefficient ≤ 8 / 1000) (kappaNonnegative : 0 ≤ kappa) (kappaBound : kappa ≤ 3) :
    ‖(1 - coefficient) • q + change - kappa • error‖ ≤ 5 * 2 ^ 32 := by
  have coefficientNonnegative : 0 ≤ 1 - coefficient := by linarith
  calc
    _ ≤ ‖(1 - coefficient) • q + change‖ + ‖kappa • error‖ := norm_sub_le _ _
    _ ≤ ‖(1 - coefficient) • q‖ + ‖change‖ + ‖kappa • error‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = (1 - coefficient) * ‖q‖ + ‖change‖ + kappa * ‖error‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg coefficientNonnegative, abs_of_nonneg kappaNonnegative]
    _ ≤ (1 - coefficient) * (5 * 2 ^ 32) + 2 ^ 27 + kappa := by
      have first := mul_le_mul_of_nonneg_left qBound coefficientNonnegative
      have last := mul_le_mul_of_nonneg_left errorBound kappaNonnegative
      nlinarith
    _ ≤ _ := by norm_num at lower upper ⊢; nlinarith

def scaled (numerator : Fin 2 → ℤ) (denominator : ℕ) : Vector :=
  WithLp.toLp 2 (fun index => (numerator index : ℝ) / denominator)

theorem integer_ball (values : Fin 2 → ℤ) (bound : ℕ) :
    values 0 ^ 2 + values 1 ^ 2 ≤ (bound : ℤ) ^ 2 ↔
      ‖scaled values 1‖ ≤ bound := by
  have identity : ‖scaled values 1‖ ^ 2 = (values 0 : ℝ) ^ 2 + (values 1 : ℝ) ^ 2 := by
    rw [norm_sq]
    simp only [scaled, WithLp.ofLp_toLp, Nat.cast_one, div_one]
  constructor
  · intro bounded
    have realBound : (values 0 : ℝ) ^ 2 + (values 1 : ℝ) ^ 2 ≤ (bound : ℝ) ^ 2 := by
      exact_mod_cast bounded
    exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg bound)).mp (by rw [identity]; exact realBound)
  · intro bounded
    have squared := (sq_le_sq₀ (norm_nonneg (scaled values 1)) (Nat.cast_nonneg bound)).2 bounded
    rw [identity] at squared
    exact_mod_cast squared

theorem scaled_ball (numerator : Fin 2 → ℤ) (denominator : ℕ)
    (positive : 0 < denominator) :
    (numerator 0 ^ 2 + numerator 1 ^ 2) * 2 ^ 24 ≤ ((denominator : ℤ) * 2 ^ 44) ^ 2 * 25 ↔
      ‖scaled numerator denominator‖ ≤ 5 * 2 ^ 32 := by
  have denominatorPositive : (0 : ℝ) < denominator := by exact_mod_cast positive
  have denominatorNonzero : (denominator : ℝ) ≠ 0 := ne_of_gt denominatorPositive
  have normIdentity : ‖scaled numerator denominator‖ ^ 2 * (denominator : ℝ) ^ 2 =
      (numerator 0 : ℝ) ^ 2 + (numerator 1 : ℝ) ^ 2 := by
    rw [norm_sq]
    change (((numerator 0 : ℝ) / denominator) ^ 2 +
      ((numerator 1 : ℝ) / denominator) ^ 2) * (denominator : ℝ) ^ 2 = _
    field_simp
  have squarePositive : (0 : ℝ) < (denominator : ℝ) ^ 2 := sq_pos_of_pos denominatorPositive
  constructor
  · intro ball
    have realBall : ((numerator 0 : ℝ) ^ 2 + (numerator 1 : ℝ) ^ 2) * 2 ^ 24 ≤
        ((denominator : ℝ) * 2 ^ 44) ^ 2 * 25 := by exact_mod_cast ball
    have squared : ‖scaled numerator denominator‖ ^ 2 ≤ (5 * 2 ^ 32 : ℝ) ^ 2 := by
      apply (mul_le_mul_iff_left₀ squarePositive).mp
      nlinarith only [realBall, normIdentity]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp squared
  · intro bound
    have squared := (sq_le_sq₀ (norm_nonneg (scaled numerator denominator))
      (by norm_num : (0 : ℝ) ≤ 5 * 2 ^ 32)).2 bound
    have multiplied := mul_le_mul_of_nonneg_right squared (le_of_lt squarePositive)
    have realBall : ((numerator 0 : ℝ) ^ 2 + (numerator 1 : ℝ) ^ 2) * 2 ^ 24 ≤
        ((denominator : ℝ) * 2 ^ 44) ^ 2 * 25 := by nlinarith only [multiplied, normIdentity]
    exact_mod_cast realBall

theorem coefficient_bounds (kappa beta : ℝ)
    (lower : ((199 : ℝ) / 200) ^ 2 + 199 / 200 ≤ kappa)
    (upper : kappa ≤ ((201 : ℝ) / 200) ^ 2 + 201 / 200)
    (betaLower : 33831096821131 ≤ beta) (betaUpper : beta ≤ 33858860199658) :
    7 / 1000 ≤ kappa * beta / 2 ^ 53 ∧ kappa * beta / 2 ^ 53 ≤ 8 / 1000 := by
  have kappaPositive : 0 ≤ kappa := by nlinarith only [lower]
  have betaPositive : 0 ≤ beta := by linarith
  have productLower := mul_le_mul lower betaLower (by norm_num : (0 : ℝ) ≤ 33831096821131)
    kappaPositive
  have productUpper := mul_le_mul upper betaUpper betaPositive
    (by norm_num : (0 : ℝ) ≤ ((201 : ℝ) / 200) ^ 2 + 201 / 200)
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 53)).mpr
    norm_num at productLower ⊢
    linarith
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 53)).mpr
    norm_num at productUpper ⊢
    linarith

theorem height_components (force eta q : Vector) (kappa : ℝ)
    (relation : q = force - kappa • eta) (lower : 3 / 2 ≤ kappa)
    (amplitude : ‖force‖ ≤ 23 * 2 ^ 31) (ball : ‖q‖ ≤ 5 * 2 ^ 32) :
    ∀ index, |eta index| ≤ 2 ^ 36 := by
  intro index
  have forceComponent : |force index| ≤ 23 * 2 ^ 31 :=
    (show |force index| ≤ ‖force‖ from PiLp.norm_apply_le force index).trans amplitude
  have qComponent : |q index| ≤ 5 * 2 ^ 32 :=
    (show |q index| ≤ ‖q‖ from PiLp.norm_apply_le q index).trans ball
  have component := congrArg (fun value : Vector => value index) relation
  change q index = force index - kappa * eta index at component
  have absolute : |kappa * eta index| = |force index - q index| := by
    congr 1
    linarith
  have kappaPositive : 0 ≤ kappa := by linarith
  have size : kappa * |eta index| ≤ 23 * 2 ^ 31 + 5 * 2 ^ 32 := by
    calc
      _ = |kappa * eta index| := by rw [abs_mul, abs_of_nonneg kappaPositive]
      _ = |force index - q index| := absolute
      _ ≤ |force index| + |q index| := abs_sub _ _
      _ ≤ _ := add_le_add forceComponent qComponent
  have lowerSize := mul_le_mul_of_nonneg_right lower (abs_nonneg (eta index))
  norm_num at size ⊢
  linarith

end

end Navier.FreeSurface.EvolutionBounds
