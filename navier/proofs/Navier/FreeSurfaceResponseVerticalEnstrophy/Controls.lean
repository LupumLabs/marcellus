import Navier.FreeSurfaceResponseVerticalEnstrophy.Captured

/-! What the total transverse kinetic energy can determine on the three modes. -/

namespace Navier.FreeSurfaceResponseVerticalEnstrophy

open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem waveSquare_catalogue (p : Parameters) (mode : Fin 3) :
    p.waveSquare (responseBand.frequency mode) = p.fundamental ^ 2 * (![1, 4, 5] : Fin 3 → ℝ) mode := by
  simp only [Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, catalogue_words]
  fin_cases mode <;> norm_num

theorem phaseSquareIntegral_nonnegative (b : ℝ → PhaseVector) : 0 ≤ phaseSquareIntegral b :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

theorem modeTransverseKinetic_nonnegative (p : Parameters) (mode : Fin 3) (b : ℝ → PhaseVector) :
    0 ≤ modeTransverseKinetic p mode b := by
  have density := p.physical.2.density
  have depth := p.physical.2.depth
  have wave := (waveSquare_pos (responseBand.frequency mode)).le
  have integral := phaseSquareIntegral_nonnegative b
  unfold modeTransverseKinetic Parameters.waveSquare
  positivity

/-- The extremal wave weights give bounds from the total transverse kinetic energy. -/
theorem kinetic_only_bounds (p : Parameters) (w b : Profiles) (continuous : ∀ mode, Continuous (b mode)) :
    p.fundamental ^ 2 * transverseKinetic p b / p.physical.1.density ≤ verticalEnstrophy p w b ∧
      verticalEnstrophy p w b ≤ 5 * p.fundamental ^ 2 * transverseKinetic p b / p.physical.1.density := by
  rw [transverseKinetic_sum p b continuous, verticalEnstrophy_eq_weighted_sum p w b continuous]
  have weights (mode : Fin 3) :
      p.fundamental ^ 2 ≤ p.waveSquare (responseBand.frequency mode) ∧
        p.waveSquare (responseBand.frequency mode) ≤ 5 * p.fundamental ^ 2 := by
    rw [waveSquare_catalogue]
    fin_cases mode <;> constructor <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;>
      nlinarith [sq_nonneg p.fundamental]
  constructor <;> rw [Finset.mul_sum, Finset.sum_div] <;> apply Finset.sum_le_sum
  all_goals intro mode _
  all_goals apply div_le_div_of_nonneg_right _ p.physical.2.density.le
  · exact mul_le_mul_of_nonneg_right (weights mode).1 (modeTransverseKinetic_nonnegative _ _ _)
  · exact mul_le_mul_of_nonneg_right (weights mode).2 (modeTransverseKinetic_nonnegative _ _ _)

/-- Populate the cosine phase with the first actual transverse basis shape. -/
def leadingTransverseProfile (a : Fin 3 → ℝ) : Profiles :=
  fun mode r => WithLp.toLp 2 ![a mode * (transversePotential 0).profile.slope r, 0]

private theorem leading_shape (r : ℝ) : (transversePotential 0).profile.slope r = r := by
  change (realPolynomial (transversePotential 0).polynomial).derivative.eval r = r
  rw [realPolynomial, Polynomial.derivative_map, first_shapes.2.2]
  simp

private theorem leading_continuous (a : Fin 3 → ℝ) (mode : Fin 3) :
    Continuous (leadingTransverseProfile a mode) := by
  unfold leadingTransverseProfile
  simp only [leading_shape]
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro phase
  fin_cases phase <;> simp <;> fun_prop

private theorem leading_integral (a : Fin 3 → ℝ) (mode : Fin 3) :
    phaseSquareIntegral (leadingTransverseProfile a mode) = (a mode) ^ 2 / 3 := by
  unfold phaseSquareIntegral leadingTransverseProfile
  simp only [leading_shape, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0),
    add_zero, mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Equal total transverse kinetic energies can have unequal vertical enstrophy,
even when each profile uses the same two horizontal modes and the same depth shape. -/
theorem mixed_mode_ambiguity (p : Parameters) :
    let a := leadingTransverseProfile ![2, 2, 0]
    let b := leadingTransverseProfile ![4, 1, 0]
    transverseKinetic p a = p.physical.1.density * p.physical.1.depth * p.fundamental ^ 2 * 20 / 6 ∧
    transverseKinetic p a = transverseKinetic p b ∧
    verticalEnstrophy p 0 a = p.physical.1.depth * p.fundamental ^ 4 * 68 / 6 ∧
    verticalEnstrophy p 0 b = p.physical.1.depth * p.fundamental ^ 4 * 32 / 6 ∧
    verticalEnstrophy p 0 b < verticalEnstrophy p 0 a := by
  dsimp only
  simp only [transverseKinetic_sum _ _ (leading_continuous _), verticalEnstrophy_sum _ _ _ (leading_continuous _),
    modeTransverseKinetic, modeVerticalEnstrophy, leading_integral, waveSquare_catalogue, Fin.sum_univ_three]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have depth := p.physical.2.depth
  have fundamental := p.fundamental_pos
  have positive : 0 < p.physical.1.depth * p.fundamental ^ 4 := by positivity
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  nlinarith

end
end Navier.FreeSurfaceResponseVerticalEnstrophy
