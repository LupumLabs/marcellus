import Navier.FreeSurface.EvolutionBounds
import Navier.Semantics.FreeSurfaceCellCertificate
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Geometry and interpolation of two-phase cell data. The endpoints, forcing
increment and rounding error may be supplied independently of a producer.
The original namespace keeps the path lemmas available to source clients.
-/

namespace Navier.Semantics.FreeSurfaceSourceCell

open Set FreeSurfacePolynomial FreeSurfacePhysical FreeSurfaceCellCertificate

set_option autoImplicit false

noncomputable section

/-- Sharp joint geometry for two independent nearest-even coordinate errors. -/
theorem half_coordinates_norm (error : PhaseVector) (half : ∀ i, |error i| ≤ 1 / 2) :
    ‖error‖ ≤ Real.sqrt 2 / 2 := by
  have first := (sq_le_sq₀ (abs_nonneg (error 0)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (half 0)
  have second := (sq_le_sq₀ (abs_nonneg (error 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (half 1)
  rw [sq_abs] at first second
  have identity := Navier.FreeSurface.EvolutionBounds.norm_sq error
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [norm_nonneg error, Real.sqrt_nonneg 2]

/-- The joint bound is attained at the corner of the half-unit error box. -/
theorem half_coordinates_attained :
    ∃ error : PhaseVector, (∀ i, |error i| ≤ 1 / 2) ∧ ‖error‖ = Real.sqrt 2 / 2 := by
  let error : PhaseVector := WithLp.toLp 2 (fun _ => 1 / 2)
  refine ⟨error, fun i => ?_, ?_⟩
  · norm_num [error]
  · have identity := Navier.FreeSurface.EvolutionBounds.norm_sq error
    norm_num [error] at identity
    nlinarith [norm_nonneg error, Real.sqrt_nonneg 2,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

def affine (start : ℝ) (first last : PhaseVector) (t : ℝ) : PhaseVector :=
  first + ((t - start) / step) • (last - first)

theorem affine_start (start : ℝ) (first last : PhaseVector) : affine start first last start = first := by
  simp [affine]

theorem affine_end (start : ℝ) (first last : PhaseVector) :
    affine start first last (start + step) = last := by
  simp [affine, show step ≠ 0 by norm_num [step]]

theorem affine_deriv (start : ℝ) (first last : PhaseVector) (t : ℝ) :
    HasDerivAt (affine start first last) ((1 / step : ℝ) • (last - first)) t := by
  convert! ((((hasDerivAt_id t).sub_const start).div_const step).smul_const
    (last - first)).const_add first using 1

theorem affine_continuous (start : ℝ) (first last : PhaseVector) :
    Continuous (affine start first last) :=
  continuous_iff_continuousAt.mpr (fun t => (affine_deriv start first last t).continuousAt)

/-- Interpolating the load and height separately gives the same phase path
as interpolating their combined endpoint values. -/
theorem affine_sub_smul (start : ℝ) (f₀ f₁ h₀ h₁ : PhaseVector) (k t : ℝ) :
    affine start f₀ f₁ t - k • affine start h₀ h₁ t =
      affine start (f₀ - k • h₀) (f₁ - k • h₁) t := by
  simp only [affine]
  module

theorem affine_sub_smul_deriv (start : ℝ) (f₀ f₁ h₀ h₁ : PhaseVector) (k t : ℝ) :
    HasDerivAt (fun s => affine start f₀ f₁ s - k • affine start h₀ h₁ s)
      ((1 / step : ℝ) • ((f₁ - f₀) - k • (h₁ - h₀))) t := by
  simp_rw [affine_sub_smul]
  rw [show (f₁ - f₀) - k • (h₁ - h₀) = (f₁ - k • h₁) - (f₀ - k • h₀) by module]
  exact affine_deriv _ _ _ _

theorem affine_bound (start : ℝ) (first last : PhaseVector) {cap : ℝ}
    (firstBound : ‖first‖ ≤ cap) (lastBound : ‖last‖ ≤ cap)
    {t : ℝ} (inside : t ∈ Icc start (start + step)) :
    ‖affine start first last t‖ ≤ cap := by
  let theta := (t - start) / step
  have lo : 0 ≤ theta := div_nonneg (sub_nonneg.mpr inside.1) (by norm_num [step])
  have hi : theta ≤ 1 := by
    apply (div_le_one (by norm_num [step] : 0 < step)).2
    linarith [inside.2]
  have convex : affine start first last t = (1 - theta) • first + theta • last := by
    unfold affine theta
    module
  rw [convex]
  calc
    _ ≤ ‖(1 - theta) • first‖ + ‖theta • last‖ := norm_add_le _ _
    _ = (1 - theta) * ‖first‖ + theta * ‖last‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg lo]
    _ ≤ (1 - theta) * cap + theta * cap :=
      add_le_add (mul_le_mul_of_nonneg_left firstBound (sub_nonneg.mpr hi))
        (mul_le_mul_of_nonneg_left lastBound lo)
    _ = cap := by ring_nf

/-- The maximum over the closed cell is attained at one of its endpoints. -/
theorem affine_norm_max (start : ℝ) (first last : PhaseVector) :
    IsGreatest ((fun t => ‖affine start first last t‖) '' Icc start (start + step))
      (max ‖first‖ ‖last‖) := by
  have ordered : start ≤ start + step := le_add_of_nonneg_right (by norm_num [step])
  constructor
  · rcases le_total ‖first‖ ‖last‖ with h | h
    · exact ⟨start + step, right_mem_Icc.mpr ordered, by simp only [affine_end, max_eq_right h]⟩
    · exact ⟨start, left_mem_Icc.mpr ordered, by simp only [affine_start, max_eq_left h]⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact affine_bound start first last (le_max_left _ _) (le_max_right _ _) ht

/-- Separate the forcing, feedback and rounding contributions to the slope. -/
theorem phase_slope_decomposition (forceChange heightChange initial : PhaseVector) (k b : ℝ) :
    (1 / step : ℝ) • (forceChange - k • heightChange) =
      (1 / step : ℝ) • forceChange - (k * b) • initial -
        (k / step) • (heightChange - (step * b) • initial) := by
  norm_num [step]
  module

/-- Convert independent bounds on the three terms to the certificate's
velocity cap. The initial phase alone controls the feedback term. -/
theorem phase_slope_bound {p : Parameters} {words : Words}
    {forceChange initial error : PhaseVector}
    (box : InBox p) (betaPositive : 0 ≤ (beta words : ℝ))
    (slew : ‖forceChange‖ ≤ step * sourceSlewCap)
    (firstBound : ‖initial‖ ≤ amplitudeCap) (rounding : ‖error‖ ≤ roundingRadius) :
    ‖(1 / step : ℝ) • forceChange - (kappa p * (beta words : ℝ)) • initial -
      (kappa p / step) • error‖ ≤ velocityCap words := by
  let b : ℝ := beta words
  have kappas := kappa_bounds box
  have kappaPositive : 0 ≤ kappa p := by
    have lo := kappas.1
    norm_num [lower] at lo
    exact le_trans (by norm_num) lo
  have kappaUpper : kappa p ≤ kappaCap := kappas.2
  have stepPositive : 0 < step := by norm_num [step]
  have radiusBound := rounding.trans roundingRadius_le
  have forceBound : (1 / step : ℝ) * ‖forceChange‖ ≤ sourceSlewCap := by
    have h := mul_le_mul_of_nonneg_left slew (le_of_lt (one_div_pos.mpr stepPositive))
    simpa only [one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt stepPositive), one_mul] using h
  have secondBound : (kappa p * b) * ‖initial‖ ≤
      (kappaCap * b) * amplitudeCap := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right kappaUpper betaPositive) firstBound
      (norm_nonneg _) (mul_nonneg (by norm_num [kappaCap, upper]) betaPositive)
  have lastBound : (kappa p / step) * ‖error‖ ≤ kappaCap * roundingRadiusCap / step := by
    calc
      _ ≤ (kappaCap / step) * roundingRadiusCap :=
        mul_le_mul (div_le_div_of_nonneg_right kappaUpper (le_of_lt stepPositive))
          radiusBound (norm_nonneg _) (div_nonneg (by norm_num [kappaCap, upper]) (le_of_lt stepPositive))
      _ = _ := by ring_nf
  calc
    _ ≤ ‖(1 / step : ℝ) • forceChange‖ +
        ‖(kappa p * b) • initial‖ +
        ‖(kappa p / step) • error‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = (1 / step : ℝ) * ‖forceChange‖ +
        (kappa p * b) * ‖initial‖ +
        (kappa p / step) * ‖error‖ := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (one_div_pos.mpr stepPositive)),
        abs_of_nonneg (mul_nonneg kappaPositive betaPositive),
        abs_of_nonneg (div_nonneg kappaPositive (le_of_lt stepPositive))]
    _ ≤ sourceSlewCap + (kappaCap * b) * amplitudeCap + kappaCap * roundingRadiusCap / step :=
      add_le_add (add_le_add forceBound secondBound) lastBound
    _ = velocityCap words := rfl

end

end Navier.Semantics.FreeSurfaceSourceCell
