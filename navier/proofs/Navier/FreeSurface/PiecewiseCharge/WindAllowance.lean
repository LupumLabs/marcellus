import Navier.FreeSurface.PiecewiseCharge.WindEnvelope

/-! Allowance of the wind defect from its time moments.

The envelope asks for `sqrt C` times the time integral of each mode's defect
norm. A checking kernel bounds the mean square of the defect over the cell.
Cauchy-Schwarz in time and quadrature over modes connect the two; a response
within a spread of the reference adds a second term, a measured residual a
third, by the triangle inequality in the same norm. Square integrability is
all that is used. -/

namespace Navier.FreeSurface.PiecewiseCharge.WindAllowance

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open ModalCandidate EnergyHistory

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- Per-mode cost of a defect history in the envelope. -/
def defectCost (start D : ℝ) (C₀ : Fin 3 → ℝ) (n : Fin 3 → ℝ → PhaseVector) (m : Fin 3) : ℝ :=
  Real.sqrt (C₀ m)*∫ x in start..start+D,‖n m x‖

theorem defectCost_nonneg {start D : ℝ} (hD : 0≤D) (C₀ : Fin 3 → ℝ)
    (n : Fin 3 → ℝ → PhaseVector) (m : Fin 3) : 0≤defectCost start D C₀ n m :=
  mul_nonneg (Real.sqrt_nonneg _)
    (intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right hD)
      (fun _ => norm_nonneg _))

/-- Mean squares `M m` of square integrable defects bound the joint allowance. -/
theorem allowance_of_moments_memLp {start D : ℝ} (hD : 0≤D) (C₀ M : Fin 3 → ℝ)
    (hC : ∀ m,0≤C₀ m) (n : Fin 3 → ℝ → PhaseVector)
    (hn : ∀ m,MemLp (n m) 2 (timeMeasure start (start+D)))
    (moment : ∀ m,(∫ x in start..start+D,‖n m x‖^2)≤D*M m) :
    Real.sqrt (∑ m,defectCost start D C₀ n m^2)/Real.sqrt 2 ≤
      D*Real.sqrt ((∑ m,C₀ m*M m)/2) := by
  have order : start≤start+D := le_add_of_nonneg_right hD
  have mode (m : Fin 3) : defectCost start D C₀ n m^2≤D^2*(C₀ m*M m) := by
    have cauchy := integral_norm_square_bound (hn m) order
    rw [show start+D-start=D by ring] at cauchy
    have scaled : (∫ x in start..start+D,‖n m x‖)^2≤D*(D*M m) :=
      cauchy.trans (mul_le_mul_of_nonneg_left (moment m) hD)
    rw [defectCost,mul_pow,Real.sq_sqrt (hC m)]
    nlinarith [mul_le_mul_of_nonneg_left scaled (hC m)]
  have total : (∑ m,defectCost start D C₀ n m^2)≤D^2*∑ m,C₀ m*M m := by
    rw [mul_sum]
    exact sum_le_sum (fun m _ => mode m)
  have root := Real.sqrt_le_sqrt total
  rw [Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD] at root
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ)≤2),← mul_div_assoc]
  exact div_le_div_of_nonneg_right root (Real.sqrt_nonneg 2)

/-- Mean squares `M m` of the defects bound the joint allowance. -/
theorem allowance_of_moments {start D : ℝ} (hD : 0≤D) (C₀ M : Fin 3 → ℝ)
    (hC : ∀ m,0≤C₀ m) (n : Fin 3 → ℝ → PhaseVector) (continuousN : ∀ m,Continuous (n m))
    (moment : ∀ m,(∫ x in start..start+D,‖n m x‖^2)≤D*M m) :
    Real.sqrt (∑ m,defectCost start D C₀ n m^2)/Real.sqrt 2 ≤
      D*Real.sqrt ((∑ m,C₀ m*M m)/2) :=
  allowance_of_moments_memLp hD C₀ M hC n (fun m => continuous_time_memLp (continuousN m)) moment

/-- Triangle inequality of the joint allowance for square integrable defects. -/
theorem allowance_split_memLp {start D : ℝ} (hD : 0≤D) (C₀ : Fin 3 → ℝ)
    (first second : Fin 3 → ℝ → PhaseVector)
    (hFirst : ∀ m,MemLp (first m) 2 (timeMeasure start (start+D)))
    (hSecond : ∀ m,MemLp (second m) 2 (timeMeasure start (start+D))) :
    Real.sqrt (∑ m,defectCost start D C₀ (fun m x => first m x+second m x) m^2) ≤
      Real.sqrt (∑ m,defectCost start D C₀ first m^2)+
        Real.sqrt (∑ m,defectCost start D C₀ second m^2) := by
  have order : start≤start+D := le_add_of_nonneg_right hD
  have integrable {f : ℝ → PhaseVector} (hf : MemLp f 2 (timeMeasure start (start+D))) :
      IntervalIntegrable (fun x => ‖f x‖) volume start (start+D) :=
    intervalIntegrable_of_time (hf.norm.integrable one_le_two) ⟨le_rfl,order⟩ ⟨order,le_rfl⟩
  apply sharp_aggregation _ _ _ (defectCost_nonneg hD C₀ _) (defectCost_nonneg hD C₀ first)
    (defectCost_nonneg hD C₀ second)
  intro m
  have pointwise : (∫ x in start..start+D,‖first m x+second m x‖) ≤
      ∫ x in start..start+D,(‖first m x‖+‖second m x‖) :=
    intervalIntegral.integral_mono_on (μ := volume) order
    (integrable ((hFirst m).add (hSecond m)))
    ((integrable (hFirst m)).add (integrable (hSecond m)))
    (fun x _ => norm_add_le (first m x) (second m x))
  rw [intervalIntegral.integral_add (integrable (hFirst m)) (integrable (hSecond m))] at pointwise
  simp only [defectCost]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left pointwise (Real.sqrt_nonneg _)

/-- Triangle inequality of the joint allowance. -/
theorem allowance_split {start D : ℝ} (hD : 0≤D) (C₀ : Fin 3 → ℝ)
    (first second : Fin 3 → ℝ → PhaseVector)
    (continuousFirst : ∀ m,Continuous (first m)) (continuousSecond : ∀ m,Continuous (second m)) :
    Real.sqrt (∑ m,defectCost start D C₀ (fun m x => first m x+second m x) m^2) ≤
      Real.sqrt (∑ m,defectCost start D C₀ first m^2)+
        Real.sqrt (∑ m,defectCost start D C₀ second m^2) :=
  allowance_split_memLp hD C₀ first second (fun m => continuous_time_memLp (continuousFirst m))
    (fun m => continuous_time_memLp (continuousSecond m))

/-- A defect bounded pointwise by `spread` times a height has that mean square. -/
theorem spread_moment {start D spread : ℝ} (hD : 0≤D)
    (defect height : ℝ → PhaseVector) (continuousDefect : Continuous defect)
    (continuousHeight : Continuous height) (bound : ∀ x,‖defect x‖≤spread*‖height x‖) :
    (∫ x in start..start+D,‖defect x‖^2)≤spread^2*∫ x in start..start+D,‖height x‖^2 := by
  have order : start≤start+D := le_add_of_nonneg_right hD
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (μ := volume) order
    ((continuousDefect.norm.pow 2).intervalIntegrable start (start+D))
    ((continuous_const.mul (continuousHeight.norm.pow 2)).intervalIntegrable start (start+D))
  intro x _
  change ‖defect x‖^2≤spread^2*‖height x‖^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bound x) 2

/-- The three inequalities an allowance kernel checks: `X` above the reference
defect, `Y` above the spread defect, `Ba` above their sum. -/
theorem allowance_checked {start D : ℝ} (hD : 0≤D) (C₀ M₀ M₁ : Fin 3 → ℝ) (hC : ∀ m,0≤C₀ m)
    (reference spread : Fin 3 → ℝ → PhaseVector)
    (continuousReference : ∀ m,Continuous (reference m))
    (continuousSpread : ∀ m,Continuous (spread m))
    (momentReference : ∀ m,(∫ x in start..start+D,‖reference m x‖^2)≤D*M₀ m)
    (momentSpread : ∀ m,(∫ x in start..start+D,‖spread m x‖^2)≤D*M₁ m)
    (X Y Ba : ℝ) (hX : D*Real.sqrt ((∑ m,C₀ m*M₀ m)/2)≤X)
    (hY : D*Real.sqrt ((∑ m,C₀ m*M₁ m)/2)≤Y) (hBa : X+Y≤Ba) :
    Real.sqrt (∑ m,defectCost start D C₀ (fun m x => reference m x+spread m x) m^2)/
      Real.sqrt 2≤Ba := by
  have split := allowance_split (start := start) hD C₀ reference spread continuousReference
    continuousSpread
  have first := allowance_of_moments hD C₀ M₀ hC reference continuousReference momentReference
  have second := allowance_of_moments hD C₀ M₁ hC spread continuousSpread momentSpread
  have scaled := div_le_div_of_nonneg_right split (Real.sqrt_nonneg (2 : ℝ))
  rw [add_div] at scaled
  linarith

/-- The four inequalities an allowance kernel checks with a measured residual:
`X`, `Y`, `W` above the reference, spread and residual defects, `Ba` above
their sum. -/
theorem allowance_checked3 {start D : ℝ} (hD : 0≤D) (C₀ M₀ M₁ M₂ : Fin 3 → ℝ)
    (hC : ∀ m,0≤C₀ m) (reference spread residual : Fin 3 → ℝ → PhaseVector)
    (hReference : ∀ m,MemLp (reference m) 2 (timeMeasure start (start+D)))
    (hSpread : ∀ m,MemLp (spread m) 2 (timeMeasure start (start+D)))
    (hResidual : ∀ m,MemLp (residual m) 2 (timeMeasure start (start+D)))
    (momentReference : ∀ m,(∫ x in start..start+D,‖reference m x‖^2)≤D*M₀ m)
    (momentSpread : ∀ m,(∫ x in start..start+D,‖spread m x‖^2)≤D*M₁ m)
    (momentResidual : ∀ m,(∫ x in start..start+D,‖residual m x‖^2)≤D*M₂ m)
    (X Y W Ba : ℝ) (hX : D*Real.sqrt ((∑ m,C₀ m*M₀ m)/2)≤X)
    (hY : D*Real.sqrt ((∑ m,C₀ m*M₁ m)/2)≤Y) (hW : D*Real.sqrt ((∑ m,C₀ m*M₂ m)/2)≤W)
    (hBa : X+Y+W≤Ba) :
    Real.sqrt (∑ m,defectCost start D C₀
        (fun m x => reference m x+spread m x+residual m x) m^2)/Real.sqrt 2≤Ba := by
  have outer := allowance_split_memLp (start := start) hD C₀
    (fun m x => reference m x+spread m x) residual
    (fun m => (hReference m).add (hSpread m)) hResidual
  have inner := allowance_split_memLp (start := start) hD C₀ reference spread hReference hSpread
  have first := allowance_of_moments_memLp hD C₀ M₀ hC reference hReference momentReference
  have second := allowance_of_moments_memLp hD C₀ M₁ hC spread hSpread momentSpread
  have third := allowance_of_moments_memLp hD C₀ M₂ hC residual hResidual momentResidual
  have scaled := div_le_div_of_nonneg_right (outer.trans (add_le_add inner le_rfl))
    (Real.sqrt_nonneg (2 : ℝ))
  rw [add_div,add_div] at scaled
  linarith

end
end Navier.FreeSurface.PiecewiseCharge.WindAllowance
