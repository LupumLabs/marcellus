import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.Module
import Navier.HangingFaceFlux.Analytic

/-! The harmonic mean-value step and the Hilbert estimate for the signed flux defect.
The PDE application supplies weak orthogonality and an inner-product representation
of the radial lift minus the physical row. -/

namespace Navier.HangingFaceFlux

open InnerProductSpace MeasureTheory Real

noncomputable section

/-- The average of the horizontal physical flux on the original upper subface. -/
def upperSharpMean (h : ℝ) (fluxX : ℂ → ℝ) : ℝ :=
  (∫ y in 0..h, fluxX ⟨0, y⟩) / h

/-- A harmonic collar supplies an integrable horizontal trace on the closed upper segment. -/
theorem upperSharpTrace_intervalIntegrable {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r)
    {fluxX : ℂ → ℝ}
    (harmonic : ∀ y ∈ Set.Icc 0 h, HarmonicOnNhd fluxX (Metric.closedBall ⟨0, y⟩ r)) :
    IntervalIntegrable (fun y => fluxX ⟨0, y⟩) volume 0 h := by
  have segment : Continuous (fun y : ℝ => (⟨0, y⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  apply ContinuousOn.intervalIntegrable_of_Icc hh
  intro y hy
  have atCenter : HarmonicAt fluxX (⟨0, y⟩ : ℂ) :=
    harmonic y hy _ (Metric.mem_closedBall_self hr)
  exact (atCenter.1.continuousAt.comp segment.continuousAt).continuousWithinAt

/-- Mix circular averages over the original upper subface using a radial density
with respect to radius. For an area kernel the density incorporates the polar Jacobian. -/
def upperRadialMean (h r : ℝ) (density : ℝ → ℝ) (fluxX : ℂ → ℝ) : ℝ :=
  (∫ y in 0..h, ∫ s in 0..r, density s * circleAverage fluxX ⟨0, y⟩ s) / h

/-- The radial density on `[0,r]` of the report's polynomial disk kernel. -/
def collarRadialDensity (r s : ℝ) : ℝ := 6 / r ^ 2 * s * (1 - s ^ 2 / r ^ 2) ^ 2

theorem collarRadialDensity_normalized {r : ℝ} (hr : 0 < r) :
    (∫ s in 0..r, collarRadialDensity r s) = 1 := by
  have radialPolynomial (s : ℝ) : collarRadialDensity r s =
      6 / r ^ 2 * s - 12 / r ^ 4 * s ^ 3 + 6 / r ^ 6 * s ^ 5 := by
    unfold collarRadialDensity
    field_simp [hr.ne']
    ring
  simp only [radialPolynomial]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  norm_num
  field_simp [hr.ne']
  ring

/-- The physical flux in the positive horizontal direction from a classical pressure. -/
def horizontalFlux (κ : ℝ) (pressure : ℂ → ℝ) (z : ℂ) : ℝ :=
  -κ * fderiv ℝ pressure z 1

/-- A harmonic pressure has a harmonic horizontal flux for constant `κ`. -/
theorem horizontalFlux_harmonic (κ : ℝ) {pressure : ℂ → ℝ} {domain : Set ℂ}
    (harmonic : HarmonicOnNhd pressure domain) :
    HarmonicOnNhd (horizontalFlux κ pressure) domain := by
  intro z hz
  have horizontal := (HarmonicAt.analyticAt_complex_partial (harmonic z hz)).harmonicAt_re
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero] at horizontal
  change HarmonicAt (-κ • fun w => fderiv ℝ pressure w 1) z
  exact HarmonicAt.const_smul horizontal

/-- Harmonicity in a neighborhood of each closed disk, including the two endpoint
disks, makes the normalized radial mixture exact for the given horizontal flux. -/
theorem upperRadialMean_eq_upperSharpMean {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {density : ℝ → ℝ} (normalized : (∫ s in 0..r, density s) = 1) {fluxX : ℂ → ℝ}
    (harmonic : ∀ y ∈ Set.Icc 0 h, HarmonicOnNhd fluxX (Metric.closedBall ⟨0, y⟩ r)) :
    upperRadialMean h r density fluxX = upperSharpMean h fluxX := by
  unfold upperRadialMean upperSharpMean
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hh.le] at hy
  have circle (s : ℝ) (hs : s ∈ Set.uIcc 0 r) : circleAverage fluxX ⟨0, y⟩ s = fluxX ⟨0, y⟩ := by
    rw [Set.uIcc_of_le hr.le] at hs
    apply HarmonicOnNhd.circleAverage_eq
    rw [abs_of_nonneg hs.1]
    exact (harmonic y hy).mono (Metric.closedBall_subset_closedBall hs.2)
  calc
    (∫ s in 0..r, density s * circleAverage fluxX ⟨0, y⟩ s) =
        ∫ s in 0..r, density s * fluxX ⟨0, y⟩ :=
      intervalIntegral.integral_congr fun s hs => by rw [circle s hs]
    _ = fluxX ⟨0, y⟩ := by
      simp only [intervalIntegral.integral_mul_const, normalized, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mean of the constitutive flux of the conforming potential and the equilibrated flux. -/
def fluxMidpoint (conforming equilibrated : E) : E :=
  (1 / 2 : ℝ) • (conforming + equilibrated)

/-- Orthogonality of the two errors gives precisely one half of the constitutive
mismatch norm. In the PDE application the supplier proves this orthogonality
using exact Dirichlet trace and exact weak equilibrium. -/
theorem fluxMidpoint_error_norm (exactFlux conforming equilibrated : E)
    (orthogonal : ⟪exactFlux - conforming, exactFlux - equilibrated⟫_ℝ = 0) :
    ‖exactFlux - fluxMidpoint conforming equilibrated‖ = ‖equilibrated - conforming‖ / 2 := by
  have midpointError : exactFlux - fluxMidpoint conforming equilibrated =
      (1 / 2 : ℝ) • ((exactFlux - conforming) + (exactFlux - equilibrated)) := by
    unfold fluxMidpoint
    module
  have residual : equilibrated - conforming =
      (exactFlux - conforming) - (exactFlux - equilibrated) := by abel
  have squares : ‖(exactFlux - conforming) + (exactFlux - equilibrated)‖ ^ 2 =
      ‖(exactFlux - conforming) - (exactFlux - equilibrated)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real (exactFlux - conforming) (exactFlux - equilibrated),
      orthogonal, mul_zero, add_zero, sub_zero]
  have normEq : ‖(exactFlux - conforming) + (exactFlux - equilibrated)‖ =
      ‖(exactFlux - conforming) - (exactFlux - equilibrated)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp squares
  rw [midpointError, residual, norm_smul, Real.norm_of_nonneg (by norm_num), normEq]
  ring

/-- Bound a supplied volume functional in a real inner-product space. For the
constant-coefficient PDE, use unweighted fluxes and put `√κ * Eₚ` in
`residualBound` when `Eₚ` bounds the weighted mismatch norm. -/
theorem fluxMidpoint_inner_interval (exactFlux conforming equilibrated weight : E)
    {residualBound weightBound : ℝ}
    (orthogonal : ⟪exactFlux - conforming, exactFlux - equilibrated⟫_ℝ = 0)
    (residual : ‖equilibrated - conforming‖ ≤ residualBound) (weightNorm : ‖weight‖ ≤ weightBound) :
    let center := ⟪weight, fluxMidpoint conforming equilibrated⟫_ℝ
    let radius := residualBound / 2 * weightBound
    center - radius ≤ ⟪weight, exactFlux⟫_ℝ ∧ ⟪weight, exactFlux⟫_ℝ ≤ center + radius := by
  dsimp
  have error : |⟪weight, exactFlux⟫_ℝ - ⟪weight, fluxMidpoint conforming equilibrated⟫_ℝ| ≤
      residualBound / 2 * weightBound := by
    rw [← inner_sub_right]
    calc
      _ ≤ ‖weight‖ * ‖exactFlux - fluxMidpoint conforming equilibrated‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ weightBound * (residualBound / 2) := by
        rw [fluxMidpoint_error_norm exactFlux conforming equilibrated orthogonal]
        exact mul_le_mul weightNorm (div_le_div_of_nonneg_right residual (by norm_num))
          (by positivity) ((norm_nonneg _).trans weightNorm)
      _ = residualBound / 2 * weightBound := mul_comm _ _
  obtain ⟨lower, upper⟩ := abs_le.mp error
  constructor <;> linarith only [lower, upper]

/-- Add a signed physical defect interval to a normalized row interval after
scaling the row by the positive physical factor. -/
theorem signed_defect_interval {scale lower upper row target defectLower defectUpper : ℝ}
    (scaleNonneg : 0 ≤ scale) (rowBounds : lower ≤ row ∧ row ≤ upper)
    (defectBounds : defectLower ≤ target - scale * row ∧ target - scale * row ≤ defectUpper) :
    scale * lower + defectLower ≤ target ∧ target ≤ scale * upper + defectUpper := by
  obtain ⟨rowLower, rowUpper⟩ := rowBounds
  obtain ⟨defectLowerBound, defectUpperBound⟩ := defectBounds
  constructor
  · linarith only [mul_le_mul_of_nonneg_left rowLower scaleNonneg, defectLowerBound]
  · linarith only [mul_le_mul_of_nonneg_left rowUpper scaleNonneg, defectUpperBound]

end

end Navier.HangingFaceFlux
