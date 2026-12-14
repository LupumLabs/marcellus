import Navier.HangingFaceFlux.SharpSubface
import Navier.HangingFaceFlux.Volume
import Navier.HangingFaceFluxSource.Link
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! A signed physical correction for the existing five-mean upper row. -/

open Aeneas Aeneas.Std Result InnerProductSpace MeasureTheory

namespace Navier.HangingFaceFluxSource

open Navier.HangingFaceFlux NavierHangingFaceFluxSource

noncomputable section

/-- Add a supplied signed defect for the original integrable sharp trace to the
physical range of the five-mean row. The native endpoints retain the denominator `8 * d`. -/
theorem upper_sharp_range_of_defect (words : FiveMeans (I64 × I64)) (means : FiveMeans ℝ)
    {d h κ defectLower defectUpper : ℝ} {fluxX : ℂ → ℝ}
    (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (enclosed : PressureBox d words means)
    (_traceIntegrable : IntervalIntegrable (fun y => fluxX ⟨0, y⟩) volume 0 h)
    (defect : defectLower ≤ upperSharpMean h fluxX - κ / h * (upperNumerator means / 8) ∧
      upperSharpMean h fluxX - κ / h * (upperNumerator means / 8) ≤ defectUpper) :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      κ / h * ((q.1.val : ℝ) / (8 * d)) + defectLower ≤ upperSharpMean h fluxX ∧
      upperSharpMean h fluxX ≤ κ / h * ((q.2.val : ℝ) / (8 * d)) + defectUpper ⦄ :=
  WP.spec_mono (upper_decoded_range d words means enclosed) fun _ bounds =>
    signed_defect_interval (div_pos hκ hh).le (decoded_interval hd bounds) defect

/-- Use the midpoint estimate when the radial lift minus the physical row has
the supplied volume representation. In the PDE this representation comes from
Fubini and integration by parts with the horizontal row primitive. The fluxes
and the defect weight use the unweighted volume metric. The supplier provides
weak orthogonality and the weighted constitutive mismatch and weight bounds. -/
theorem upper_sharp_range_of_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (words : FiveMeans (I64 × I64)) (means : FiveMeans ℝ)
    {d h κ r residualBound weightBound : ℝ} {fluxX : ℂ → ℝ}
    (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (hr : 0 < r)
    (enclosed : PressureBox d words means)
    (harmonic : ∀ y ∈ Set.Icc 0 h, HarmonicOnNhd fluxX (Metric.closedBall ⟨0, y⟩ r))
    (exactFlux conforming equilibrated weight : E)
    (represented : upperRadialMean h r (collarRadialDensity r) fluxX -
       κ / h * (upperNumerator means / 8) = ⟪weight, exactFlux⟫_ℝ)
    (orthogonal : ⟪exactFlux - conforming, exactFlux - equilibrated⟫_ℝ = 0)
    (residual : ‖equilibrated - conforming‖ / Real.sqrt κ ≤ residualBound)
    (weightNorm : ‖weight‖ ≤ weightBound) :
    let center := ⟪weight, fluxMidpoint conforming equilibrated⟫_ℝ
    let radius := (Real.sqrt κ * residualBound) / 2 * weightBound
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      κ / h * ((q.1.val : ℝ) / (8 * d)) + (center - radius) ≤ upperSharpMean h fluxX ∧
      upperSharpMean h fluxX ≤ κ / h * ((q.2.val : ℝ) / (8 * d)) + (center + radius) ⦄ := by
  have physicalResidual : ‖equilibrated - conforming‖ ≤ Real.sqrt κ * residualBound := by
    rw [mul_comm]
    exact (div_le_iff₀ (Real.sqrt_pos.2 hκ)).1 residual
  apply upper_sharp_range_of_defect words means hd hh hκ enclosed
    (upperSharpTrace_intervalIntegrable hh.le hr.le harmonic)
  rw [← upperRadialMean_eq_upperSharpMean hh hr (collarRadialDensity_normalized hr) harmonic,
    represented]
  exact fluxMidpoint_inner_interval exactFlux conforming equilibrated weight orthogonal
    physicalResidual weightNorm

/-- Correct the native upper row using the planar volume weight and physical
two-dimensional flux. The pressure determines both the true means and the sharp
flux. Weak orthogonality and the bounds on the weighted mismatch and defect
weight are supplied separately. -/
theorem upper_sharp_range_of_volume_midpoint (words : FiveMeans (I64 × I64))
    {U Ω : Set ℂ} {pressure : ℂ → ℝ} {d h κ r residualBound weightBound : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (hr : 0 < r)
    (enclosed : PressureBox d words (pressureMeans pressure h))
    (hU : IsOpen U) (rowNeighborhood : upperRowBox h ⊆ U)
    (smooth : ContDiffOn ℝ 1 pressure U) (containsSupport : upperDiskCollar h r ∪ upperRowBox h ⊆ Ω)
    (harmonic : HarmonicOnNhd pressure (upperDiskCollar h r))
    (fluxMem : MemLp (physicalFlux κ pressure) 2 (volume.restrict Ω))
    (conforming equilibrated : Lp ℂ 2 (volume.restrict Ω))
    (orthogonal : ⟪fluxMem.toLp _ - conforming, fluxMem.toLp _ - equilibrated⟫_ℝ = 0)
    (residual : ‖equilibrated - conforming‖ / Real.sqrt κ ≤ residualBound)
    (weightNorm : ‖upperDefectWeightLp Ω hh hr‖ ≤ weightBound) :
    let center := ⟪upperDefectWeightLp Ω hh hr, fluxMidpoint conforming equilibrated⟫_ℝ
    let radius := (Real.sqrt κ * residualBound) / 2 * weightBound
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      κ / h * ((q.1.val : ℝ) / (8 * d)) + (center - radius) ≤
        upperSharpMean h (horizontalFlux κ pressure) ∧
      upperSharpMean h (horizontalFlux κ pressure) ≤
        κ / h * ((q.2.val : ℝ) / (8 * d)) + (center + radius) ⦄ := by
  have harmonicFlux := horizontalFlux_harmonic_on_upperDisks (κ := κ) harmonic
  exact upper_sharp_range_of_midpoint words (pressureMeans pressure h) hd hh hκ hr enclosed
    harmonicFlux (fluxMem.toLp _) conforming equilibrated (upperDefectWeightLp Ω hh hr)
    (upperRadialMean_sub_upperRow_eq_inner hh hr hU rowNeighborhood smooth containsSupport
      (continuousOn_upperDiskCollar_of_harmonic harmonicFlux) fluxMem)
    orthogonal residual weightNorm

namespace SharpSubfaceRegression

/-- The reciprocal trace has an undefined integral at the lower endpoint.
The integrability premise excludes the default zero value. -/
theorem singular_trace_excluded :
    let fluxX : ℂ → ℝ := fun z => 1 / z.im
    ¬ IntervalIntegrable (fun y => fluxX ⟨0, y⟩) volume 0 1 ∧ upperSharpMean 1 fluxX = 0 := by
  have singular : ¬ IntervalIntegrable (fun y : ℝ => 1 / y) volume 0 1 := by
    simp [one_div]
  exact ⟨singular, by rw [upperSharpMean, intervalIntegral.integral_undef singular, zero_div]⟩

private def manufactured : Pressure where
  x := 55 / 64
  xy := 1 / 4
  xxx := 1
  xyy := -3

private def fluxX (z : ℂ) : ℝ := -deriv (fun x => manufactured.value x z.im) z.re

private theorem manufactured_trace_integrable :
    IntervalIntegrable (fun y => fluxX ⟨0, y⟩) volume 0 1 := by
  have trace : (fun y : ℝ => fluxX ⟨0, y⟩) = fun y => -(55 / 64 + 1 / 4 * y - 3 * y ^ 2) := by
    funext y
    rw [fluxX, (manufactured.hasDerivAt_x 0 y).deriv]
    norm_num [manufactured]
    ring
  rw [trace]
  exact Continuous.intervalIntegrable (by fun_prop) 0 1

private def words : FiveMeans (I64 × I64) :=
  ⟨((-1905)#i64, (-1903)#i64), (119#i64, 121#i64), (247#i64, 249#i64),
    (3431#i64, 3433#i64), (3815#i64, 3817#i64)⟩

private def means : FiveMeans ℝ := ⟨-119 / 64, 15 / 128, 31 / 128, 429 / 128, 477 / 128⟩

private theorem manufactured_means : trueSquareMeans manufactured 1 = means := by
  rw [trueSquareMeans_eq _ one_pos]
  unfold squareMeansAt onFiveSquares means
  congr 1 <;>
    norm_num [Pressure.boxMoment, manufactured, momentOne, momentTwo, momentThree]

private theorem enclosed : PressureBox 1024 words (trueSquareMeans manufactured 1) := by
  rw [manufactured_means]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals norm_num [words, means]

private theorem manufactured_sharp : upperSharpMean 1 fluxX = 1 / 64 := by
  have face : upperSharpMean 1 fluxX = manufactured.faceMean 1 0 1 := by
    simp [upperSharpMean, Pressure.faceMean, fluxX]
  rw [face, Pressure.faceMean_eq_normalMoment _ _ zero_lt_one]
  norm_num [Pressure.normalMoment, manufactured, momentOne, momentTwo]

private theorem exact_defect :
    upperSharpMean 1 fluxX - 1 / 1 * (upperNumerator (trueSquareMeans manufactured 1) / 8) = 2 := by
  rw [manufactured_sharp, manufactured_means]
  norm_num [upperNumerator, means]

private theorem native_endpoints :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper
      ⦃ q => q.1.val = -16276 ∧ q.2.val = -16236 ⦄ :=
  WP.spec_mono (upper_range_spec _ _ _ _ _) fun _ bounds =>
    ⟨bounds.1.trans (by decide), bounds.2.trans (by decide)⟩

/-- The actual non-singleton native row is entirely negative. Its exact signed
correction produces the strictly positive sharp-subface interval. -/
theorem manufactured_sign_reversal :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      (q.1.val : ℝ) / (8 * 1024) = -4069 / 2048 ∧
      (q.2.val : ℝ) / (8 * 1024) = -4059 / 2048 ∧ (q.2.val : ℝ) / (8 * 1024) < 0 ∧
      27 / 2048 ≤ upperSharpMean 1 fluxX ∧ upperSharpMean 1 fluxX ≤ 37 / 2048 ∧
      0 < upperSharpMean 1 fluxX ⦄ := by
  obtain ⟨q, returned, corrected⟩ := WP.spec_imp_exists
    (upper_sharp_range_of_defect words (trueSquareMeans manufactured 1) (by norm_num)
      zero_lt_one zero_lt_one enclosed manufactured_trace_integrable ⟨exact_defect.ge, exact_defect.le⟩)
  have endpoints := native_endpoints
  rw [returned, WP.spec_ok] at endpoints ⊢
  obtain ⟨lower, upper⟩ := endpoints
  have exactLower : (q.1.val : ℝ) / (8 * 1024) = -4069 / 2048 := by norm_num [lower]
  have exactUpper : (q.2.val : ℝ) / (8 * 1024) = -4059 / 2048 := by norm_num [upper]
  simp only [div_one, one_mul, exactLower, exactUpper] at corrected
  refine ⟨exactLower, exactUpper, by rw [exactUpper]; norm_num, ?_, ?_, ?_⟩
  · linarith only [corrected.1]
  · linarith only [corrected.2]
  · linarith only [corrected.1]


private def complexFluxX (z : ℂ) : ℂ :=
  -3 * z ^ 2 + (⟨0, 1 / 4⟩ : ℂ) * z - (⟨55 / 64, 0⟩ : ℂ)

private theorem fluxX_eq_realPart (z : ℂ) : fluxX z = (complexFluxX z).re := by
  rw [fluxX, (manufactured.hasDerivAt_x z.re z.im).deriv]
  norm_num [complexFluxX, manufactured, pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem fluxX_harmonic (z : ℂ) : HarmonicAt fluxX z := by
  have analytic : AnalyticAt ℂ complexFluxX z := by
    unfold complexFluxX
    have ident : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    exact ((analyticAt_const.mul (ident.pow 2)).add (analyticAt_const.mul ident)).sub analyticAt_const
  simpa only [← fluxX_eq_realPart] using analytic.harmonicAt_re

/-- An abstract scalar Hilbert witness checks the physical scaling of the cubic's midpoint
correction when the conductivity is four. -/
theorem manufactured_midpoint_conductivity_four :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper ⦃ q =>
      4 * ((q.1.val : ℝ) / (8 * 1024)) + 8 ≤ upperSharpMean 1 (fun z => 4 * fluxX z) ∧
      upperSharpMean 1 (fun z => 4 * fluxX z) ≤ 4 * ((q.2.val : ℝ) / (8 * 1024)) + 10 ⦄ := by
  let scaled := fun z => (4 : ℝ) * fluxX z
  have base : (∫ y in (0 : ℝ)..1, fluxX ⟨0, y⟩) = 1 / 64 := by
    simpa only [upperSharpMean, div_one] using manufactured_sharp
  have sharp : upperSharpMean 1 scaled = 1 / 16 := by
    unfold upperSharpMean scaled
    rw [intervalIntegral.integral_const_mul, base]
    norm_num
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have harmonic : ∀ y ∈ Set.Icc 0 1, HarmonicOnNhd scaled (Metric.closedBall ⟨0, y⟩ (1 / 2)) := by
    intro y _ z _
    change HarmonicAt ((4 : ℝ) • fluxX) z
    exact HarmonicAt.const_smul (fluxX_harmonic z)
  have represented : upperRadialMean 1 (1 / 2) (collarRadialDensity (1 / 2)) scaled -
      4 / 1 * (upperNumerator (trueSquareMeans manufactured 1) / 8) = ⟪(1 : ℝ), (8 : ℝ)⟫_ℝ := by
    rw [upperRadialMean_eq_upperSharpMean zero_lt_one hr (collarRadialDensity_normalized hr) harmonic,
      sharp, manufactured_means]
    norm_num [upperNumerator, means, Real.inner_apply]
  have sqrtFour : Real.sqrt 4 = 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  have estimated := upper_sharp_range_of_midpoint words (trueSquareMeans manufactured 1)
    (residualBound := 1) (weightBound := 1) (by norm_num) zero_lt_one (by norm_num) hr
    enclosed harmonic (8 : ℝ) 8 10 1 represented (by norm_num [Real.inner_apply])
    (by norm_num [sqrtFour, Real.norm_eq_abs]) (by norm_num)
  norm_num [scaled, sqrtFour, fluxMidpoint, Real.inner_apply, smul_eq_mul] at estimated ⊢
  exact estimated

end SharpSubfaceRegression

end

end Navier.HangingFaceFluxSource
