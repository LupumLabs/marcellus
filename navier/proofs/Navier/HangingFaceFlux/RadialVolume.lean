import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Navier.HangingFaceFlux.SharpSubface

/-! The Lebesgue volume weight obtained by averaging the polynomial disk kernel on
the original upper segment. Polar coordinates account for the radial density,
and Fubini moves the segment average onto the weight. -/

namespace Navier.HangingFaceFlux

open InnerProductSpace MeasureTheory Metric Real Set
open scoped ENNReal

noncomputable section

/-- The polynomial area kernel of the disk of radius `r`, centered at zero. -/
def collarDiskKernel (r : ℝ) (z : ℂ) : ℝ :=
  3 / (π * r ^ 2) * max 0 (1 - ‖z‖ ^ 2 / r ^ 2) ^ 2

/-- The area weight lifted from the original upper subface. -/
def upperDiskWeight (h r : ℝ) (z : ℂ) : ℝ :=
  (∫ y in 0..h, collarDiskKernel r (z - ⟨0, y⟩)) / h

/-- The union of the closed disks centered on the closed upper subface. -/
def upperDiskCollar (h r : ℝ) : Set ℂ :=
  {z | ∃ y ∈ Icc 0 h, z ∈ closedBall ⟨0, y⟩ r}

private theorem continuous_center : Continuous (fun y : ℝ => (⟨0, y⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

theorem isCompact_upperDiskCollar (h r : ℝ) : IsCompact (upperDiskCollar h r) := by
  let translate : ℝ × ℂ → ℂ := fun p => ⟨0, p.1⟩ + p.2
  have hc : Continuous translate := (continuous_center.comp continuous_fst).add continuous_snd
  have hImage : upperDiskCollar h r =
      translate '' (Icc 0 h ×ˢ closedBall (0 : ℂ) r) := by
    ext z
    constructor
    · rintro ⟨y, hy, hz⟩
      refine ⟨(y, z - ⟨0, y⟩), ⟨hy, ?_⟩, ?_⟩
      · simpa only [mem_closedBall, Complex.dist_eq, sub_zero] using hz
      · simp [translate]
    · rintro ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      simpa only [translate, mem_closedBall, Complex.dist_eq, add_sub_cancel_left,
        sub_zero] using hw
  rw [hImage]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hc

@[fun_prop]
theorem continuous_collarDiskKernel (r : ℝ) : Continuous (collarDiskKernel r) := by
  unfold collarDiskKernel
  fun_prop

theorem collarDiskKernel_eq_zero_of_le_norm {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r ≤ ‖z‖) : collarDiskKernel r z = 0 := by
  have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr.le hz 2
  have hmax : 1 - ‖z‖ ^ 2 / r ^ 2 ≤ 0 := by
    have hdiv : 1 ≤ ‖z‖ ^ 2 / r ^ 2 :=
      (le_div_iff₀ (pow_pos hr 2)).mpr (by simpa only [one_mul] using hsq)
    exact sub_nonpos.mpr hdiv
  simp [collarDiskKernel, max_eq_left hmax]

private theorem collarDiskKernel_eq_zero_of_notMem_closedBall {r : ℝ} (hr : 0 < r)
    {z c : ℂ} (hz : z ∉ closedBall c r) : collarDiskKernel r (z - c) = 0 := by
  rw [mem_closedBall, Complex.dist_eq, not_le] at hz
  exact collarDiskKernel_eq_zero_of_le_norm hr hz.le

@[fun_prop]
theorem continuous_upperDiskWeight (h r : ℝ) : Continuous (upperDiskWeight h r) := by
  have hc : Continuous (fun p : ℂ × ℝ => collarDiskKernel r (p.1 - ⟨0, p.2⟩)) :=
    (continuous_collarDiskKernel r).comp
      (continuous_fst.sub (continuous_center.comp continuous_snd))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 h).div_const h

theorem upperDiskWeight_eq_zero_of_notMem_upperDiskCollar {h r : ℝ}
    (hh : 0 ≤ h) (hr : 0 < r) {z : ℂ} (hz : z ∉ upperDiskCollar h r) :
    upperDiskWeight h r z = 0 := by
  have hzero : EqOn (fun y : ℝ => collarDiskKernel r (z - ⟨0, y⟩)) (fun _ => 0)
      (uIcc 0 h) := by
    rw [uIcc_of_le hh]
    intro y hy
    exact collarDiskKernel_eq_zero_of_notMem_closedBall hr (fun hzy => hz ⟨y, hy, hzy⟩)
  rw [upperDiskWeight, intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero,
    zero_div]

theorem support_upperDiskWeight_subset {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) :
    Function.support (upperDiskWeight h r) ⊆ upperDiskCollar h r := by
  intro z hz
  by_contra hzc
  exact hz (upperDiskWeight_eq_zero_of_notMem_upperDiskCollar hh hr hzc)

theorem hasCompactSupport_upperDiskWeight {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) :
    HasCompactSupport (upperDiskWeight h r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_upperDiskCollar h r)
    (support_upperDiskWeight_subset hh hr)

theorem memLp_upperDiskWeight {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (p : ℝ≥0∞) :
    MemLp (upperDiskWeight h r) p volume :=
  (continuous_upperDiskWeight h r).memLp_of_hasCompactSupport (hasCompactSupport_upperDiskWeight hh hr)

theorem integrable_upperDiskWeight_mul {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r)
    {fluxX : ℂ → ℝ} (hflux : ContinuousOn fluxX (upperDiskCollar h r)) :
    Integrable (fun z => upperDiskWeight h r z * fluxX z) := by
  have hcont := (continuous_upperDiskWeight h r).continuousOn.mul hflux
  exact (hcont.integrableOn_compact (isCompact_upperDiskCollar h r))
    |>.integrable_of_forall_notMem_eq_zero fun z hz => by
      change upperDiskWeight h r z * fluxX z = 0
      rw [upperDiskWeight_eq_zero_of_notMem_upperDiskCollar hh hr hz, zero_mul]

private theorem integral_circleMap_Ioo (c : ℂ) (s : ℝ) (f : ℂ → ℝ) :
    (∫ θ in Ioo (-π) π, f (circleMap c s θ)) = (2 * π) * circleAverage f c s := by
  rw [circleAverage_eq_integral_add (-π), smul_eq_mul,
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap c s θ)),
    zero_add, show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]
  field_simp [pi_ne_zero]

/-- A translated disk kernel is the same radial mixture as the circular formula. -/
theorem integral_collarDiskKernel_mul_eq_radialMean {r : ℝ} (hr : 0 < r)
    {c : ℂ} {fluxX : ℂ → ℝ} (hflux : ContinuousOn fluxX (closedBall c r)) :
    (∫ z, collarDiskKernel r (z - c) * fluxX z) =
      ∫ s in 0..r, collarRadialDensity r s * circleAverage fluxX c s := by
  let K : ℂ → ℝ := fun z => collarDiskKernel r z * fluxX (z + c)
  have htranslate : (∫ z, collarDiskKernel r (z - c) * fluxX z) = ∫ z, K z := by
    simpa only [K, sub_add_cancel] using integral_sub_right_eq_self (μ := volume) K c
  rw [htranslate, ← Complex.integral_comp_polarCoord_symm K, polarCoord_target]
  let F : ℝ × ℝ → ℝ := fun p =>
    p.1 * (collarDiskKernel r (Complex.polarCoord.symm p) *
      fluxX (Complex.polarCoord.symm p + c))
  have hcontPolar : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hcont : ContinuousOn F (Icc 0 r ×ˢ Icc (-π) π) := by
    apply continuous_fst.continuousOn.mul
    apply ((continuous_collarDiskKernel r).comp hcontPolar).continuousOn.mul
    apply hflux.comp (hcontPolar.add continuous_const).continuousOn
    intro p hp
    change Complex.polarCoord.symm p + c ∈ closedBall c r
    rw [mem_closedBall, Complex.dist_eq, add_sub_cancel_right, Complex.norm_polarCoord_symm,
      abs_of_nonneg hp.1.1]
    exact hp.1.2
  have hprod : IntegrableOn F (Ioc 0 r ×ˢ Ioo (-π) π)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hcircle (p : ℝ × ℝ) : Complex.polarCoord.symm p + c = circleMap c p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_comm]
  have hzero : ∀ p ∈ (Ioi 0 ×ˢ Ioo (-π) π) \ (Ioc 0 r ×ˢ Ioo (-π) π), F p = 0 := by
    intro p hp
    have hpr : r < p.1 := lt_of_not_ge fun hle => hp.2 ⟨⟨hp.1.1, hle⟩, hp.1.2⟩
    have hz : r ≤ ‖Complex.polarCoord.symm p‖ := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hpr.le
    dsimp only [F]
    rw [collarDiskKernel_eq_zero_of_le_norm hr hz, zero_mul, mul_zero]
  change (∫ p in Ioi 0 ×ˢ Ioo (-π) π, F p) = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self Subset.rfl) hzero]
  change (∫ p in Ioc 0 r ×ˢ Ioo (-π) π, F p ∂(volume.prod volume)) = _
  rw [setIntegral_prod F hprod, intervalIntegral.integral_of_le hr.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hmax : 0 ≤ 1 - s ^ 2 / r ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (pow_pos hr 2)).mpr
    simpa only [one_mul] using pow_le_pow_left₀ hs.1.le hs.2 2
  change (∫ t in Ioo (-π) π, F (s, t)) = _
  dsimp only [F]
  simp only [Complex.norm_polarCoord_symm, abs_of_pos hs.1, hcircle, collarDiskKernel,
    max_eq_right hmax, ← mul_assoc]
  rw [integral_const_mul, integral_circleMap_Ioo, collarRadialDensity]
  field_simp [pi_ne_zero]
  ring

/-- For flux continuous on the swept disks, the area pairing realizes the radial lift. -/
theorem integral_upperDiskWeight_mul_eq_upperRadialMean {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {fluxX : ℂ → ℝ} (hflux : ContinuousOn fluxX (upperDiskCollar h r)) :
    (∫ z, upperDiskWeight h r z * fluxX z) =
      upperRadialMean h r (collarRadialDensity r) fluxX := by
  let F : ℝ → ℂ → ℝ := fun y z => collarDiskKernel r (z - ⟨0, y⟩) * fluxX z
  have hcont : ContinuousOn (Function.uncurry F) (Icc 0 h ×ˢ upperDiskCollar h r) :=
    ((continuous_collarDiskKernel r).comp
      (continuous_snd.sub (continuous_center.comp continuous_fst))).continuousOn.mul
      (hflux.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 h)).prod (volume.restrict (upperDiskCollar h r))) := by
    rw [Measure.prod_restrict]
    exact hcont.integrableOn_compact (isCompact_Icc.prod (isCompact_upperDiskCollar h r))
  unfold upperRadialMean
  rw [intervalIntegral.integral_of_le hh.le, ← integral_Icc_eq_integral_Ioc]
  calc
    (∫ z, upperDiskWeight h r z * fluxX z) =
        ∫ z in upperDiskCollar h r, upperDiskWeight h r z * fluxX z := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [upperDiskWeight_eq_zero_of_notMem_upperDiskCollar hh.le hr hz, zero_mul]
    _ = (∫ z in upperDiskCollar h r, ∫ y in Icc 0 h, F y z) / h := by
      rw [← integral_div]
      congr 1 with z
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
      unfold F
      rw [intervalIntegral.integral_mul_const]
      unfold upperDiskWeight
      ring
    _ = (∫ y in Icc 0 h, ∫ z in upperDiskCollar h r, F y z) / h := by
      rw [integral_integral_swap hprod]
    _ = (∫ y in Icc 0 h, ∫ s in 0..r, collarRadialDensity r s *
          circleAverage fluxX ⟨0, y⟩ s) / h := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      have hdisk : closedBall (⟨0, y⟩ : ℂ) r ⊆ upperDiskCollar h r :=
        fun _ hz => ⟨y, hy, hz⟩
      change (∫ z in upperDiskCollar h r, F y z) = _
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := F y)
        (fun z hz => by
          unfold F
          rw [collarDiskKernel_eq_zero_of_notMem_closedBall hr (fun hzy => hz (hdisk hzy)), zero_mul])]
      exact integral_collarDiskKernel_mul_eq_radialMean hr (hflux.mono hdisk)

theorem continuousOn_upperDiskCollar_of_harmonic {h r : ℝ} {fluxX : ℂ → ℝ}
    (harmonic : ∀ y ∈ Icc 0 h, HarmonicOnNhd fluxX (closedBall ⟨0, y⟩ r)) :
    ContinuousOn fluxX (upperDiskCollar h r) := by
  rintro z ⟨y, hy, hz⟩
  exact (harmonic y hy z hz).1.continuousAt.continuousWithinAt

/-- For a harmonic collar, the area pairing equals the original sharp upper mean. -/
theorem integral_upperDiskWeight_mul_eq_upperSharpMean {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {fluxX : ℂ → ℝ}
    (harmonic : ∀ y ∈ Icc 0 h, HarmonicOnNhd fluxX (closedBall ⟨0, y⟩ r)) :
    (∫ z, upperDiskWeight h r z * fluxX z) = upperSharpMean h fluxX :=
  (integral_upperDiskWeight_mul_eq_upperRadialMean hh hr
    (continuousOn_upperDiskCollar_of_harmonic harmonic)).trans
    (upperRadialMean_eq_upperSharpMean hh hr (collarRadialDensity_normalized hr) harmonic)

end

end Navier.HangingFaceFlux
