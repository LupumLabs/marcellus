import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Clamp

/-! # Calibrated graphs over the progress variable

Coefficients `A, B, C` continuous and elliptic on `[z₀, z₁]`, a constant momentum `p`. The path
class is graphs `y(z)` over the progress, absolutely continuous on `[z₀, z₁]` with slope
`y' ∈ [0, 1]` almost everywhere; the metric length is `∫ F(z, y')`,
`F(z, w) = √(A + 2Bw + Cw²)`. Integrating the support inequality `F(z, w) ≥ φ_p(z) + pw`
gives `∫ F(z, y') ≥ ∫ φ_p + p (y(z₁) - y(z₀))`, with equality for the calibrated slope
`w_p(z) = clampSlope (A z) (B z) (C z) p`. Among graphs with the calibrated end ordinates the
calibrated graph is therefore shortest, and equality forces `y' = w_p` almost everywhere, hence
`y = y(z₀) + ∫ w_p`. The total rise `∫ w_p` is continuous in `p`.

For forward physical velocities `v₁, v₂ ≥ 0` with `z = x₁ + x₂`, `y = x₂`, the progress rate
`v₁ + v₂` vanishes only at rest, so time-parametrized forward routes are graphs over `z`; that
reduction is not formalized here.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

open StopCalibration.Slope

noncomputable section

variable {A B C : ℝ → ℝ} {z₀ z₁ : ℝ}

theorem integral_le_of_le {w : ℝ → ℝ} {lo hi M : ℝ} (hlh : lo ≤ hi)
    (hw : ContinuousOn w (Icc lo hi)) (hM : ∀ z ∈ Icc lo hi, w z ≤ M) :
    ∫ z in lo..hi, w z ≤ M * (hi - lo) := by
  have := intervalIntegral.integral_mono_on hlh (hw.intervalIntegrable_of_Icc (μ := volume) hlh)
    intervalIntegrable_const hM
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

theorem le_integral_of_le {w : ℝ → ℝ} {lo hi M : ℝ} (hlh : lo ≤ hi)
    (hw : ContinuousOn w (Icc lo hi)) (hM : ∀ z ∈ Icc lo hi, M ≤ w z) :
    M * (hi - lo) ≤ ∫ z in lo..hi, w z := by
  have := intervalIntegral.integral_mono_on hlh intervalIntegrable_const
    (hw.intervalIntegrable_of_Icc (μ := volume) hlh) hM
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- Continuous elliptic coefficients on `[z₀, z₁]`. -/
structure Coefficients (A B C : ℝ → ℝ) (z₀ z₁ : ℝ) : Prop where
  ca : ContinuousOn A (Icc z₀ z₁)
  cb : ContinuousOn B (Icc z₀ z₁)
  cc : ContinuousOn C (Icc z₀ z₁)
  elliptic : ∀ z ∈ Icc z₀ z₁, Elliptic (A z) (B z) (C z)

namespace Coefficients

theorem slope_continuousOn (h : Coefficients A B C z₀ z₁) (p : ℝ) :
    ContinuousOn (fun z => clampSlope (A z) (B z) (C z) p) (Icc z₀ z₁) :=
  clampSlope_continuousOn h.ca h.cb h.cc continuousOn_const h.elliptic

theorem slope_mem (h : Coefficients A B C z₀ z₁) (p : ℝ) {z : ℝ} (hz : z ∈ Icc z₀ z₁) :
    clampSlope (A z) (B z) (C z) p ∈ Icc (0 : ℝ) 1 :=
  clampSlope_mem (h.elliptic z hz) p

theorem length_continuousOn (h : Coefficients A B C z₀ z₁) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc z₀ z₁)) :
    ContinuousOn (fun z => length (A z) (B z) (C z) (w z)) (Icc z₀ z₁) := by
  show ContinuousOn (fun z => Real.sqrt (A z + 2 * B z * w z + C z * w z ^ 2)) _
  exact Real.continuous_sqrt.comp_continuousOn
    ((h.ca.add ((continuousOn_const.mul h.cb).mul hw)).add (h.cc.mul (hw.pow 2)))

theorem cost_continuousOn (h : Coefficients A B C z₀ z₁) (p : ℝ) :
    ContinuousOn (fun z => clampCost (A z) (B z) (C z) p) (Icc z₀ z₁) :=
  (h.length_continuousOn (h.slope_continuousOn p)).sub
    (continuousOn_const.mul (h.slope_continuousOn p))

/-- The length density of an admissible graph is integrable. -/
theorem competitor_integrable (h : Coefficients A B C z₀ z₁) {y : ℝ → ℝ}
    (slope : ∀ᵐ z ∂volume.restrict (Ioc z₀ z₁), deriv y z ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun z => length (A z) (B z) (C z) (deriv y z)) (Ioc z₀ z₁) := by
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn h.ca
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cb
  obtain ⟨MC, hMC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cc
  have mA := (h.ca.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have mB := (h.cb.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have mC := (h.cc.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have mD : AEStronglyMeasurable (deriv y) (volume.restrict (Ioc z₀ z₁)) :=
    (measurable_deriv y).aestronglyMeasurable
  have meas : AEStronglyMeasurable (fun z => length (A z) (B z) (C z) (deriv y z))
      (volume.restrict (Ioc z₀ z₁)) := by
    show AEStronglyMeasurable
      (fun z => Real.sqrt (A z + 2 * B z * deriv y z + C z * deriv y z ^ 2)) _
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((mA.add ((aestronglyMeasurable_const.mul mB).mul mD)).add (mC.mul (mD.pow 2)))
  refine (integrableOn_const (C := Real.sqrt (MA + 2 * MB + MC))
    measure_Ioc_lt_top.ne).mono' meas ?_
  filter_upwards [slope, ae_restrict_mem measurableSet_Ioc] with z hs hmem
  have hz := Ioc_subset_Icc_self hmem
  have a := abs_le.1 (Real.norm_eq_abs _ ▸ hMA z hz)
  have b := abs_le.1 (Real.norm_eq_abs _ ▸ hMB z hz)
  have c := abs_le.1 (Real.norm_eq_abs _ ▸ hMC z hz)
  unfold length quad
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have w0 := hs.1
  have w1 := hs.2
  have w2 : deriv y z ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left w1 (by linarith : (0 : ℝ) ≤ MB - B z),
    mul_le_mul_of_nonneg_left w1 (by linarith : (0 : ℝ) ≤ MB + B z),
    mul_nonneg w0 (by linarith : (0 : ℝ) ≤ MB + B z),
    mul_le_mul_of_nonneg_left w2 (by linarith : (0 : ℝ) ≤ MC - C z),
    mul_nonneg (sq_nonneg (deriv y z)) (by linarith : (0 : ℝ) ≤ MC + C z)]

/-- `∫ F(z, w_p) = ∫ (φ_p + p y')` for a graph with the calibrated rise. -/
theorem calibrated_identity (h : Coefficients A B C z₀ z₁) (hz : z₀ ≤ z₁) (p : ℝ) {y : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y z₀ z₁)
    (rise : y z₁ - y z₀ = ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p) :
    ∫ z in z₀..z₁, length (A z) (B z) (C z) (clampSlope (A z) (B z) (C z) p) =
      ∫ z in z₀..z₁, (clampCost (A z) (B z) (C z) p + p * deriv y z) := by
  have iw := (h.slope_continuousOn p).intervalIntegrable_of_Icc (μ := volume) hz
  have iφ := (h.cost_continuousOn p).intervalIntegrable_of_Icc (μ := volume) hz
  have id := hy.intervalIntegrable_deriv
  rw [intervalIntegral.integral_add iφ (id.const_mul p), intervalIntegral.integral_const_mul,
    hy.integral_deriv_eq_sub, rise, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add iφ (iw.const_mul p)]
  refine intervalIntegral.integral_congr fun z _ => ?_
  simp only [clampCost]
  ring

/-- Calibrated lower bound for graphs with the calibrated rise. -/
theorem length_le (h : Coefficients A B C z₀ z₁) (hz : z₀ ≤ z₁) (p : ℝ) {y : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y z₀ z₁)
    (slope : ∀ᵐ z ∂volume.restrict (Ioc z₀ z₁), deriv y z ∈ Icc (0 : ℝ) 1)
    (rise : y z₁ - y z₀ = ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p) :
    ∫ z in z₀..z₁, length (A z) (B z) (C z) (clampSlope (A z) (B z) (C z) p) ≤
      ∫ z in z₀..z₁, length (A z) (B z) (C z) (deriv y z) := by
  have iφ := (h.cost_continuousOn p).intervalIntegrable_of_Icc (μ := volume) hz
  have id := hy.intervalIntegrable_deriv
  rw [h.calibrated_identity hz p hy rise, intervalIntegral.integral_of_le hz,
    intervalIntegral.integral_of_le hz]
  refine setIntegral_mono_ae_restrict ((iφ.add (id.const_mul p)).1)
    (h.competitor_integrable slope) ?_
  filter_upwards [slope, ae_restrict_mem measurableSet_Ioc] with z hs hmem
  exact support_le (h.elliptic z (Ioc_subset_Icc_self hmem)) hs

/-- Equality case: a graph with the calibrated rise and no larger length has slope `w_p` almost
everywhere, hence is the calibrated graph. -/
theorem eq_of_length_le (h : Coefficients A B C z₀ z₁) (hz : z₀ ≤ z₁) (p : ℝ) {y : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y z₀ z₁)
    (slope : ∀ᵐ z ∂volume.restrict (Ioc z₀ z₁), deriv y z ∈ Icc (0 : ℝ) 1)
    (rise : y z₁ - y z₀ = ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p)
    (short : ∫ z in z₀..z₁, length (A z) (B z) (C z) (deriv y z) ≤
      ∫ z in z₀..z₁, length (A z) (B z) (C z) (clampSlope (A z) (B z) (C z) p)) :
    ∀ z ∈ Icc z₀ z₁, y z = y z₀ + ∫ t in z₀..z, clampSlope (A t) (B t) (C t) p := by
  set D := fun z => length (A z) (B z) (C z) (deriv y z) -
    (clampCost (A z) (B z) (C z) p + p * deriv y z) with hD
  have iφ := (h.cost_continuousOn p).intervalIntegrable_of_Icc (μ := volume) hz
  have id := hy.intervalIntegrable_deriv
  have iS : IntegrableOn (fun z => clampCost (A z) (B z) (C z) p + p * deriv y z)
      (Ioc z₀ z₁) := (iφ.add (id.const_mul p)).1
  have iL := h.competitor_integrable slope
  have iD : Integrable D (volume.restrict (Ioc z₀ z₁)) := iL.sub iS
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc z₀ z₁)] D := by
    filter_upwards [slope, ae_restrict_mem measurableSet_Ioc] with z hs hmem
    have := support_le (p := p) (h.elliptic z (Ioc_subset_Icc_self hmem)) hs
    simp only [hD, Pi.zero_apply]
    linarith
  have zero : ∫ z in Ioc z₀ z₁, D z = 0 := by
    have e := h.calibrated_identity hz p hy rise
    rw [intervalIntegral.integral_of_le hz, intervalIntegral.integral_of_le hz] at e short
    have : ∫ z in Ioc z₀ z₁, D z = (∫ z in Ioc z₀ z₁, length (A z) (B z) (C z) (deriv y z)) -
        ∫ z in Ioc z₀ z₁, (clampCost (A z) (B z) (C z) p + p * deriv y z) :=
      integral_sub iL iS
    have pos : 0 ≤ ∫ z in Ioc z₀ z₁, D z := integral_nonneg_of_ae nonneg
    linarith
  have ae_eq : ∀ᵐ z ∂volume.restrict (Ioc z₀ z₁), deriv y z = clampSlope (A z) (B z) (C z) p := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nonneg iD).1 zero, slope,
      ae_restrict_mem measurableSet_Ioc] with z hz0 hs hmem
    by_contra hne
    have := support_lt (h.elliptic z (Ioc_subset_Icc_self hmem)) hs hne
    simp only [hD, Pi.zero_apply] at hz0
    linarith
  intro z hz'
  have sub : uIcc z₀ z ⊆ uIcc z₀ z₁ := by
    rw [uIcc_of_le hz'.1, uIcc_of_le hz]
    exact Icc_subset_Icc le_rfl hz'.2
  have ftc := (hy.mono sub).integral_deriv_eq_sub
  have congr : ∫ t in z₀..z, deriv y t = ∫ t in z₀..z, clampSlope (A t) (B t) (C t) p := by
    refine intervalIntegral.integral_congr_ae ?_
    have h' := (ae_restrict_iff' measurableSet_Ioc).1 ae_eq
    filter_upwards [h'] with t ht htz
    rw [uIoc_of_le hz'.1] at htz
    exact ht ⟨htz.1, htz.2.trans hz'.2⟩
  linarith

/-- The calibrated graph `y₀ + ∫_{z₀}^z w_p` is admissible: absolutely continuous, with slope
`w_p ∈ [0, 1]` at every interior progress value. -/
theorem graph_admissible (h : Coefficients A B C z₀ z₁) (hz : z₀ ≤ z₁) (p y₀ : ℝ) :
    AbsolutelyContinuousOnInterval
        (fun z => y₀ + ∫ t in z₀..z, clampSlope (A t) (B t) (C t) p) z₀ z₁ ∧
      ∀ z ∈ Ioo z₀ z₁,
        HasDerivAt (fun z => y₀ + ∫ t in z₀..z, clampSlope (A t) (B t) (C t) p)
          (clampSlope (A z) (B z) (C z) p) z := by
  have hw := h.slope_continuousOn p
  have iw := hw.intervalIntegrable_of_Icc (μ := volume) hz
  refine ⟨?_, fun z hz' => ?_⟩
  · have prim := iw.absolutelyContinuousOnInterval_intervalIntegral (c := z₀)
      (by rw [uIcc_of_le hz]; exact ⟨le_rfl, hz⟩)
    have const : AbsolutelyContinuousOnInterval (fun _ : ℝ => y₀) z₀ z₁ :=
      ((LipschitzWith.const y₀).lipschitzOnWith).absolutelyContinuousOnInterval
    exact const.add prim
  · have i : IntervalIntegrable (fun t => clampSlope (A t) (B t) (C t) p) volume z₀ z :=
      (hw.mono (Icc_subset_Icc le_rfl hz'.2.le)).intervalIntegrable_of_Icc hz'.1.le
    have meas : StronglyMeasurableAtFilter (fun t => clampSlope (A t) (B t) (C t) p) (𝓝 z)
        volume :=
      (hw.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz'
    have cont := hw.continuousAt (Icc_mem_nhds hz'.1 hz'.2)
    exact (intervalIntegral.integral_hasDerivAt_right i meas cont).const_add y₀

/-- The total rise `∫ w_p` is continuous in the momentum. -/
theorem rise_continuous (h : Coefficients A B C z₀ z₁) (hz : z₀ ≤ z₁) :
    Continuous fun p => ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p := by
  set fr : ℝ → ℝ := fun z => max z₀ (min z₁ z) with hfr
  have frc : Continuous fr := continuous_const.max (continuous_const.min continuous_id)
  have frm (z : ℝ) : fr z ∈ Icc z₀ z₁ := ⟨le_max_left _ _, max_le hz (min_le_left _ _)⟩
  have fre {z : ℝ} (hz' : z ∈ Icc z₀ z₁) : fr z = z := by
    simp only [hfr, min_eq_right hz'.2, max_eq_right hz'.1]
  have cA : Continuous fun q : ℝ × ℝ => A (fr q.2) :=
    (h.ca.comp_continuous frc frm).comp continuous_snd
  have cB : Continuous fun q : ℝ × ℝ => B (fr q.2) :=
    (h.cb.comp_continuous frc frm).comp continuous_snd
  have cC : Continuous fun q : ℝ × ℝ => C (fr q.2) :=
    (h.cc.comp_continuous frc frm).comp continuous_snd
  have joint : Continuous fun q : ℝ × ℝ =>
      clampSlope (A (fr q.2)) (B (fr q.2)) (C (fr q.2)) q.1 := by
    rw [← continuousOn_univ]
    exact clampSlope_continuousOn cA.continuousOn cB.continuousOn cC.continuousOn
      continuous_fst.continuousOn fun q _ => h.elliptic _ (frm q.2)
  have U := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun p z => clampSlope (A (fr z)) (B (fr z)) (C (fr z)) p) joint z₀ z₁
  refine U.congr fun p => intervalIntegral.integral_congr fun z hz' => ?_
  rw [uIcc_of_le hz] at hz'
  simp only [fre hz']

/-- Intermediate values of the total rise are attained. -/
theorem exists_rise (h : Coefficients A B C z₀ z₁) (hz : z₀ ≤ z₁) {p₀ p₁ Y : ℝ}
    (hp : p₀ ≤ p₁) (lo : ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p₀ ≤ Y)
    (hi : Y ≤ ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p₁) :
    ∃ p ∈ Icc p₀ p₁, ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p = Y :=
  intermediate_value_Icc hp (h.rise_continuous hz).continuousOn ⟨lo, hi⟩

/-- Strictly below the lower threshold the slope is `0` near the point. -/
theorem eventually_lower (h : Coefficients A B C z₀ z₁) {z p : ℝ} (hz : z ∈ Ioo z₀ z₁)
    (hp : p < threshold (A z) (B z)) :
    ∀ᶠ z' in 𝓝 z, clampSlope (A z') (B z') (C z') p = 0 := by
  have cont := (threshold_continuousOn h.ca h.cb fun z h' => (h.elliptic z h').pos).continuousAt
    (Icc_mem_nhds hz.1 hz.2)
  filter_upwards [cont.eventually (lt_mem_nhds hp), Icc_mem_nhds hz.1 hz.2] with z' h₁ h₂
  exact clampSlope_of_le (h.elliptic z' h₂) h₁.le

/-- Strictly above the upper threshold the slope is `1` near the point. -/
theorem eventually_upper (h : Coefficients A B C z₀ z₁) {z p : ℝ} (hz : z ∈ Ioo z₀ z₁)
    (hp : upper (A z) (B z) (C z) < p) :
    ∀ᶠ z' in 𝓝 z, clampSlope (A z') (B z') (C z') p = 1 := by
  have cont := (upper_continuousOn h.ca h.cb h.cc h.elliptic).continuousAt
    (Icc_mem_nhds hz.1 hz.2)
  filter_upwards [cont.eventually (gt_mem_nhds hp), Icc_mem_nhds hz.1 hz.2] with z' h₁ h₂
  exact clampSlope_of_ge (h.elliptic z' h₂) h₁.le

end Coefficients

/-- X1, integrated. Continuous coefficients with `A > 0` and `B² < AC` on `[z₀, z₁]`, any
momentum `p`. Every graph `y`, absolutely continuous on `[z₀, z₁]` with slope in `[0, 1]`
almost everywhere and the end ordinates of the calibrated graph `y₀ + ∫ w_p`, is at least as
long as the calibrated graph; if it is no longer, it is the calibrated graph. -/
theorem calibrated_graph_shortest {A B C : ℝ → ℝ} {z₀ z₁ : ℝ} (hz : z₀ ≤ z₁)
    (hA : ContinuousOn A (Icc z₀ z₁)) (hB : ContinuousOn B (Icc z₀ z₁))
    (hC : ContinuousOn C (Icc z₀ z₁)) (ell : ∀ z ∈ Icc z₀ z₁, 0 < A z ∧ B z ^ 2 < A z * C z)
    (p y₀ : ℝ) {y : ℝ → ℝ} (hy : AbsolutelyContinuousOnInterval y z₀ z₁)
    (slope : ∀ᵐ z ∂volume.restrict (Ioc z₀ z₁), deriv y z ∈ Icc (0 : ℝ) 1)
    (start : y z₀ = y₀) (finish : y z₁ = y₀ + ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p) :
    (∫ z in z₀..z₁, Real.sqrt (A z + 2 * B z * clampSlope (A z) (B z) (C z) p +
        C z * clampSlope (A z) (B z) (C z) p ^ 2)) ≤
      (∫ z in z₀..z₁, Real.sqrt (A z + 2 * B z * deriv y z + C z * deriv y z ^ 2)) ∧
    ((∫ z in z₀..z₁, Real.sqrt (A z + 2 * B z * deriv y z + C z * deriv y z ^ 2)) ≤
        (∫ z in z₀..z₁, Real.sqrt (A z + 2 * B z * clampSlope (A z) (B z) (C z) p +
          C z * clampSlope (A z) (B z) (C z) p ^ 2)) →
      ∀ z ∈ Icc z₀ z₁, y z = y₀ + ∫ t in z₀..z, clampSlope (A t) (B t) (C t) p) := by
  have h : Coefficients A B C z₀ z₁ := ⟨hA, hB, hC, fun z hz' => ⟨(ell z hz').1, (ell z hz').2⟩⟩
  have rise : y z₁ - y z₀ = ∫ z in z₀..z₁, clampSlope (A z) (B z) (C z) p := by
    rw [start, finish]
    ring
  refine ⟨h.length_le hz p hy slope rise, fun short z hz' => ?_⟩
  rw [← start]
  exact h.eq_of_length_le hz p hy slope rise short z hz'

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
