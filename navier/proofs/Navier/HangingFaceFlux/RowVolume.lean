import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Navier.HangingFaceFlux.SharpSubface

/-! The five-square row as a compact volume pairing with horizontal flux. -/

namespace Navier.HangingFaceFlux

open MeasureTheory Set

noncomputable section

/-- True physical area means, using the same square order as the word row. -/
def pressureMeans (pressure : ℂ → ℝ) (h : ℝ) : FiveMeans ℝ :=
  onFiveSquares h (fun a b c d => (∫ y in c..d, ∫ x in a..b, pressure ⟨x, y⟩) /
    ((b - a) * (d - c)))

theorem pressureMeans_polynomial (p : Pressure) (h : ℝ) :
    pressureMeans (fun z => p.value z.re z.im) h = trueSquareMeans p h := rfl

/-- The closed union of the five physical squares. -/
def upperRowBox (h : ℝ) : Set ℂ := Icc (-2 * h) (2 * h) ×ℂ Icc (-h) h

theorem isCompact_upperRowBox (h : ℝ) : IsCompact (upperRowBox h) :=
  isCompact_Icc.reProdIm isCompact_Icc

private def rect (a b c d : ℝ) : Set ℂ := Ioc a b ×ℂ Ioc c d

private theorem measurableSet_rect (a b c d : ℝ) : MeasurableSet (rect a b c d) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

private theorem rect_subset_closed (a b c d : ℝ) :
    rect a b c d ⊆ Icc a b ×ℂ Icc c d :=
  fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

private theorem closed_band_subset (h c d : ℝ) (hc : -h ≤ c) (hd : d ≤ h) :
    Icc (-2 * h) (2 * h) ×ℂ Icc c d ⊆ upperRowBox h :=
  fun _ hz => ⟨hz.1, Icc_subset_Icc hc hd hz.2⟩

private def onBand (h c d : ℝ) (f : ℝ → ℝ) : ℂ → ℝ :=
  (rect (-2 * h) (2 * h) c d).indicator (fun z => f z.re)

private def oneOn (a b : ℝ) : ℝ → ℝ := (Ioc a b).indicator (fun _ => 1)

private def bandDensity (h a x : ℝ) : ℝ :=
  oneOn (-2 * h) 0 x + a * oneOn 0 h x + (-a - 2) * oneOn h (2 * h) x

/-- The upper row's signed pressure density, before multiplication by `κ / h`.
The coefficient of the coarse mean is `4/8` on area `4*h²`. -/
def upperRowDensity (h : ℝ) (z : ℂ) : ℝ :=
  (onBand h (-h) 0 (bandDensity h (-5)) z + onBand h 0 h (bandDensity h 3) z) /
    (8 * h ^ 2)

private def prefixLength (a b x : ℝ) : ℝ := max 0 (min b x - a)

private def bandPrimitive (h a x : ℝ) : ℝ :=
  prefixLength (-2 * h) 0 x + a * prefixLength 0 h x +
    (-a - 2) * prefixLength h (2 * h) x

private theorem continuous_bandPrimitive (h a : ℝ) : Continuous (bandPrimitive h a) := by
  unfold bandPrimitive prefixLength
  fun_prop

/-- The compact horizontal primitive of the signed row density.
The two bands have last weights `3` and `-5`, respectively, so each
horizontal slice returns to zero past the last square. -/
def upperRowPrimitive (h : ℝ) (z : ℂ) : ℝ :=
  (onBand h (-h) 0 (bandPrimitive h (-5)) z + onBand h 0 h (bandPrimitive h 3) z) /
    (8 * h ^ 2)

private theorem support_onBand_subset (h c d : ℝ) (f : ℝ → ℝ) :
    Function.support (onBand h c d f) ⊆ rect (-2 * h) (2 * h) c d := by
  intro z hz
  by_contra outside
  exact hz (indicator_of_notMem outside _)

private theorem support_rowSum_subset (h : ℝ) (lower upper : ℝ → ℝ) :
    Function.support (fun z => (onBand h (-h) 0 lower z + onBand h 0 h upper z) /
      (8 * h ^ 2)) ⊆ upperRowBox h := by
  intro z hz
  by_contra outside
  have lowerZero : onBand h (-h) 0 lower z = 0 := by
    by_contra nonzero
    have inside := support_onBand_subset h (-h) 0 lower nonzero
    exact outside ⟨⟨inside.1.1.le, inside.1.2⟩,
      ⟨inside.2.1.le, by linarith [inside.2.1, inside.2.2]⟩⟩
  have upperZero : onBand h 0 h upper z = 0 := by
    by_contra nonzero
    have inside := support_onBand_subset h 0 h upper nonzero
    exact outside ⟨⟨inside.1.1.le, inside.1.2⟩,
      ⟨by linarith [inside.2.1, inside.2.2], inside.2.2⟩⟩
  exact hz (by simp [lowerZero, upperZero])

theorem tsupport_upperRowDensity_subset (h : ℝ) :
    tsupport (upperRowDensity h) ⊆ upperRowBox h :=
  closure_minimal (support_rowSum_subset h _ _) (isCompact_upperRowBox h).isClosed

theorem tsupport_upperRowPrimitive_subset (h : ℝ) :
    tsupport (upperRowPrimitive h) ⊆ upperRowBox h :=
  closure_minimal (support_rowSum_subset h _ _) (isCompact_upperRowBox h).isClosed

theorem hasCompactSupport_upperRowPrimitive (h : ℝ) :
    HasCompactSupport (upperRowPrimitive h) :=
  (isCompact_upperRowBox h).of_isClosed_subset isClosed_closure
    (tsupport_upperRowPrimitive_subset h)

private theorem measurable_onBand (h c d : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (onBand h c d f) :=
  (hf.comp Complex.continuous_re.measurable).indicator (measurableSet_rect ..)

theorem measurable_upperRowPrimitive (h : ℝ) : Measurable (upperRowPrimitive h) :=
  ((measurable_onBand h (-h) 0 (continuous_bandPrimitive ..).measurable).add
    (measurable_onBand h 0 h (continuous_bandPrimitive ..).measurable)).div_const _

private theorem measurable_bandDensity (h a : ℝ) : Measurable (bandDensity h a) := by
  have measurable_oneOn (a b : ℝ) : Measurable (oneOn a b) :=
    measurable_const.indicator measurableSet_Ioc
  exact ((measurable_oneOn (-2 * h) 0).add ((measurable_oneOn 0 h).const_mul a)).add
    ((measurable_oneOn h (2 * h)).const_mul (-a - 2))

theorem measurable_upperRowDensity (h : ℝ) : Measurable (upperRowDensity h) :=
  ((measurable_onBand h (-h) 0 (measurable_bandDensity ..)).add
    (measurable_onBand h 0 h (measurable_bandDensity ..))).div_const _

private theorem memLp_onBand (h c d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (onBand h c d f) 2 volume := by
  rw [onBand, memLp_indicator_iff_restrict (measurableSet_rect ..)]
  letI : IsFiniteMeasure (volume.restrict (rect (-2 * h) (2 * h) c d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono (rect_subset_closed ..)).trans_lt (isCompact_Icc.reProdIm isCompact_Icc).measure_lt_top⟩
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2 * h) (2 * h)) hf.continuousOn
  apply MemLp.of_bound (hf.comp Complex.continuous_re).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (measurableSet_rect (-2 * h) (2 * h) c d)] with z hz
  exact bound z.re (Ioc_subset_Icc_self hz.1)

theorem memLp_upperRowPrimitive (h : ℝ) : MemLp (upperRowPrimitive h) 2 volume := by
  convert
    ((memLp_onBand h (-h) 0 (continuous_bandPrimitive h (-5))).add
      (memLp_onBand h 0 h (continuous_bandPrimitive h 3))).const_mul (8 * h ^ 2)⁻¹ using 1
  funext z
  simp [upperRowPrimitive, div_eq_mul_inv, mul_comm]

theorem memLp_upperRowPrimitive_div (h : ℝ) :
    MemLp (fun z => upperRowPrimitive h z / h) 2 volume := by
  simpa only [div_eq_mul_inv, mul_comm] using (memLp_upperRowPrimitive h).const_mul h⁻¹

private theorem rectangle_integrable_prod {f : ℂ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    Integrable (fun z : ℝ × ℝ => f ⟨z.1, z.2⟩)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [Measure.prod_restrict]
  have cont : ContinuousOn (fun z : ℝ × ℝ => f ⟨z.1, z.2⟩) (Icc a b ×ˢ Icc c d) :=
    hf.comp Complex.equivRealProdCLM.symm.continuous.continuousOn (fun _ hz => hz)
  exact (cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem rectangle_intervalIntegrable {f : ℂ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    IntervalIntegrable (fun y => ∫ x in a..b, f ⟨x, y⟩) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd, IntegrableOn]
  simpa only [intervalIntegral.integral_of_le hab, Function.comp_apply, Prod.swap] using
    (rectangle_integrable_prod hf).swap.integral_prod_left

private theorem integral_rectangle {f : ℂ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ℂ Icc c d)) :
    (∫ z in rect a b c d, f z) = ∫ y in c..d, ∫ x in a..b, f ⟨x, y⟩ := by
  let g : ℝ × ℝ → ℝ := fun z => f ⟨z.1, z.2⟩
  have preimage : Complex.measurableEquivRealProd ⁻¹' (Ioc a b ×ˢ Ioc c d) = rect a b c d := rfl
  have comp : (fun z => g (Complex.measurableEquivRealProd z)) = f := by
    funext z
    cases z
    rfl
  calc
    (∫ z in rect a b c d, f z) = ∫ z in Ioc a b ×ˢ Ioc c d, g z := by
      simpa only [preimage, comp] using
        Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding g (Ioc a b ×ˢ Ioc c d)
    _ = _ := by
      change (∫ z in Ioc a b ×ˢ Ioc c d, g z ∂(volume.prod volume)) = _
      rw [← Measure.prod_restrict, intervalIntegral.integral_of_le hcd]
      simp_rw [intervalIntegral.integral_of_le hab]
      exact integral_prod_symm g (rectangle_integrable_prod hf)

private theorem onBand_mul_eq_indicator (h c d : ℝ) (u : ℝ → ℝ) (v : ℂ → ℝ) :
    (fun z => onBand h c d u z * v z) =
      (rect (-2 * h) (2 * h) c d).indicator (fun z => u z.re * v z) := by
  funext z
  by_cases hz : z ∈ rect (-2 * h) (2 * h) c d
  · rw [onBand, indicator_of_mem hz, indicator_of_mem hz]
  · rw [onBand, indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]

private theorem integrable_onBand_mul {h c d : ℝ} {u : ℝ → ℝ} {v : ℂ → ℝ}
    (hu : Continuous u) (hv : ContinuousOn v (Icc (-2 * h) (2 * h) ×ℂ Icc c d)) :
    Integrable (fun z => onBand h c d u z * v z) := by
  rw [onBand_mul_eq_indicator, integrable_indicator_iff (measurableSet_rect ..)]
  exact (((hu.comp Complex.continuous_re).continuousOn.mul hv).integrableOn_compact
    (isCompact_Icc.reProdIm isCompact_Icc)).mono_set (rect_subset_closed ..)

private theorem integral_onBand_mul {h c d : ℝ} {u : ℝ → ℝ} {v : ℂ → ℝ}
    (hh : 0 < h) (hcd : c ≤ d)
    (hu : Continuous u) (hv : ContinuousOn v (Icc (-2 * h) (2 * h) ×ℂ Icc c d)) :
    (∫ z, onBand h c d u z * v z) =
      ∫ y in c..d, ∫ x in (-2 * h)..(2 * h), u x * v ⟨x, y⟩ := by
  rw [onBand_mul_eq_indicator, integral_indicator (measurableSet_rect ..)]
  exact integral_rectangle (by linarith) hcd ((hu.comp Complex.continuous_re).continuousOn.mul hv)

/-- Restrict the real Fréchet derivative to the horizontal line through `⟨x,y⟩`. -/
theorem hasDerivAt_horizontal {pressure : ℂ → ℝ} {x y : ℝ}
    (differentiable : DifferentiableAt ℝ pressure ⟨x, y⟩) :
    HasDerivAt (fun t : ℝ => pressure ⟨t, y⟩) (fderiv ℝ pressure ⟨x, y⟩ 1) x := by
  have line : HasDerivAt (fun t : ℝ => (t : ℂ) + ⟨0, y⟩) 1 x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).add_const (⟨0, y⟩ : ℂ)
  have line_eq : (fun t : ℝ => (t : ℂ) + ⟨0, y⟩) = fun t => ⟨t, y⟩ := by
    funext t
    apply Complex.ext <;> simp
  rw [line_eq] at line
  exact differentiable.hasFDerivAt.comp_hasDerivAt x line

private theorem prefixLength_before {a b x : ℝ} (hx : x ≤ a) : prefixLength a b x = 0 :=
  max_eq_left (sub_nonpos.mpr ((min_le_right b x).trans hx))

private theorem prefixLength_during {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    prefixLength a b x = x - a := by
  rw [prefixLength, min_eq_right hb, max_eq_right (sub_nonneg.mpr ha)]

private theorem prefixLength_after {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    prefixLength a b x = b - a := by
  rw [prefixLength, min_eq_left hx, max_eq_right (sub_nonneg.mpr hab)]

private theorem integral_oneOn_prefix (a b x : ℝ) :
    (∫ t in Iic x, oneOn a b t) = prefixLength a b x := by
  have inter : Iic x ∩ Ioc a b = Ioc a (min b x) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [oneOn, setIntegral_indicator measurableSet_Ioc, inter, setIntegral_const]
  simp [prefixLength, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal', max_comm]

private theorem integrable_oneOn (a b : ℝ) : Integrable (oneOn a b) :=
  (integrable_indicator_iff measurableSet_Ioc).2
    (((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self)

private theorem integral_bandDensity_prefix (h a x : ℝ) :
    (∫ t in Iic x, bandDensity h a t) = bandPrimitive h a x := by
  have first : Integrable (oneOn (-2 * h) 0) (volume.restrict (Iic x)) :=
    (integrable_oneOn ..).integrableOn
  have middle : Integrable (fun t => a * oneOn 0 h t) (volume.restrict (Iic x)) :=
    ((integrable_oneOn 0 h).const_mul a).integrableOn
  have last : Integrable (fun t => (-a - 2) * oneOn h (2 * h) t) (volume.restrict (Iic x)) :=
    ((integrable_oneOn h (2 * h)).const_mul (-a - 2)).integrableOn
  have firstTwo : Integrable (fun t => oneOn (-2 * h) 0 t + a * oneOn 0 h t)
      (volume.restrict (Iic x)) := first.add middle
  unfold bandDensity
  rw [integral_add firstTwo last, integral_add first middle, integral_const_mul, integral_const_mul]
  simp only [integral_oneOn_prefix, bandPrimitive]

private theorem bandDensity_zero_outside {h a x : ℝ} (hh : 0 < h)
    (hx : x ∉ Ioc (-2 * h) (2 * h)) : bandDensity h a x = 0 := by
  have h₀ : 0 ≤ 2 * h := by linarith
  have h₁ : -2 * h ≤ 0 := by linarith
  have h₂ : h ≤ 2 * h := by linarith
  have h₃ : -2 * h ≤ h := h₁.trans hh.le
  have left : x ∉ Ioc (-2 * h) 0 := fun inx => hx ⟨inx.1, inx.2.trans h₀⟩
  have middle : x ∉ Ioc 0 h := fun inx => hx ⟨h₁.trans_lt inx.1, inx.2.trans h₂⟩
  have right : x ∉ Ioc h (2 * h) := fun inx => hx ⟨h₃.trans_lt inx.1, inx.2⟩
  simp only [bandDensity, oneOn, indicator_of_notMem left, indicator_of_notMem middle,
    indicator_of_notMem right, mul_zero, add_zero]

private theorem bandPrimitive_zero_outside {h a x : ℝ} (hh : 0 < h)
    (hx : x ∉ Ioc (-2 * h) (2 * h)) : bandPrimitive h a x = 0 := by
  rcases le_or_gt x (-2 * h) with before | afterStart
  · rw [bandPrimitive, prefixLength_before before, prefixLength_before (by linarith : x ≤ 0),
      prefixLength_before (by linarith : x ≤ h)]
    ring
  · have after : 2 * h ≤ x := (lt_of_not_ge fun hin => hx ⟨afterStart, hin⟩).le
    rw [bandPrimitive, prefixLength_after (by linarith : -2 * h ≤ 0) (by linarith : 0 ≤ x),
      prefixLength_after hh.le (by linarith : h ≤ x),
      prefixLength_after (by linarith : h ≤ 2 * h) after]
    ring

private theorem onBand_eq_yIndicator {h c d x y : ℝ} {f : ℝ → ℝ}
    (zeroOutside : ∀ x ∉ Ioc (-2 * h) (2 * h), f x = 0) :
    onBand h c d f ⟨x, y⟩ = (Ioc c d).indicator (fun _ => f x) y := by
  by_cases hy : y ∈ Ioc c d
  · rw [indicator_of_mem hy]
    by_cases hx : x ∈ Ioc (-2 * h) (2 * h)
    · exact indicator_of_mem (show (⟨x, y⟩ : ℂ) ∈ rect (-2 * h) (2 * h) c d from ⟨hx, hy⟩) _
    · rw [onBand, indicator_of_notMem (show (⟨x, y⟩ : ℂ) ∉ rect (-2 * h) (2 * h) c d
        from fun hz => hx hz.1), zeroOutside x hx]
  · rw [onBand, indicator_of_notMem (show (⟨x, y⟩ : ℂ) ∉ rect (-2 * h) (2 * h) c d
      from fun hz => hy hz.2), indicator_of_notMem hy]

/-- Integrating the signed density from the left gives the compact primitive on every slice. -/
theorem upperRowPrimitive_eq_integral_density {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    upperRowPrimitive h ⟨x, y⟩ = ∫ t in Iic x, upperRowDensity h ⟨t, y⟩ := by
  simp_rw [upperRowPrimitive, upperRowDensity,
    onBand_eq_yIndicator (fun _ hx => bandPrimitive_zero_outside hh hx),
    onBand_eq_yIndicator (fun _ hx => bandDensity_zero_outside hh hx)]
  by_cases lower : y ∈ Ioc (-h) 0
  · have upper : y ∉ Ioc 0 h := fun hy => (not_lt_of_ge lower.2) hy.1
    simp only [indicator_of_mem lower, indicator_of_notMem upper, add_zero]
    rw [integral_div, integral_bandDensity_prefix]
  · by_cases upper : y ∈ Ioc 0 h
    · simp only [indicator_of_notMem lower, indicator_of_mem upper, zero_add]
      rw [integral_div, integral_bandDensity_prefix]
    · simp only [indicator_of_notMem lower, indicator_of_notMem upper, add_zero, zero_div,
        integral_zero]

private theorem bandPrimitive_left {h a x : ℝ} (hh : 0 < h) (hx : x ∈ Icc (-2 * h) 0) :
    bandPrimitive h a x = x + 2 * h := by
  have next : x ≤ h := hx.2.trans hh.le
  rw [bandPrimitive, prefixLength_during hx.1 hx.2, prefixLength_before hx.2,
    prefixLength_before next]
  ring

private theorem bandPrimitive_middle {h a x : ℝ} (hh : 0 < h) (hx : x ∈ Icc 0 h) :
    bandPrimitive h a x = 2 * h + a * x := by
  rw [bandPrimitive, prefixLength_after (by linarith : -2 * h ≤ 0) hx.1,
    prefixLength_during hx.1 hx.2, prefixLength_before hx.2]
  ring

private theorem bandPrimitive_right {h a x : ℝ} (hh : 0 < h) (hx : x ∈ Icc h (2 * h)) :
    bandPrimitive h a x = (-a - 2) * (x - 2 * h) := by
  rw [bandPrimitive, prefixLength_after (by linarith : -2 * h ≤ 0) (hh.le.trans hx.1),
    prefixLength_after hh.le hx.1, prefixLength_during hx.1 hx.2]
  ring

private theorem integral_band_eq_pieces {h a : ℝ} (hh : 0 < h) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun x => f x (bandPrimitive h a x)) (Icc (-2 * h) (2 * h))) :
    (∫ x in (-2 * h)..(2 * h), f x (bandPrimitive h a x)) =
      (∫ x in (-2 * h)..0, f x (x + 2 * h)) + (∫ x in 0..h, f x (2 * h + a * x)) +
      (∫ x in h..(2 * h), f x ((-a - 2) * (x - 2 * h))) := by
  have h₁ : -2 * h ≤ 0 := by linarith
  have h₂ : h ≤ 2 * h := by linarith
  have left : IntervalIntegrable (fun x => f x (bandPrimitive h a x)) volume (-2 * h) 0 :=
    (hf.mono (Icc_subset_Icc le_rfl (hh.le.trans h₂))).intervalIntegrable_of_Icc h₁
  have middle : IntervalIntegrable (fun x => f x (bandPrimitive h a x)) volume 0 h :=
    (hf.mono (Icc_subset_Icc h₁ h₂)).intervalIntegrable_of_Icc hh.le
  have right : IntervalIntegrable (fun x => f x (bandPrimitive h a x)) volume h (2 * h) :=
    (hf.mono (Icc_subset_Icc (h₁.trans hh.le) le_rfl)).intervalIntegrable_of_Icc h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (left.trans middle) right,
    ← intervalIntegral.integral_add_adjacent_intervals left middle]
  congr 1
  · congr 1
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le h₁]
      intro x hx
      exact congrArg (f x) (bandPrimitive_left hh hx)
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hh.le]
      intro x hx
      exact congrArg (f x) (bandPrimitive_middle hh hx)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le h₂]
    intro x hx
    exact congrArg (f x) (bandPrimitive_right hh hx)

private theorem integral_affine_sq (a b m c : ℝ) :
    (∫ x in a..b, (m * x + c) ^ 2) =
      m ^ 2 * ((b ^ 3 - a ^ 3) / 3) + 2 * m * c * ((b ^ 2 - a ^ 2) / 2) +
        c ^ 2 * (b - a) := by
  have expand (x : ℝ) : (m * x + c) ^ 2 = m ^ 2 * x ^ 2 + 2 * m * c * x + c ^ 2 := by ring
  simp_rw [expand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num
  ring

private theorem integral_bandPrimitive_sq {h : ℝ} (hh : 0 < h) (a : ℝ) :
    (∫ x in (-2 * h)..(2 * h), bandPrimitive h a x ^ 2) =
      (2 * a ^ 2 + 10 * a + 24) * h ^ 3 / 3 := by
  have pieces := integral_band_eq_pieces hh (fun _ t => t ^ 2)
    (((continuous_bandPrimitive h a).pow 2).continuousOn)
  rw [pieces]
  have left := integral_affine_sq (-2 * h) 0 1 (2 * h)
  simp only [one_mul] at left
  have middleForm (x : ℝ) : 2 * h + a * x = a * x + 2 * h := by ring
  have rightForm (x : ℝ) : (-a - 2) * (x - 2 * h) = (-a - 2) * x + (a + 2) * (2 * h) := by ring
  simp_rw [middleForm, rightForm]
  rw [left, integral_affine_sq, integral_affine_sq]
  ring

private theorem onBand_sq (h c d : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    onBand h c d f z ^ 2 = onBand h c d (fun x => f x ^ 2) z := by
  by_cases hz : z ∈ rect (-2 * h) (2 * h) c d
  · simp only [onBand, indicator_of_mem hz]
  · simp only [onBand, indicator_of_notMem hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem integral_onBand_sq {h c d a : ℝ} (hh : 0 < h) (hcd : c ≤ d) :
    (∫ z, onBand h c d (bandPrimitive h a) z ^ 2) =
      (d - c) * ((2 * a ^ 2 + 10 * a + 24) * h ^ 3 / 3) := by
  simp_rw [onBand_sq]
  have pairing := integral_onBand_mul (v := fun _ => 1) hh hcd
    ((continuous_bandPrimitive h a).pow 2) continuousOn_const
  simp only [mul_one] at pairing
  rw [pairing]
  simp_rw [integral_bandPrimitive_sq hh a, intervalIntegral.integral_const, smul_eq_mul]

/-- The unscaled primitive has physical squared `L²` norm `1/2` for every positive `h`. -/
theorem integral_upperRowPrimitive_sq {h : ℝ} (hh : 0 < h) :
    (∫ z, upperRowPrimitive h z ^ 2) = 1 / 2 := by
  have split (z : ℂ) : upperRowPrimitive h z ^ 2 =
      (onBand h (-h) 0 (bandPrimitive h (-5)) z ^ 2 +
        onBand h 0 h (bandPrimitive h 3) z ^ 2) / (8 * h ^ 2) ^ 2 := by
    rw [upperRowPrimitive, div_pow]
    by_cases lowerZero : onBand h (-h) 0 (bandPrimitive h (-5)) z = 0
    · simp only [lowerZero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · have lower := support_onBand_subset h (-h) 0 (bandPrimitive h (-5)) lowerZero
      have upperZero : onBand h 0 h (bandPrimitive h 3) z = 0 := by
        by_contra nonzero
        have upper := support_onBand_subset h 0 h (bandPrimitive h 3) nonzero
        exact (not_lt_of_ge lower.2.2) upper.2.1
      simp only [upperZero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have integrableSq (c d a : ℝ) : Integrable (fun z => onBand h c d (bandPrimitive h a) z ^ 2) := by
    simp_rw [onBand_sq]
    simpa only [mul_one] using integrable_onBand_mul (v := fun _ => 1)
      ((continuous_bandPrimitive h a).pow 2) continuousOn_const
  simp_rw [split]
  rw [integral_div, integral_add (integrableSq (-h) 0 (-5)) (integrableSq 0 h 3),
    integral_onBand_sq hh (by linarith : -h ≤ 0), integral_onBand_sq hh hh.le]
  field_simp [hh.ne']
  ring

private theorem integral_affine_mul_derivative {a b m c : ℝ} (hab : a ≤ b)
    {p dp : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) (hdp : ContinuousOn dp (Icc a b))
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt p (dp x) x) :
    (∫ x in a..b, (m * x + c) * dp x) =
      (m * b + c) * p b - (m * a + c) * p a - m * ∫ x in a..b, p x := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u' := fun _ => m)
  · exact (by fun_prop : Continuous (fun x : ℝ => m * x + c)).continuousOn
  · simpa only [uIcc_of_le hab] using hp
  · rw [min_eq_left hab, max_eq_right hab]
    intro x _
    simpa using (((hasDerivAt_id x).const_mul m).add_const c)
  · rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx => hderiv x (mem_Icc_of_Ioo hx)
  · exact intervalIntegrable_const
  · exact hdp.intervalIntegrable_of_Icc hab

private theorem integral_band_mul_derivative {h a : ℝ} (hh : 0 < h)
    {p dp : ℝ → ℝ} (hp : ContinuousOn p (Icc (-2 * h) (2 * h)))
    (hdp : ContinuousOn dp (Icc (-2 * h) (2 * h)))
    (hderiv : ∀ x ∈ Icc (-2 * h) (2 * h), HasDerivAt p (dp x) x) :
    (∫ x in (-2 * h)..(2 * h), bandPrimitive h a x * dp x) =
      -((∫ x in (-2 * h)..0, p x) + a * (∫ x in 0..h, p x) +
        (-a - 2) * (∫ x in h..(2 * h), p x)) := by
  have left : Icc (-2 * h) 0 ⊆ Icc (-2 * h) (2 * h) :=
    Icc_subset_Icc le_rfl (by linarith)
  have middle : Icc 0 h ⊆ Icc (-2 * h) (2 * h) := Icc_subset_Icc (by linarith) (by linarith)
  have right : Icc h (2 * h) ⊆ Icc (-2 * h) (2 * h) := Icc_subset_Icc (by linarith) le_rfl
  have partLeft := integral_affine_mul_derivative (m := 1) (c := 2 * h)
    (by linarith : -2 * h ≤ 0) (hp.mono left) (hdp.mono left) (fun x hx => hderiv x (left hx))
  have partMiddle := integral_affine_mul_derivative (m := a) (c := 2 * h)
    hh.le (hp.mono middle) (hdp.mono middle) (fun x hx => hderiv x (middle hx))
  have partRight := integral_affine_mul_derivative (m := -a - 2) (c := (a + 2) * (2 * h))
    (by linarith : h ≤ 2 * h) (hp.mono right) (hdp.mono right) (fun x hx => hderiv x (right hx))
  have middleForm (x : ℝ) : 2 * h + a * x = a * x + 2 * h := by ring
  have rightForm (x : ℝ) : (-a - 2) * (x - 2 * h) = (-a - 2) * x + (a + 2) * (2 * h) := by ring
  rw [integral_band_eq_pieces hh (fun x v => v * dp x)
    ((continuous_bandPrimitive h a).continuousOn.mul hdp)]
  simp only [one_mul] at partLeft
  simp_rw [middleForm, rightForm]
  rw [partLeft, partMiddle, partRight]
  ring

private theorem continuousOn_horizontalDerivative {pressure : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (smooth : ContDiffOn ℝ 1 pressure U) :
    ContinuousOn (fun z => fderiv ℝ pressure z 1) U :=
  (smooth.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

private theorem continuousOn_horizontalFlux {pressure : ℂ → ℝ} {U : Set ℂ}
    (κ : ℝ) (hU : IsOpen U) (smooth : ContDiffOn ℝ 1 pressure U) :
    ContinuousOn (horizontalFlux κ pressure) U :=
  continuousOn_const.mul (continuousOn_horizontalDerivative hU smooth)

private theorem integral_primitive_band {h c d κ a : ℝ} (hh : 0 < h)
    (hcd : c ≤ d) {pressure : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hband : Icc (-2 * h) (2 * h) ×ℂ Icc c d ⊆ U)
    (smooth : ContDiffOn ℝ 1 pressure U) :
    (∫ z, onBand h c d (bandPrimitive h a) z * horizontalFlux κ pressure z) =
      κ * ((∫ y in c..d, ∫ x in (-2 * h)..0, pressure ⟨x, y⟩) +
        a * (∫ y in c..d, ∫ x in 0..h, pressure ⟨x, y⟩) +
        (-a - 2) * (∫ y in c..d, ∫ x in h..(2 * h), pressure ⟨x, y⟩)) := by
  have hp := smooth.continuousOn.mono hband
  have hd := (continuousOn_horizontalDerivative hU smooth).mono hband
  have hflux := (continuousOn_horizontalFlux κ hU smooth).mono hband
  have h₁ : -2 * h ≤ 0 := by linarith
  have h₂ : h ≤ 2 * h := by linarith
  have left := rectangle_intervalIntegrable h₁ hcd
    (hp.mono (fun _ hz => ⟨Icc_subset_Icc le_rfl (hh.le.trans h₂) hz.1, hz.2⟩))
  have middle := rectangle_intervalIntegrable hh.le hcd
    (hp.mono (fun _ hz => ⟨Icc_subset_Icc h₁ h₂ hz.1, hz.2⟩))
  have right := rectangle_intervalIntegrable h₂ hcd
    (hp.mono (fun _ hz => ⟨Icc_subset_Icc (h₁.trans hh.le) le_rfl hz.1, hz.2⟩))
  rw [integral_onBand_mul hh hcd (continuous_bandPrimitive h a) hflux]
  calc
    _ = ∫ y in c..d, κ * ((∫ x in (-2 * h)..0, pressure ⟨x, y⟩) +
        a * (∫ x in 0..h, pressure ⟨x, y⟩) +
        (-a - 2) * (∫ x in h..(2 * h), pressure ⟨x, y⟩)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hcd]
      intro y hy
      have line : Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
      have within : MapsTo (fun x : ℝ => (⟨x, y⟩ : ℂ)) (Icc (-2 * h) (2 * h))
          (Icc (-2 * h) (2 * h) ×ℂ Icc c d) := fun _ hx => ⟨hx, hy⟩
      have differentiable : DifferentiableOn ℝ pressure U := smooth.differentiableOn one_ne_zero
      have parts := integral_band_mul_derivative (a := a) hh
        (hp.comp line.continuousOn within) (hd.comp line.continuousOn within)
        (fun x hx => hasDerivAt_horizontal (differentiable.differentiableAt
          (hU.mem_nhds (hband (within hx)))))
      simp only [Function.comp_apply] at parts
      have fluxForm (x : ℝ) : bandPrimitive h a x * horizontalFlux κ pressure ⟨x, y⟩ =
          -κ * (bandPrimitive h a x * fderiv ℝ pressure ⟨x, y⟩ 1) := by
        unfold horizontalFlux
        ring
      simp_rw [fluxForm, intervalIntegral.integral_const_mul]
      rw [parts]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (left.add (middle.const_mul a)) (right.const_mul (-a - 2)),
        intervalIntegral.integral_add left (middle.const_mul a)]
      simp only [intervalIntegral.integral_const_mul]

private theorem band_flux_integrable {h c d κ a : ℝ} {pressure : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hband : Icc (-2 * h) (2 * h) ×ℂ Icc c d ⊆ U)
    (smooth : ContDiffOn ℝ 1 pressure U) :
    Integrable (fun z => onBand h c d (bandPrimitive h a) z * horizontalFlux κ pressure z) :=
  integrable_onBand_mul (continuous_bandPrimitive h a)
    ((continuousOn_horizontalFlux κ hU smooth).mono hband)

private theorem bandSum_flux {h κ : ℝ} {pressure : ℂ → ℝ} (z : ℂ) :
    (upperRowPrimitive h z / h) * horizontalFlux κ pressure z =
      (onBand h (-h) 0 (bandPrimitive h (-5)) z * horizontalFlux κ pressure z +
        onBand h 0 h (bandPrimitive h 3) z * horizontalFlux κ pressure z) / (8 * h ^ 2 * h) := by
  unfold upperRowPrimitive
  ring

theorem integrable_upperRowPrimitive_div_mul_horizontalFlux {h κ : ℝ}
    {pressure : ℂ → ℝ} {U : Set ℂ} (hh : 0 < h) (hU : IsOpen U)
    (hbox : upperRowBox h ⊆ U) (smooth : ContDiffOn ℝ 1 pressure U) :
    Integrable (fun z => (upperRowPrimitive h z / h) * horizontalFlux κ pressure z) := by
  have lower := (closed_band_subset h (-h) 0 le_rfl hh.le).trans hbox
  have upper := (closed_band_subset h 0 h (by linarith) le_rfl).trans hbox
  simp_rw [bandSum_flux]
  exact ((band_flux_integrable (a := -5) (κ := κ) hU lower smooth).add
    (band_flux_integrable (a := 3) (κ := κ) hU upper smooth)).div_const _

/-- The physical row equals the volume interaction of the horizontal flux with
`upperRowPrimitive / h`. Smoothness is required only on an open neighbourhood of
the five squares. The horizontal integration by parts has no edge terms. -/
theorem integral_upperRowPrimitive_div_mul_horizontalFlux {h κ : ℝ}
    {pressure : ℂ → ℝ} {U : Set ℂ} (hh : 0 < h) (hU : IsOpen U)
    (hbox : upperRowBox h ⊆ U) (smooth : ContDiffOn ℝ 1 pressure U) :
    (∫ z, (upperRowPrimitive h z / h) * horizontalFlux κ pressure z) =
      κ / h * (upperNumerator (pressureMeans pressure h) / 8) := by
  have lower := (closed_band_subset h (-h) 0 le_rfl hh.le).trans hbox
  have upper := (closed_band_subset h 0 h (by linarith) le_rfl).trans hbox
  have lowerArea : Icc (-2 * h) 0 ×ℂ Icc (-h) 0 ⊆ U := fun _ hz =>
    lower ⟨Icc_subset_Icc le_rfl (by linarith : 0 ≤ 2 * h) hz.1, hz.2⟩
  have upperArea : Icc (-2 * h) 0 ×ℂ Icc 0 h ⊆ U := fun _ hz =>
    upper ⟨Icc_subset_Icc le_rfl (by linarith : 0 ≤ 2 * h) hz.1, hz.2⟩
  have coarseLower := rectangle_intervalIntegrable (by linarith : -2 * h ≤ 0)
    (by linarith : -h ≤ 0) (smooth.continuousOn.mono lowerArea)
  have coarseUpper := rectangle_intervalIntegrable (by linarith : -2 * h ≤ 0)
    hh.le (smooth.continuousOn.mono upperArea)
  simp_rw [bandSum_flux]
  rw [integral_div, integral_add (band_flux_integrable hU lower smooth)
    (band_flux_integrable hU upper smooth),
    integral_primitive_band hh (by linarith : -h ≤ 0) hU lower smooth,
    integral_primitive_band hh hh.le hU upper smooth]
  simp only [pressureMeans, upperNumerator, onFiveSquares]
  rw [← intervalIntegral.integral_add_adjacent_intervals coarseLower coarseUpper]
  field_simp [hh.ne']
  ring

end

end Navier.HangingFaceFlux
