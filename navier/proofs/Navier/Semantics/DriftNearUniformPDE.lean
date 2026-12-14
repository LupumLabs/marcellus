import Navier.Semantics.DriftNearUniformPhysical
import Mathlib.MeasureTheory.Integral.Prod

/-! The original smooth divergence equation supplies the cumulative profile
and the flux derivative at the absorbing bed. -/

namespace Navier.Semantics.DriftNearUniformPDE

open Set MeasureTheory
open DriftNearUniformPhysical (cumulative SmoothPhysicalCumulative)

set_option autoImplicit false

noncomputable section

/-- The actual diffusion flux in the inward depth coordinate. -/
def flux (K Uy : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := K t y * Uy t y

/-- Strong conservative evolution on the from-rest slab. All boundary
derivatives and the terminal time derivative are from within the slab. -/
structure SmoothConservative (h T : ℝ) (U Ut Uy K : ℝ → ℝ → ℝ) (q : ℝ → ℝ) : Prop where
  velocity : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Icc 0 T ×ˢ Icc 0 h)
  rate : ContinuousOn (fun p : ℝ × ℝ => Ut p.1 p.2) (Icc 0 T ×ˢ Icc 0 h)
  continuousFlux : ContinuousOn (fun p : ℝ × ℝ => flux K Uy p.1 p.2) (Icc 0 T ×ˢ Icc 0 h)
  initial : ∀ y ∈ Icc 0 h, U 0 y = 0
  bed : ∀ t ∈ Icc 0 T, U t h = 0
  timeDeriv : ∀ t ∈ Ioc 0 T, ∀ y ∈ Icc 0 h,
    HasDerivWithinAt (fun s => U s y) (Ut t y) (Icc 0 T) t
  depthDeriv : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h,
    HasDerivWithinAt (U t) (Uy t y) (Icc 0 h) y
  surface : ∀ t ∈ Ioc 0 T, flux K Uy t 0 = -q t
  equation : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (flux K Uy t) (Ut t y) y

private theorem continuous_time_slice {T h : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    {y : ℝ} (hy : y ∈ Icc 0 h) : ContinuousOn (fun t => F t y) (Icc 0 T) :=
  continuous.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hy⟩)

private theorem continuous_depth_slice {T h : ℝ} {F : ℝ → ℝ → ℝ}
    (continuous : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (F t) (Icc 0 h) :=
  continuous.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht, hy⟩)

private theorem continuous_cumulative {T h : ℝ} {F : ℝ → ℝ → ℝ}
    (horizon : 0 ≤ T) (depth : 0 ≤ h)
    (continuous : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 T ×ˢ Icc 0 h)) :
    ContinuousOn (fun p : ℝ × ℝ => cumulative F p.1 p.2) (Icc 0 T ×ˢ Icc 0 h) := by
  let clip (b x : ℝ) := max 0 (min x b)
  have clipMem {b : ℝ} (nonnegative : 0 ≤ b) (x : ℝ) : clip b x ∈ Icc 0 b :=
    ⟨le_max_left _ _, max_le nonnegative (min_le_right _ _)⟩
  have clipId {b x : ℝ} (inside : x ∈ Icc 0 b) : clip b x = x := by
    simp only [clip, min_eq_left inside.2, max_eq_right inside.1]
  let extension (t y : ℝ) := F (clip T t) (clip h y)
  have extensionContinuous : Continuous (Function.uncurry extension) :=
    continuous.comp_continuous
      ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
        (continuous_const.max (continuous_snd.min continuous_const)))
      (fun p => ⟨clipMem horizon p.1, clipMem depth p.2⟩)
  have integralContinuous : Continuous (fun p : ℝ × ℝ => cumulative extension p.1 p.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous extensionContinuous
  apply integralContinuous.continuousOn.congr
  intro p hp
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hp.2.1] at hz
  exact (show F p.1 z = F (clip T p.1) (clip h z) by
    rw [clipId hp.1, clipId ⟨hz.1, hz.2.trans hp.2.2⟩])

private theorem velocity_eq_time_integral {h T : ℝ} {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    {t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc 0 h) :
    U t y = ∫ s in (0 : ℝ)..t, Ut s y := by
  have subset : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have velocity := (continuous_time_slice solution.velocity hy).mono subset
  have rate := ((continuous_time_slice solution.rate hy).mono subset).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have timeDerivative (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt (fun s => U s y) (Ut r y) r :=
    (solution.timeDeriv r ⟨hr.1, hr.2.le.trans ht.2⟩ y hy).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 velocity timeDerivative rate
  simpa only [solution.initial y hy, sub_zero] using integral.symm

private theorem cumulative_eq_time_integral {h T : ℝ} {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    {t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc 0 h) :
    cumulative U t y = ∫ s in (0 : ℝ)..t, cumulative Ut s y := by
  have product : Integrable (Function.uncurry Ut)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 y))) := by
    rw [Measure.prod_restrict]
    obtain continuous := solution.rate.mono
      (prod_mono (Icc_subset_Icc_right ht.2) (Icc_subset_Icc_right hy.2))
    exact (continuous.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc
    cumulative U t y = ∫ z in (0 : ℝ)..y, (∫ s in (0 : ℝ)..t, Ut s z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hy.1] at hz
      exact velocity_eq_time_integral solution ht ⟨hz.1, hz.2.trans hy.2⟩
    _ = _ := by
      simpa only [cumulative, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hy.1]
        using (integral_integral_swap product).symm

/-- The derivative of the same cumulative integral is the integral of the
physical velocity derivative. The proof uses closed-slab continuity and Fubini. -/
theorem cumulative_time_derivative {h T : ℝ} {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    {t y : ℝ} (ht : t ∈ Ioc 0 T) (hy : y ∈ Icc 0 h) :
    HasDerivWithinAt (fun s => cumulative U s y) (cumulative Ut t y) (Icc 0 t) t := by
  have continuity := continuous_cumulative (ht.1.le.trans ht.2) (hy.1.trans hy.2) solution.rate
  have continuous := (continuous_time_slice continuity hy).mono (Icc_subset_Icc_right ht.2)
  have atEnd : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
  have : Fact (t ∈ Icc 0 t) := ⟨atEnd⟩
  have derivative :
      HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, cumulative Ut s y) (cumulative Ut t y) (Icc 0 t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (continuous.intervalIntegrable_of_Icc ht.1.le)
      (continuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (continuous t atEnd)
  exact derivative.congr_of_mem
    (fun r hr => cumulative_eq_time_integral solution ⟨hr.1, hr.2.trans ht.2⟩ hy) atEnd

/-- Integrating the actual divergence equation gives the original interior
flux minus the original surface flux, including at the bed. -/
theorem cumulative_flux_difference {h T : ℝ} {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q)
    {t y : ℝ} (ht : t ∈ Ioc 0 T) (hy : y ∈ Icc 0 h) :
    cumulative Ut t y = flux K Uy t y - flux K Uy t 0 := by
  have subset : Icc (0 : ℝ) y ⊆ Icc 0 h := Icc_subset_Icc_right hy.2
  have continuous := (continuous_depth_slice solution.continuousFlux ⟨ht.1.le, ht.2⟩).mono subset
  have rate := ((continuous_depth_slice solution.rate ⟨ht.1.le, ht.2⟩).mono subset).intervalIntegrable_of_Icc
    (μ := volume) hy.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 continuous
    (fun z hz => solution.equation t ht z ⟨hz.1, hz.2.trans_le hy.2⟩) rate

/-- The strong PDE and conormal trace supply the exact cumulative witness
used by physical clock normalization. -/
theorem to_physical {h T : ℝ} {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q) (depth : 0 ≤ h) (horizon : 0 ≤ T) :
    SmoothPhysicalCumulative h T U Uy (cumulative Ut) K q := by
  refine ⟨continuous_cumulative horizon depth solution.velocity,
    fun _ ht => continuous_depth_slice solution.velocity ht, solution.initial,
    fun t ht => solution.bed t ⟨ht.1.le, ht.2⟩,
    fun t ht y hy => cumulative_time_derivative solution ht ⟨hy.1.le, hy.2.le⟩, ?_, ?_, ?_⟩
  · intro t ht y hy
    exact (solution.depthDeriv t ⟨ht.1.le, ht.2⟩ y ⟨hy.1.le, hy.2.le⟩).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)
  · intro t ht
    exact ⟨solution.depthDeriv t ⟨ht.1.le, ht.2⟩ 0 ⟨le_rfl, depth⟩, solution.surface t ht⟩
  · intro _ ht _ hy
    exact cumulative_flux_difference solution ht ⟨hy.1.le, hy.2.le⟩

/-- The flux at rest has zero value on the entire closed depth interval. -/
theorem initial_flux_zero {h T : ℝ} {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q) (depth : 0 < h) (horizon : 0 ≤ T)
    {y : ℝ} (hy : y ∈ Icc 0 h) :
    flux K Uy 0 y = 0 := by
  have derivative : HasDerivWithinAt (U 0) 0 (Icc 0 h) y :=
    (hasDerivWithinAt_const y (Icc 0 h) (0 : ℝ)).congr_of_mem solution.initial hy
  have unique := uniqueDiffOn_Icc depth y hy
  have slope := ((solution.depthDeriv 0 ⟨le_rfl, horizon⟩ y hy).derivWithin unique).symm.trans
    (derivative.derivWithin unique)
  simp only [flux, slope, mul_zero]

/-- The no-slip bed forces the inward derivative of the actual diffusion
flux to vanish, by the one-sided fundamental theorem of calculus. -/
theorem flux_bed_derivative {h T : ℝ} {U Ut Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : SmoothConservative h T U Ut Uy K q) (depth : 0 < h)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt (flux K Uy t) 0 (Icc 0 h) h := by
  have timeClosed : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have atBed : h ∈ Icc 0 h := ⟨depth.le, le_rfl⟩
  have derivative : HasDerivWithinAt (fun r => U r h) 0 (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr_of_mem solution.bed timeClosed
  have unique := uniqueDiffOn_Icc (ht.1.trans_le ht.2) t timeClosed
  have atBedRate := ((solution.timeDeriv t ht h atBed).derivWithin unique).symm.trans
    (derivative.derivWithin unique)
  have continuous := continuous_depth_slice solution.rate timeClosed
  have : Fact (h ∈ Icc 0 h) := ⟨atBed⟩
  have primitive : HasDerivWithinAt (cumulative Ut t) (Ut t h) (Icc 0 h) h :=
    intervalIntegral.integral_hasDerivWithinAt_right (continuous.intervalIntegrable_of_Icc depth.le)
      (continuous.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc h) (continuous h atBed)
  rw [atBedRate] at primitive
  exact (primitive.add_const (flux K Uy t 0)).congr_of_mem (fun z hz => by
    rw [cumulative_flux_difference solution ht hz]
    ring) atBed

end
end Navier.Semantics.DriftNearUniformPDE

/-- info: 'Navier.Semantics.DriftNearUniformPDE.cumulative_time_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.cumulative_time_derivative

/-- info: 'Navier.Semantics.DriftNearUniformPDE.cumulative_flux_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.cumulative_flux_difference

/-- info: 'Navier.Semantics.DriftNearUniformPDE.to_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.to_physical

/-- info: 'Navier.Semantics.DriftNearUniformPDE.initial_flux_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.initial_flux_zero

/-- info: 'Navier.Semantics.DriftNearUniformPDE.flux_bed_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformPDE.flux_bed_derivative
