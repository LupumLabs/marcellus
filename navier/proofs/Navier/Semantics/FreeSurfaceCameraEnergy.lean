import Navier.Semantics.FreeSurfaceCameraMeasure
import Navier.Semantics.FreeSurfaceGlobalEnergy

/-! Camera L2 fields completed from actual finite physical gradients. -/

namespace Navier.Semantics.FreeSurfaceCamera

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceModeIndex
open FreeSurfaceModeStateSpace FreeSurfaceGlobalStateSpace FreeSurfaceGlobalEvolution
open scoped Topology NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem integral_norm_sq_toLp {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure A} {f : A → E} (hf : MemLp f 2 μ) :
    (∫ z, ‖f z‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

theorem l2_norm_sq {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure A} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  simpa only [Lp.toLp_coeFn] using (integral_norm_sq_toLp (Lp.memLp f)).symm

def clip (a b t : ℝ) : ℝ := max a (min b t)

theorem clip_inside {a b : ℝ} (ordered : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le ordered (min_le_left _ _)⟩

theorem clip_eq {a b t : ℝ} (inside : t ∈ Icc a b) : clip a b t = t := by
  simp only [clip, min_eq_right inside.2, max_eq_right inside.1]

theorem clip_continuous (a b : ℝ) : Continuous (clip a b) := by unfold clip; fun_prop

def clippedTrace {p : Point} {a b : ℝ} {f : FreeSurfaceGlobalTraction.Input p a b}
    {initial : State p} (solution : Solution f initial) : ℝ → State p :=
  fun t => solution.trace (clip a b t)

theorem clippedTrace_continuous {p : Point} {a b : ℝ} (ordered : a ≤ b)
    {f : FreeSurfaceGlobalTraction.Input p a b} {initial : State p} (solution : Solution f initial) :
    Continuous (clippedTrace solution) :=
  solution.continuous.comp_continuous (clip_continuous a b) (clip_inside ordered)

theorem clippedTrace_eq {p : Point} {a b t : ℝ}
    {f : FreeSurfaceGlobalTraction.Input p a b} {initial : State p} (solution : Solution f initial)
    (inside : t ∈ Icc a b) : clippedTrace solution t = solution.trace t := by
  simp only [clippedTrace, clip_eq inside]

theorem finiteGradient_joint_continuous (p : Point) (s : Finset Index)
    {U : ℝ → State p} (hU : Continuous U) :
    Continuous (fun z : ℝ × Horizontal => finiteGradient p s (U z.1) z.2) := by
  simp only [finiteGradient_eq_sum, Finset.sum_apply]
  apply continuous_finsetSum
  intro i _
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro j
  have coefficient := (physicalHeight p (frequency i)).continuous.comp
    ((coordinate p i).continuous.comp (hU.comp (continuous_fst : Continuous (Prod.fst : ℝ × Horizontal → ℝ))))
  fin_cases j <;>
    simp only [FreeSurfaceHorizontalRealization.slope, directionFactor, angle,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop

theorem finiteGradient_sub (p : Point) (s : Finset Index) (x y : State p) :
    finiteGradient p s (x - y) = finiteGradient p s x - finiteGradient p s y := by
  simp only [finiteGradient_eq_sum, lp.coeFn_sub, Pi.sub_apply, map_sub]
  have subGradient (i : Index) (v w : PhaseVector) :
      gradient i.1 (v - w) = gradient i.1 v - gradient i.1 w := by
    rw [sub_eq_add_neg, gradient_add, ← neg_one_smul ℝ w, gradient_smul]
    simp only [neg_one_smul, sub_eq_add_neg]
  simp only [subGradient, Finset.sum_sub_distrib]

section Completion
variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (c : Camera Ω a b) (p : Point)

def finiteField (s : Finset Index) (U : ℝ → State p) : ℝ × Horizontal → SlopeVector :=
  fun z => finiteGradient p s (U z.1) z.2

theorem finiteField_memLp (s : Finset Index) {U : ℝ → State p} (hU : Continuous U) :
    MemLp (finiteField p s U) 2 c.product := by
  have continuous := finiteGradient_joint_continuous p s hU
  obtain ⟨C, bound⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : Horizontal))
    (b := fun _ => period))).exists_bound_of_continuousOn continuous.continuousOn
  apply MemLp.of_bound continuous.aestronglyMeasurable C
  filter_upwards [c.product_inside] with z hz
  exact bound z hz

def finiteProduct (s : Finset Index) {U : ℝ → State p} (hU : Continuous U) :
    Lp SlopeVector 2 c.product := (finiteField_memLp c p s hU).toLp (finiteField p s U)

theorem product_norm_sq {F : ℝ × Horizontal → SlopeVector} (hF : MemLp F 2 c.product)
    (g : ℝ → SlopeL2)
    (sections : ∀ t, ∃ h : MemLp (fun x => F (t, x)) 2 area,
      h.toLp (fun x => F (t, x)) = g t) :
    ‖hF.toLp F‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂c.weightedTime := by
  rw [← integral_norm_sq_toLp hF]
  have integrable := (memLp_two_iff_integrable_sq_norm hF.1).mp hF
  change (∫ z, ‖F z‖ ^ 2 ∂c.weightedTime.prod area) = _
  rw [integral_prod _ integrable]
  apply integral_congr_ae
  filter_upwards with t
  obtain ⟨h, equal⟩ := sections t
  exact (integral_norm_sq_toLp h).trans (congrArg (fun z : SlopeL2 => ‖z‖ ^ 2) equal)

theorem finiteProduct_norm_sq (s : Finset Index) {U : ℝ → State p} (hU : Continuous U) :
    ‖finiteProduct c p s hU‖ ^ 2 =
      ∫ t, ‖slopeL2 p (truncate s (U t))‖ ^ 2 ∂c.weightedTime := by
  apply product_norm_sq
  intro t
  exact ⟨continuous_memLp (finiteGradient_continuous p s (U t)), (slopeL2_finite p s (U t)).symm⟩

theorem finiteProduct_sub_norm_sq (s r : Finset Index) {U : ℝ → State p} (hU : Continuous U) :
    ‖finiteProduct c p s hU - finiteProduct c p r hU‖ ^ 2 =
      ∫ t, ‖slopeL2 p (truncate s (U t)) - slopeL2 p (truncate r (U t))‖ ^ 2 ∂c.weightedTime := by
  let hs := finiteField_memLp c p s hU
  let hr := finiteField_memLp c p r hU
  change ‖(hs.sub hr).toLp (finiteField p s U - finiteField p r U)‖ ^ 2 = _
  apply product_norm_sq
  intro t
  let ht := (continuous_memLp (finiteGradient_continuous p s (U t))).sub
    (continuous_memLp (finiteGradient_continuous p r (U t)))
  refine ⟨ht, ?_⟩
  change toL2 (finiteGradient p s (U t)) (finiteGradient_continuous p s (U t)) -
    toL2 (finiteGradient p r (U t)) (finiteGradient_continuous p r (U t)) = _
  rw [← slopeL2_finite, ← slopeL2_finite]

theorem norm_squared_integrable {E : Type*} [NormedAddCommGroup E]
    {U : ℝ → E} (hU : Continuous U) :
    Integrable (fun t => ‖U t‖ ^ 2) c.weightedTime := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
  apply (integrable_const (C ^ 2)).mono' (hU.norm.pow 2).aestronglyMeasurable
  filter_upwards [c.weightedTime_inside] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (bound t ht) 2

theorem truncate_norm_le (s : Finset Index) (x : State p) : ‖truncate s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  rw [truncate_apply]
  split_ifs <;> simp only [le_rfl, norm_zero, norm_nonneg]

theorem finiteProduct_energy_bound (s : Finset Index) {U : ℝ → State p} (hU : Continuous U) :
    ‖finiteProduct c p s hU‖ ^ 2 ≤
      (∫ t, ‖U t‖ ^ 2 ∂c.weightedTime) / p.1.surfaceTension := by
  rw [finiteProduct_norm_sq, ← integral_div]
  have hs : Integrable (fun t => ‖slopeL2 p (truncate s (U t))‖ ^ 2) c.weightedTime := by
    have hf := (memLp_two_iff_integrable_sq_norm (finiteField_memLp c p s hU).1).mp
      (finiteField_memLp c p s hU)
    have inner := hf.integral_prod_left
    apply inner.congr
    filter_upwards with t
    simp only [finiteField]
    exact integral_norm_sq_toLp (continuous_memLp (finiteGradient_continuous p s (U t))) |>.trans
      (congrArg (fun z : SlopeL2 => ‖z‖ ^ 2) (slopeL2_finite p s (U t)).symm)
  apply integral_mono hs ((norm_squared_integrable c hU).div_const _)
  intro t
  exact (slopeL2_energy_bound p _).trans (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (truncate_norm_le p s (U t)))
    (tension_pos p).le)

theorem truncate_continuous (s : Finset Index) : Continuous (truncate s : State p → State p) := by
  unfold truncate
  apply continuous_finsetSum
  intro i _
  exact (lp.singleContinuousLinearMap ℝ (fun i => X p (frequency i)) 2 i).continuous.comp
    (coordinate p i).continuous

private theorem finiteProduct_cauchy {U : ℝ → State p} (hU : Continuous U)
    (heads : TendstoUniformlyOn (fun s t => slopeL2 p (truncate s (U t)))
      (fun t => slopeL2 p (U t)) atTop (Icc a b)) :
    CauchySeq (fun s => finiteProduct c p s hU) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  let C := c.weightedTime.real univ + 1
  have Cpos : 0 < C := by dsimp [C]; positivity
  have Cge : c.weightedTime.real univ ≤ C ^ 2 := by
    have h := ENNReal.toReal_nonneg (a := c.weightedTime univ)
    dsimp [C]
    nlinarith
  obtain ⟨s, hs⟩ := Metric.uniformCauchySeqOn_iff.mp heads.uniformCauchySeqOn
    (ε / (2 * C)) (by positivity)
  refine ⟨s, fun r hr q hq => ?_⟩
  have scalar := norm_squared_integrable c
    (((slopeL2 p).continuous.comp ((truncate_continuous p r).comp hU)).sub
      ((slopeL2 p).continuous.comp ((truncate_continuous p q).comp hU)))
  have bound : ‖finiteProduct c p r hU - finiteProduct c p q hU‖ ^ 2 ≤
      (ε / (2 * C)) ^ 2 * c.weightedTime.real univ := by
    rw [finiteProduct_sub_norm_sq]
    calc
      _ ≤ ∫ _ : ℝ, (ε / (2 * C)) ^ 2 ∂c.weightedTime := by
        apply integral_mono_ae scalar (integrable_const _)
        filter_upwards [c.weightedTime_inside] with t ht
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        simpa only [dist_eq_norm, Function.comp_apply] using (hs r hr q hq t ht).le
      _ = _ := by simp only [integral_const, smul_eq_mul, mul_comm]
  have close : ‖finiteProduct c p r hU - finiteProduct c p q hU‖ ^ 2 ≤ ε ^ 2 / 4 := by
    apply bound.trans
    calc
      _ ≤ (ε / (2 * C)) ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left Cge (sq_nonneg _)
      _ = ε ^ 2 / 4 := by field_simp; ring
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (finiteProduct c p r hU - finiteProduct c p q hU)]

private theorem product_limit_exists {U : ℝ → State p} (hU : Continuous U)
    (heads : TendstoUniformlyOn (fun s t => slopeL2 p (truncate s (U t)))
      (fun t => slopeL2 p (U t)) atTop (Icc a b)) :
    ∃ g : Lp SlopeVector 2 c.product, Tendsto (fun s => finiteProduct c p s hU) atTop (𝓝 g) :=
  cauchySeq_tendsto_of_complete (finiteProduct_cauchy c p hU heads)

end Completion

section ActualSolution
variable {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
variable (c : Camera Ω a b) (ordered : a < b)
variable {f : FreeSurfaceGlobalTraction.Input p a b} {initial : State p}
variable (solution : Solution f initial)

include ordered in
theorem clipped_heads_uniform :
    TendstoUniformlyOn
      (fun s t => slopeL2 p (truncate s (clippedTrace solution t)))
      (fun t => slopeL2 p (clippedTrace solution t)) atTop (Icc a b) := by
  apply (slopeL2 p).uniformContinuous.comp_tendstoUniformlyOn
  apply uniform_truncation (Icc a b) (clippedTrace solution) (stateBudget_summable f initial)
  intro t _ i
  exact uniform_coordinate_bound ordered solution _ (clip_inside ordered.le t) i

def productSlope : Lp SlopeVector 2 c.product :=
  (product_limit_exists c p (clippedTrace_continuous ordered.le solution)
    (clipped_heads_uniform ordered solution)).choose

theorem finite_product_converges :
    Tendsto (fun s => finiteProduct c p s (clippedTrace_continuous ordered.le solution)) atTop
      (𝓝 (productSlope c ordered solution)) :=
  (product_limit_exists c p (clippedTrace_continuous ordered.le solution)
    (clipped_heads_uniform ordered solution)).choose_spec

theorem productSlope_energy_bound :
    ‖productSlope c ordered solution‖ ^ 2 ≤
      (∫ t, (c.beta t : ℝ) * ‖solution.trace t‖ ^ 2 ∂c.timeMarginal) /
        p.1.surfaceTension := by
  have limit := (finite_product_converges c ordered solution).norm.pow 2
  have bound := le_of_tendsto limit (Eventually.of_forall
    (fun s => finiteProduct_energy_bound c p s (clippedTrace_continuous ordered.le solution)))
  apply bound.trans_eq
  rw [c.weightedTime_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [c.time_inside_ae] with t ht
  rw [clippedTrace_eq solution ht]

def sampleSlope (v : Coverage c) : Lp SlopeVector 2 v.retained :=
  sample c v (productSlope c ordered solution)

theorem sampleSlope_energy_bound (v : Coverage c) :
    ‖sampleSlope c ordered solution v‖ ^ 2 ≤
      (∫ t, (c.beta t : ℝ) * ‖solution.trace t‖ ^ 2 ∂c.timeMarginal) /
        p.1.surfaceTension :=
  ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (sample_norm c v _)).trans (productSlope_energy_bound c ordered solution)

theorem finite_sample_converges (v : Coverage c) :
    Tendsto (fun s => sample c v (finiteProduct c p s (clippedTrace_continuous ordered.le solution)))
      atTop (𝓝 (sampleSlope c ordered solution v)) :=
  (sample c v).continuous.continuousAt.tendsto.comp (finite_product_converges c ordered solution)

/-- The completed product field has the actual physical L2 slope as almost every time section. -/
theorem productSlope_sections :
    ∀ᵐ t ∂c.weightedTime, ∃ h : MemLp (fun x => productSlope c ordered solution (t, x)) 2 area,
      h.toLp (fun x => productSlope c ordered solution (t, x)) = slopeL2 p (solution.trace t) := by
  let F := productSlope c ordered solution
  obtain ⟨ns, cofinal, pointwise⟩ := (tendstoInMeasure_of_tendsto_Lp
    (finite_product_converges c ordered solution)).exists_seq_tendsto_ae'
  have literal : ∀ᵐ z ∂c.product, ∀ n : ℕ,
      finiteProduct c p (ns n) (clippedTrace_continuous ordered.le solution) z =
        finiteField p (ns n) (clippedTrace solution) z :=
    eventually_countable_forall.mpr (fun n => MemLp.coeFn_toLp
      (finiteField_memLp c p (ns n) (clippedTrace_continuous ordered.le solution)))
  have integrable := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have fibres := integrable.prod_right_ae
  filter_upwards [Measure.ae_ae_of_ae_prod pointwise, Measure.ae_ae_of_ae_prod literal,
    fibres, c.weightedTime_inside] with t ht hl hi inside
  have sectionMeasurable : StronglyMeasurable (fun x => F (t, x)) :=
    (Lp.stronglyMeasurable F).comp_measurable measurable_prodMk_left
  have hF : MemLp (fun x => F (t, x)) 2 area :=
    (memLp_two_iff_integrable_sq_norm sectionMeasurable.aestronglyMeasurable).mpr hi
  refine ⟨hF, ?_⟩
  have rawPointwise : ∀ᵐ x ∂area,
      Tendsto (fun n => finiteGradient p (ns n) (clippedTrace solution t) x) atTop (𝓝 (F (t, x))) := by
    filter_upwards [ht, hl] with x hx equal
    exact hx.congr' (Eventually.of_forall (fun n => equal n))
  have measureLimit := tendstoInMeasure_of_tendsto_ae
    (fun n => (finiteGradient_continuous p (ns n) (clippedTrace solution t)).aestronglyMeasurable)
    rawPointwise
  have physicalLimit := tendstoInMeasure_of_tendsto_Lp
    ((slope_head_converges p (clippedTrace solution t)).comp cofinal)
  have physicalRaw := physicalLimit.congr
    (fun n => toL2_ae (finiteGradient p (ns n) (clippedTrace solution t))
      (finiteGradient_continuous p (ns n) (clippedTrace solution t))) EventuallyEq.rfl
  apply Lp.ext
  filter_upwards [hF.coeFn_toLp, tendstoInMeasure_ae_unique measureLimit physicalRaw] with x hx hy
  rw [clippedTrace_eq solution inside] at hy
  exact hx.trans hy

theorem productSlope_norm_sq :
    ‖productSlope c ordered solution‖ ^ 2 =
      ∫ t, ‖slopeL2 p (solution.trace t)‖ ^ 2 ∂c.weightedTime := by
  rw [l2_norm_sq]
  have integrable := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (productSlope c ordered solution))).mp (Lp.memLp _)
  change (∫ z, ‖productSlope c ordered solution z‖ ^ 2 ∂c.weightedTime.prod area) = _
  rw [integral_prod _ integrable]
  apply integral_congr_ae
  filter_upwards [productSlope_sections c ordered solution] with t ht
  obtain ⟨h, equal⟩ := ht
  exact (integral_norm_sq_toLp h).trans (congrArg (fun z : SlopeL2 => ‖z‖ ^ 2) equal)

include ordered in
theorem representative_memLp {G : ℝ × Horizontal → SlopeVector}
    (hG : AEStronglyMeasurable G c.product)
    (sections : ∀ᵐ t ∂c.timeMarginal, ∃ h : MemLp (fun x => G (t, x)) 2 area,
      h.toLp (fun x => G (t, x)) = slopeL2 p (solution.trace t)) : MemLp G 2 c.product := by
  have weightedSections := (withDensity_absolutelyContinuous c.timeMarginal
    (fun t => (c.beta t : ℝ≥0∞))).ae_le sections
  have physicalIntegrable : Integrable (fun t => ‖slopeL2 p (solution.trace t)‖ ^ 2)
      c.weightedTime := by
    apply (norm_squared_integrable c ((slopeL2 p).continuous.comp
      (clippedTrace_continuous ordered.le solution))).congr
    filter_upwards [c.weightedTime_inside] with t ht
    simp only [Function.comp_apply, clippedTrace_eq solution ht]
  apply (memLp_two_iff_integrable_sq_norm hG).mpr
  apply (integrable_prod_iff (hG.norm.pow 2)).mpr
  constructor
  · filter_upwards [weightedSections] with t ht
    exact (memLp_two_iff_integrable_sq_norm ht.choose.1).mp ht.choose
  · apply physicalIntegrable.congr
    filter_upwards [weightedSections] with t ht
    change ‖slopeL2 p (solution.trace t)‖ ^ 2 = ∫ x, |‖G (t, x)‖ ^ 2| ∂area
    simp only [abs_pow, abs_norm]
    exact (congrArg (fun z : SlopeL2 => ‖z‖ ^ 2) ht.choose_spec.symm).trans
      (integral_norm_sq_toLp ht.choose).symm

theorem productSlope_representative_independent {G : ℝ × Horizontal → SlopeVector}
    (hG : MemLp G 2 c.product)
    (sections : ∀ᵐ t ∂c.weightedTime, ∃ h : MemLp (fun x => G (t, x)) 2 area,
      h.toLp (fun x => G (t, x)) = slopeL2 p (solution.trace t)) :
    hG.toLp G = productSlope c ordered solution := by
  apply Lp.ext
  have sectionEqual : ∀ᵐ t ∂c.weightedTime,
      (fun x => G (t, x)) =ᵐ[area] fun x => productSlope c ordered solution (t, x) := by
    filter_upwards [sections, productSlope_sections c ordered solution] with t ht hf
    obtain ⟨hg, eg⟩ := ht
    obtain ⟨hh, eh⟩ := hf
    exact (MemLp.toLp_eq_toLp_iff hg hh).mp (eg.trans eh.symm)
  have equal : G =ᵐ[c.product] productSlope c ordered solution := by
    have mkSections := Measure.ae_ae_of_ae_prod hG.1.ae_eq_mk
    have measurableEqual : MeasurableSet {z | hG.1.mk G z = productSlope c ordered solution z} :=
      measurableSet_eq_fun hG.1.stronglyMeasurable_mk.measurable
        (Lp.stronglyMeasurable _).measurable
    have mkEqual := (Measure.ae_prod_iff_ae_ae (μ := c.weightedTime) (ν := area) measurableEqual).mpr (by
      filter_upwards [sectionEqual, mkSections] with t ht hm
      filter_upwards [ht, hm] with x hx hy
      exact hy.symm.trans hx)
    exact hG.1.ae_eq_mk.trans mkEqual
  exact hG.coeFn_toLp.trans equal

theorem sampleSlope_representative_independent {G : ℝ × Horizontal → SlopeVector}
    (hG : MemLp G 2 c.product)
    (sections : ∀ᵐ t ∂c.timeMarginal, ∃ h : MemLp (fun x => G (t, x)) 2 area,
      h.toLp (fun x => G (t, x)) = slopeL2 p (solution.trace t)) (v : Coverage c) :
    sample c v (hG.toLp G) = sampleSlope c ordered solution v := by
  rw [productSlope_representative_independent c ordered solution hG
    ((withDensity_absolutelyContinuous _ _).ae_le sections)]
  rfl

include ordered in
theorem rawFinite_memLp (v : Coverage c) (s : Finset Index) :
    MemLp (fun z => finiteGradient p s (solution.trace (c.time z)) (c.hit z)) 2 v.retained := by
  have hf := (((finiteField_memLp c p s (clippedTrace_continuous ordered.le solution)).mono_measure c.density_le).comp_measurePreserving c.joint_preserving).mono_measure v.le_original
  refine MemLp.ae_eq ?_ hf
  filter_upwards [(ae_mono v.le_original) c.time_inside] with z hz
  simp only [Function.comp_apply, finiteField, clippedTrace_eq solution hz]

def finiteSample (v : Coverage c) (s : Finset Index) : Lp SlopeVector 2 v.retained :=
  (rawFinite_memLp c ordered solution v s).toLp
    (fun z => finiteGradient p s (solution.trace (c.time z)) (c.hit z))

theorem finiteSample_eq (v : Coverage c) (s : Finset Index) :
    finiteSample c ordered solution v s =
      sample c v (finiteProduct c p s (clippedTrace_continuous ordered.le solution)) := by
  rw [finiteProduct, sample_toLp]
  apply MemLp.toLp_congr
  filter_upwards [(ae_mono v.le_original) c.time_inside] with z hz
  simp only [finiteField, clippedTrace_eq solution hz]

theorem actual_finite_sample_converges (v : Coverage c) :
    Tendsto (finiteSample c ordered solution v) atTop (𝓝 (sampleSlope c ordered solution v)) :=
  (finite_sample_converges c ordered solution v).congr'
    (Eventually.of_forall (fun s => (finiteSample_eq c ordered solution v s).symm))

end ActualSolution

section Comparison
variable {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
variable (c : Camera Ω a b) (ordered : a < b)
variable {f g : FreeSurfaceGlobalTraction.Input p a b} {initial other : State p}
variable (u : Solution f initial) (v : Solution g other)

theorem finiteProduct_difference (s : Finset Index) :
    finiteProduct c p s (clippedTrace_continuous ordered.le
      (FreeSurfaceGlobalEnergy.differenceSolution u v)) =
      finiteProduct c p s (clippedTrace_continuous ordered.le u) -
        finiteProduct c p s (clippedTrace_continuous ordered.le v) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (finiteField_memLp c p s
    (clippedTrace_continuous ordered.le (FreeSurfaceGlobalEnergy.differenceSolution u v))),
    MemLp.coeFn_toLp (finiteField_memLp c p s (clippedTrace_continuous ordered.le u)),
    MemLp.coeFn_toLp (finiteField_memLp c p s (clippedTrace_continuous ordered.le v)),
    Lp.coeFn_sub (finiteProduct c p s (clippedTrace_continuous ordered.le u))
      (finiteProduct c p s (clippedTrace_continuous ordered.le v))] with z hdiff hu hv hsub
  simp only [finiteProduct] at hsub ⊢
  rw [hdiff, hsub]
  simp only [Pi.sub_apply]
  rw [hu, hv]
  exact congrFun (finiteGradient_sub p s _ _) z.2

theorem productSlope_difference :
    productSlope c ordered (FreeSurfaceGlobalEnergy.differenceSolution u v) =
      productSlope c ordered u - productSlope c ordered v := by
  apply tendsto_nhds_unique (finite_product_converges c ordered
    (FreeSurfaceGlobalEnergy.differenceSolution u v))
  exact ((finite_product_converges c ordered u).sub (finite_product_converges c ordered v)).congr'
    (Eventually.of_forall (fun s => (finiteProduct_difference c ordered u v s).symm))

theorem sampleSlope_difference (coverage : Coverage c) :
    sampleSlope c ordered (FreeSurfaceGlobalEnergy.differenceSolution u v) coverage =
      sampleSlope c ordered u coverage - sampleSlope c ordered v coverage := by
  change sample c coverage (productSlope c ordered (FreeSurfaceGlobalEnergy.differenceSolution u v)) = _
  rw [productSlope_difference, map_sub]
  rfl

def E2 (coverage : Coverage c) : ℝ :=
  ‖sampleSlope c ordered u coverage - sampleSlope c ordered v coverage‖ ^ 2 / c.mass

def E1 (coverage : Coverage c) : ℝ :=
  (∫ z, ‖(sampleSlope c ordered u coverage - sampleSlope c ordered v coverage) z‖ ∂coverage.retained) /
    c.mass

theorem sampleSlope_restrict (coverage : Coverage c) :
    sampleSlope c ordered u coverage - sampleSlope c ordered v coverage =
      restrictL2 coverage.le_original
        (sampleSlope c ordered u (Coverage.full c) - sampleSlope c ordered v (Coverage.full c)) := by
  change sample c coverage _ - sample c coverage _ = _
  rw [sample_restrict c coverage (productSlope c ordered u),
    sample_restrict c coverage (productSlope c ordered v)]
  exact (map_sub (restrictL2 coverage.le_original) _ _).symm

theorem E2_original_representative (coverage : Coverage c) :
    E2 c ordered u v coverage =
      (∫ z, ‖(sampleSlope c ordered u (Coverage.full c) -
        sampleSlope c ordered v (Coverage.full c)) z‖ ^ 2 ∂coverage.retained) / c.mass := by
  rw [E2, sampleSlope_restrict, l2_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [restrictL2_ae coverage.le_original
    (sampleSlope c ordered u (Coverage.full c) - sampleSlope c ordered v (Coverage.full c))] with z hz
  exact congrArg (fun z : SlopeVector => ‖z‖ ^ 2) hz

theorem E1_original_representative (coverage : Coverage c) :
    E1 c ordered u v coverage =
      (∫ z, ‖(sampleSlope c ordered u (Coverage.full c) -
        sampleSlope c ordered v (Coverage.full c)) z‖ ∂coverage.retained) / c.mass := by
  rw [E1, sampleSlope_restrict]
  congr 1
  apply integral_congr_ae
  filter_upwards [restrictL2_ae coverage.le_original
    (sampleSlope c ordered u (Coverage.full c) - sampleSlope c ordered v (Coverage.full c))] with z hz
  exact congrArg (fun z : SlopeVector => ‖z‖) hz

theorem E2_weighted_time (coverage : Coverage c) :
    E2 c ordered u v coverage ≤
      (1 / (c.mass * p.1.surfaceTension)) *
        ∫ t, (c.beta t : ℝ) * ‖u.trace t - v.trace t‖ ^ 2 ∂c.timeMarginal := by
  have bound := sampleSlope_energy_bound c ordered
    (FreeSurfaceGlobalEnergy.differenceSolution u v) coverage
  rw [sampleSlope_difference] at bound
  apply (div_le_div_of_nonneg_right bound c.mass_pos.le).trans_eq
  change ((∫ t, (c.beta t : ℝ) * ‖u.trace t - v.trace t‖ ^ 2 ∂c.timeMarginal) /
    p.1.surfaceTension) / c.mass = _
  ring

theorem E2_nonnegative (coverage : Coverage c) : 0 ≤ E2 c ordered u v coverage :=
  div_nonneg (sq_nonneg _) c.mass_pos.le

theorem E1_nonnegative (coverage : Coverage c) : 0 ≤ E1 c ordered u v coverage :=
  div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) c.mass_pos.le

theorem E1_sq_le_retained_E2 (coverage : Coverage c) :
    E1 c ordered u v coverage ^ 2 ≤ coverage.fraction * E2 c ordered u v coverage := by
  let d := sampleSlope c ordered u coverage - sampleSlope c ordered v coverage
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : Ω => zero_le_one))
    (Eventually.of_forall (fun z => norm_nonneg (d z)))
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp _ 2 coverage.retained))
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp d).norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow, ← l2_norm_sq d] at holder
  have square := (sq_le_sq₀ (integral_nonneg (fun z => norm_nonneg (d z)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr holder
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ coverage.retained.real univ by positivity),
    Real.sq_sqrt (sq_nonneg _)] at square
  change ((∫ z, ‖d z‖ ∂coverage.retained) / c.mass) ^ 2 ≤
    (coverage.retained.real univ / c.mass) * (‖d‖ ^ 2 / c.mass)
  rw [div_pow]
  apply (div_le_div_of_nonneg_right square (sq_nonneg c.mass)).trans_eq
  ring

end Comparison

end
end Navier.Semantics.FreeSurfaceCamera
