import Navier.Semantics.FreeSurfaceCameraEnergy
import Navier.Semantics.FreeSurfacePhysicalFourierWeakGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Atomic times, original-mass coverage and physical representative controls. -/

namespace Navier.Semantics.FreeSurfaceCameraRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceModeIndex
open FreeSurfaceModeStateSpace FreeSurfaceGlobalStateSpace FreeSurfaceGlobalEvolution FreeSurfaceCamera
open scoped Topology NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def productCamera {a b : ℝ} (τ : Measure ℝ) [IsFiniteMeasure τ]
    (positive : 0 < τ.real univ) (inside : ∀ᵐ t ∂τ, t ∈ Icc a b) : Camera (ℝ × Horizontal) a b where
  original := τ.prod area
  finite := inferInstance
  positive := by
    rw [← univ_prod_univ, measureReal_prod_prod]
    simpa only [probReal_univ, mul_one] using positive
  time := Prod.fst
  hit := Prod.snd
  time_measurable := measurable_fst
  hit_measurable := measurable_snd
  time_inside := measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually inside
  beta := fun _ => 1
  beta_measurable := measurable_const
  beta_integrable := integrable_const _
  density := by
    simp only [Prod.mk.eta, Measure.map_id', Measure.map_fst_prod, measure_univ, one_smul,
      ENNReal.coe_one, withDensity_const]
    exact le_rfl

theorem productCamera_marginal {a b : ℝ} (τ : Measure ℝ) [IsFiniteMeasure τ]
    (positive : 0 < τ.real univ) (inside : ∀ᵐ t ∂τ, t ∈ Icc a b) :
    (productCamera τ positive inside).timeMarginal = τ := by
  simp only [Camera.timeMarginal, productCamera, Measure.map_fst_prod, measure_univ, one_smul]

theorem productCamera_mass {a b : ℝ} (τ : Measure ℝ) [IsFiniteMeasure τ]
    (positive : 0 < τ.real univ) (inside : ∀ᵐ t ∂τ, t ∈ Icc a b) :
    (productCamera τ positive inside).mass = τ.real univ := by
  change (τ.prod area).real univ = τ.real univ
  rw [← univ_prod_univ, measureReal_prod_prod, probReal_univ (μ := area), mul_one]

theorem productCamera_weightedTime {a b : ℝ} (τ : Measure ℝ) [IsFiniteMeasure τ]
    (positive : 0 < τ.real univ) (inside : ∀ᵐ t ∂τ, t ∈ Icc a b) :
    (productCamera τ positive inside).weightedTime = τ := by
  rw [Camera.weightedTime, productCamera_marginal]
  simp only [productCamera, ENNReal.coe_one, withDensity_const, one_smul]

theorem productCamera_exact_density {a b : ℝ} (τ : Measure ℝ) [IsFiniteMeasure τ]
    (positive : 0 < τ.real univ) (inside : ∀ᵐ t ∂τ, t ∈ Icc a b) :
    (productCamera τ positive inside).joint = (productCamera τ positive inside).product := by
  simp only [Camera.joint, Camera.product, Camera.weightedTime, Camera.timeMarginal,
    productCamera, Prod.mk.eta, Measure.map_id', Measure.map_fst_prod, measure_univ, one_smul,
    ENNReal.coe_one, withDensity_const]

def oneTime {a b : ℝ} (t : ℝ) (inside : t ∈ Icc a b) : Camera (ℝ × Horizontal) a b :=
  productCamera (Measure.dirac t) (by simp) (by simpa using inside)

def twoTimes {a b : ℝ} (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Camera (ℝ × Horizontal) a b :=
  productCamera (Measure.dirac s + Measure.dirac t) (by norm_num [measureReal_def]) (by
    rw [ae_add_measure_iff]
    exact ⟨by simpa using hs, by simpa using ht⟩)

theorem atomic_time_weighted_comparison {p : Point} {a b : ℝ} (ordered : a < b)
    {f g : FreeSurfaceGlobalTraction.Input p a b} {x y : State p}
    (u : Solution f x) (v : Solution g y) (t : ℝ) (ht : t ∈ Icc a b) :
    E2 (oneTime t ht) ordered u v (Coverage.full _) ≤
      ‖u.trace t - v.trace t‖ ^ 2 / p.1.surfaceTension := by
  have bound := E2_weighted_time (oneTime t ht) ordered u v (Coverage.full _)
  simpa [oneTime, productCamera, Camera.mass, Camera.timeMarginal, div_eq_mul_inv,
    mul_comm] using bound

theorem two_atomic_times_weighted_comparison {p : Point} {a b : ℝ} (ordered : a < b)
    {f g : FreeSurfaceGlobalTraction.Input p a b} {x y : State p}
    (u : Solution f x) (v : Solution g y) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E2 (twoTimes s t hs ht) ordered u v (Coverage.full _) ≤
      (‖u.trace s - v.trace s‖ ^ 2 + ‖u.trace t - v.trace t‖ ^ 2) /
        (2 * p.1.surfaceTension) := by
  have bound := E2_weighted_time (twoTimes s t hs ht) ordered u v (Coverage.full _)
  have mass : (twoTimes s t hs ht).mass = 2 := by
    rw [twoTimes, productCamera_mass]
    norm_num [measureReal_def]
  have marginal : (twoTimes s t hs ht).timeMarginal = Measure.dirac s + Measure.dirac t :=
    productCamera_marginal _ _ _
  rw [mass, marginal] at bound
  have hsInt : Integrable (fun r => ((twoTimes s t hs ht).beta r : ℝ) *
      ‖u.trace r - v.trace r‖ ^ 2) (Measure.dirac s) := integrable_dirac (by finiteness)
  have htInt : Integrable (fun r => ((twoTimes s t hs ht).beta r : ℝ) *
      ‖u.trace r - v.trace r‖ ^ 2) (Measure.dirac t) := integrable_dirac (by finiteness)
  rw [integral_add_measure hsInt htInt] at bound
  simpa [twoTimes, productCamera, div_eq_mul_inv, mul_comm] using bound

def halfCoverage {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (c : Camera Ω a b) : Coverage c where
  retained := (1 / 2 : ℝ≥0∞) • c.original
  le_original := by
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (by norm_num)

theorem half_original_mass {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (c : Camera Ω a b) :
    (halfCoverage c).fraction = 1 / 2 ∧
    (Coverage.empty c).fraction = 0 := by
  constructor
  · simp only [Coverage.fraction, halfCoverage, measureReal_ennreal_smul_apply,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Camera.mass]
    field_simp [c.positive.ne']
  · simp [Coverage.fraction, Coverage.empty]

theorem zero_coverage_errors {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
    (c : Camera Ω a b) (ordered : a < b) {f g : FreeSurfaceGlobalTraction.Input p a b}
    {x y : State p} (u : Solution f x) (v : Solution g y) :
    E1 c ordered u v (Coverage.empty c) = 0 ∧ E2 c ordered u v (Coverage.empty c) = 0 := by
  constructor
  · simp [E1, Coverage.empty]
  · have zero : sampleSlope c ordered u (Coverage.empty c) -
        sampleSlope c ordered v (Coverage.empty c) = 0 := by
      apply Lp.ext
      change _ =ᵐ[(0 : Measure Ω)] _
      rw [ae_zero]
      exact Filter.eventually_bot
    simp only [E2, zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]

theorem half_coverage_errors {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
    (c : Camera Ω a b) (ordered : a < b) {f g : FreeSurfaceGlobalTraction.Input p a b}
    {x y : State p} (u : Solution f x) (v : Solution g y) :
    E1 c ordered u v (halfCoverage c) = E1 c ordered u v (Coverage.full c) / 2 ∧
    E2 c ordered u v (halfCoverage c) = E2 c ordered u v (Coverage.full c) / 2 := by
  constructor
  · rw [E1_original_representative, E1_original_representative c ordered u v (Coverage.full c)]
    simp only [halfCoverage, Coverage.full, integral_smul_measure, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  · rw [E2_original_representative, E2_original_representative c ordered u v (Coverage.full c)]
    simp only [halfCoverage, Coverage.full, integral_smul_measure, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring

theorem atomic_time_exact_E2 {p : Point} {a b : ℝ} (ordered : a < b)
    {f g : FreeSurfaceGlobalTraction.Input p a b} {x y : State p}
    (u : Solution f x) (v : Solution g y) (t : ℝ) (ht : t ∈ Icc a b) :
    E2 (oneTime t ht) ordered u v (Coverage.full _) =
      ‖slopeL2 p (u.trace t - v.trace t)‖ ^ 2 := by
  rw [E2, ← sampleSlope_difference]
  change ‖sample (oneTime t ht) (Coverage.full _)
    (productSlope (oneTime t ht) ordered (FreeSurfaceGlobalEnergy.differenceSolution u v))‖ ^ 2 /
      (oneTime t ht).mass = _
  have exactDensity : (oneTime t ht).joint = (oneTime t ht).product :=
    productCamera_exact_density (Measure.dirac t) _ _
  rw [sample_full_norm _ exactDensity, productSlope_norm_sq]
  have time : (oneTime t ht).weightedTime = Measure.dirac t :=
    productCamera_weightedTime _ _ _
  have mass : (oneTime t ht).mass = 1 := by
    simp only [oneTime, productCamera_mass, measureReal_def,
      Measure.dirac_apply_of_mem (mem_univ t), ENNReal.toReal_one]
  rw [time, mass, integral_dirac, div_one]
  rfl

def unitSine : PhaseVector := EuclideanSpace.single 1 1

def singleSine (p : Point) : State p :=
  lp.single 2 (xAxis 0) (encodeState p (frequency (xAxis 0)) 0 unitSine)

theorem singleSine_slope (p : Point) : slopeL2 p (singleSine p) = gradientL2 (xAxis 0) unitSine := by
  have kept : truncate {xAxis 0} (singleSine p) = singleSine p := by
    apply lp.ext
    funext i
    rw [truncate_apply]
    by_cases equal : i = xAxis 0
    · subst i
      simp only [Finset.mem_singleton, ite_true]
    · simp [singleSine, equal]
  have head := slopeL2_truncate_sum p {xAxis 0} (singleSine p)
  rw [kept] at head
  simpa only [Finset.sum_singleton, singleSine, lp.single_apply_self, encodeState_physicalHeight] using head

theorem singleSine_strong_error (p : Point) : ‖slopeL2 p (singleSine p)‖ ^ 2 = 1 := by
  rw [singleSine_slope, ← real_inner_self_eq_norm_sq, gradientL2_inner, if_pos rfl,
    real_inner_self_eq_norm_sq, waveNumber_sq]
  norm_num [unitSine, waveSquare, frequency, xAxis]

theorem gradient_signed_mean_zero (i : Index) (a : PhaseVector) :
    (∫ z, gradient i.1 a z ∂area) = 0 := by
  apply PiLp.ext
  intro j
  have projection := (EuclideanSpace.proj j : SlopeVector →L[ℝ] ℝ).integral_comp_comm
    (continuous_integrable (gradient_continuous i.1 a))
  change (∫ z, gradient i.1 a z j ∂area) = (∫ z, gradient i.1 a z ∂area) j at projection
  change (∫ z, gradient i.1 a z ∂area) j = 0
  rw [← projection]
  simp only [gradient_apply, slope_eq_height, integral_const_mul]
  rw [area_patchMean (height_continuous i.1 (rotate a)), patchMean_height_zero, mul_zero]

theorem atomic_initial_sample (p : Point) {f : FreeSurfaceGlobalTraction.Input p 0 1}
    {initial : State p} (u : Solution f initial) (atInitial : initial = singleSine p) :
    sampleSlope (oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
      (by norm_num) u (Coverage.full _) =ᵐ[(Measure.dirac (0 : ℝ)).prod area]
        fun z => gradient (xAxis 0).1 unitSine z.2 := by
  let c := oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  let G : ℝ × Horizontal → SlopeVector := fun z => gradient (xAxis 0).1 unitSine z.2
  have time : c.weightedTime = Measure.dirac 0 := productCamera_weightedTime _ _ _
  have marginal : c.timeMarginal = Measure.dirac 0 := productCamera_marginal _ _ _
  have hG : MemLp G 2 c.product := by
    rw [Camera.product, time]
    exact (continuous_memLp (gradient_continuous (xAxis 0).1 unitSine)).comp_snd _
  have sections : ∀ᵐ t ∂c.timeMarginal, ∃ h : MemLp (fun x => G (t, x)) 2 area,
      h.toLp (fun x => G (t, x)) = slopeL2 p (u.trace t) := by
    rw [marginal]
    filter_upwards [ae_eq_dirac (fun t : ℝ => t)] with t ht
    change t = 0 at ht
    subst t
    refine ⟨continuous_memLp (gradient_continuous (xAxis 0).1 unitSine), ?_⟩
    rw [u.initial_eq, atInitial, singleSine_slope]
    rfl
  have equal := sampleSlope_representative_independent c (by norm_num) u hG sections (Coverage.full c)
  rw [← equal, sample_toLp]
  exact MemLp.coeFn_toLp _

theorem signed_cancellation_strong_error (p : Point)
    (u : Solution (FreeSurfaceGlobalTraction.zeroInput p 0 1) (singleSine p))
    (v : Solution (FreeSurfaceGlobalTraction.zeroInput p 0 1) (0 : State p)) :
    (∫ z, sampleSlope (oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
      (by norm_num) u (Coverage.full _) z - sampleSlope
        (oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
        (by norm_num) v (Coverage.full _) z ∂(Measure.dirac (0 : ℝ)).prod area) = 0 ∧
    E2 (oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
      (by norm_num) u v (Coverage.full _) = 1 := by
  constructor
  · have equal := atomic_initial_sample p (FreeSurfaceGlobalEnergy.differenceSolution u v)
      (sub_zero (singleSine p))
    rw [sampleSlope_difference] at equal
    have raw := (Lp.coeFn_sub _ _).symm.trans equal
    refine (integral_congr_ae raw).trans ?_
    rw [integral_prod _ ((continuous_integrable (gradient_continuous (xAxis 0).1 unitSine)).comp_snd (Measure.dirac (0 : ℝ)))]
    simp only [gradient_signed_mean_zero, integral_zero]
  · rw [atomic_time_exact_E2, u.initial_eq, v.initial_eq, sub_zero]
    exact singleSine_strong_error p

theorem actual_solution_finite_completion (p : Point) :
    ∃ u : Solution (FreeSurfaceGlobalTraction.zeroInput p 0 1) (singleSine p),
      ∃ v : Solution (FreeSurfaceGlobalTraction.zeroInput p 0 1) (0 : State p),
        E2 (oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
          (by norm_num) u v (Coverage.full _) = 1 ∧
        Tendsto (finiteSample (oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
          (by norm_num) u (Coverage.full _)) atTop
          (𝓝 (sampleSlope (oneTime 0 (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
            (by norm_num) u (Coverage.full _))) := by
  obtain ⟨u, _⟩ := solution_exists p 0 1 (by norm_num) (FreeSurfaceGlobalTraction.zeroInput p 0 1)
    (singleSine p)
  obtain ⟨v, _⟩ := solution_exists p 0 1 (by norm_num) (FreeSurfaceGlobalTraction.zeroInput p 0 1)
    (0 : State p)
  refine ⟨u, v, ?_, actual_finite_sample_converges _ (by norm_num) u _⟩
  rw [atomic_time_exact_E2, u.initial_eq, v.initial_eq, sub_zero]
  exact singleSine_strong_error p

theorem spatial_point_sampling_rejected {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (μ : Measure Ω) (hit : Ω → Horizontal) (x : Horizontal)
    (atom : 0 < μ {z | hit z = x}) :
    ¬∃ c : Camera Ω a b, c.original = μ ∧ c.hit = hit := by
  rintro ⟨c, original, sameHit⟩
  have zero := spatial_atom_zero c x
  rw [original, sameHit] at zero
  exact atom.ne' zero

theorem null_spatial_changes_independent {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (c : Camera Ω a b) (coverage : Coverage c) (N : Set Horizontal) (null : area N = 0)
    {F G : ℝ × Horizontal → SlopeVector} (same : ∀ t x, x ∉ N → F (t, x) = G (t, x)) :
    (fun z => F (c.time z, c.hit z)) =ᵐ[coverage.retained] fun z => G (c.time z, c.hit z) := by
  apply pullback_ae c coverage
  have spatialAvoid : ∀ᵐ x ∂area, x ∉ N := by
    have equal : {x | ¬x ∉ N} = N := by ext x; simp only [not_not, mem_setOf_eq]
    rw [ae_iff, equal]
    exact null
  have avoided : ∀ᵐ z ∂c.product, z.2 ∉ N :=
    (Measure.quasiMeasurePreserving_snd (μ := c.weightedTime) (ν := area)).tendsto_ae.eventually spatialAvoid
  exact avoided.mono (fun z hz => same z.1 z.2 hz)

end
end Navier.Semantics.FreeSurfaceCameraRegressions
