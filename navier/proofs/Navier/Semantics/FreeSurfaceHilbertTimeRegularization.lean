import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Interior convolution for an explicit bounded Hilbert inclusion. -/

namespace Navier.Semantics.FreeSurfaceHilbertTimeRegularization

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {W X : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def timeMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

instance timeMeasureFinite (a b : ℝ) : IsFiniteMeasure (timeMeasure a b) := by
  unfold timeMeasure
  infer_instance

/-- The state pivot is derived from the actual inclusion and inner product. -/
def pivot (I : W →L[ℝ] X) : X →L[ℝ] StrongDual ℝ W :=
  ((ContinuousLinearMap.compL ℝ W X ℝ).flip I).comp (innerSL ℝ)

theorem pivot_apply (I : W →L[ℝ] X) (x : X) (w : W) :
    pivot I x w = inner ℝ x (I w) := rfl

theorem pivot_norm_le (I : W →L[ℝ] X) (x : X) : ‖pivot I x‖ ≤ ‖I‖ * ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [pivot_apply]
  calc
    ‖inner ℝ x (I w)‖ ≤ ‖x‖ * ‖I w‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖I‖ * ‖w‖) := mul_le_mul_of_nonneg_left (I.le_opNorm w) (norm_nonneg x)
    _ = _ := by ring

def formPivot (I : W →L[ℝ] X) : W →L[ℝ] StrongDual ℝ W := (pivot I).comp I

def HasWeakTimeDerivative (I : W →L[ℝ] X) (a b : ℝ)
    (u : ℝ → W) (g : ℝ → StrongDual ℝ W) : Prop :=
  ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
    (∫ t, deriv θ t • formPivot I (u t) ∂timeMeasure a b) =
      -(∫ t, θ t • g t ∂timeMeasure a b)

def epsilon (a b : ℝ) (n : ℕ) : ℝ := (b - a) / (16 * ((n : ℝ) + 1))

def compression (a b : ℝ) (n : ℕ) : ℝ := 1 - 4 * epsilon a b n / (b - a)

def timeMap (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a + 2 * epsilon a b n + compression a b n * (t - a)

theorem epsilon_pos {a b : ℝ} (hab : a < b) (n : ℕ) : 0 < epsilon a b n := by
  unfold epsilon
  positivity

theorem epsilon_le {a b : ℝ} (hab : a < b) (n : ℕ) :
    epsilon a b n ≤ (b - a) / 16 := by
  unfold epsilon
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem compression_mul_length {a b : ℝ} (hab : a < b) (n : ℕ) :
    compression a b n * (b - a) = b - a - 4 * epsilon a b n := by
  unfold compression
  field_simp [(sub_pos.mpr hab).ne']

theorem compression_bounds {a b : ℝ} (hab : a < b) (n : ℕ) :
    3 / 4 ≤ compression a b n ∧ compression a b n < 1 := by
  have positive := epsilon_pos hab n
  have small := epsilon_le hab n
  have length : 0 < b - a := sub_pos.mpr hab
  have identity := compression_mul_length hab n
  constructor <;> nlinarith

theorem timeMap_endpoints {a b : ℝ} (hab : a < b) (n : ℕ) :
    timeMap a b n a = a + 2 * epsilon a b n ∧
      timeMap a b n b = b - 2 * epsilon a b n := by
  constructor
  · simp [timeMap]
  · unfold timeMap
    rw [compression_mul_length hab n]
    ring

theorem timeMap_mem {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b) :
    timeMap a b n t ∈ Icc (a + 2 * epsilon a b n) (b - 2 * epsilon a b n) := by
  have positive : 0 ≤ compression a b n := le_trans (by norm_num) (compression_bounds hab n).1
  have lower := mul_nonneg positive (sub_nonneg.mpr ht.1)
  have upper := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) positive
  rw [compression_mul_length hab n] at upper
  constructor <;> dsimp [timeMap] <;> linarith

theorem timeMap_sub_bound {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b) :
    |timeMap a b n t - t| ≤ 2 * epsilon a b n := by
  have length : 0 < b - a := sub_pos.mpr hab
  have positive := epsilon_pos hab n
  have h0 : 0 ≤ 4 * epsilon a b n / (b - a) := by positivity
  have h1 : (4 * epsilon a b n / (b - a)) * (t - a) ≤ 4 * epsilon a b n := by
    calc
      _ ≤ (4 * epsilon a b n / (b - a)) * (b - a) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) h0
      _ = _ := by field_simp [length.ne']
  have h2 := mul_nonneg h0 (sub_nonneg.mpr ht.1)
  rw [abs_le]
  dsimp [timeMap, compression]
  constructor <;> nlinarith

theorem epsilon_tendsto (a b : ℝ) : Tendsto (epsilon a b) atTop (𝓝 0) := by
  have limit := (tendsto_const_nhds (x := (b - a) / 16)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  convert limit using 1
  · funext n
    dsimp [epsilon]
    exact div_mul_eq_div_mul_one_div (a := b - a) (b := 16) (c := (n : ℝ) + 1)
  · simp only [mul_zero]

theorem compression_tendsto (a b : ℝ) :
    Tendsto (compression a b) atTop (𝓝 1) := by
  change Tendsto (fun n => 1 - 4 * epsilon a b n / (b - a)) atTop (𝓝 1)
  have limit := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_const_nhds (x := (4 : ℝ))).mul (epsilon_tendsto a b)).div_const (b - a))
  simpa only [mul_zero, zero_div, sub_zero] using limit

def kernelBump (a b : ℝ) (hab : a < b) (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := epsilon a b n / 2
  rOut := epsilon a b n
  rIn_pos := half_pos (epsilon_pos hab n)
  rIn_lt_rOut := half_lt_self (epsilon_pos hab n)

def kernel (a b : ℝ) (hab : a < b) (n : ℕ) : ℝ → ℝ :=
  (kernelBump a b hab n).normed volume

theorem kernel_nonneg (a b : ℝ) (hab : a < b) (n : ℕ) (t : ℝ) :
    0 ≤ kernel a b hab n t := (kernelBump a b hab n).nonneg_normed t

theorem kernel_smooth (a b : ℝ) (hab : a < b) (n : ℕ) :
    ContDiff ℝ ∞ (kernel a b hab n) := (kernelBump a b hab n).contDiff_normed

theorem kernel_compact (a b : ℝ) (hab : a < b) (n : ℕ) :
    HasCompactSupport (kernel a b hab n) := (kernelBump a b hab n).hasCompactSupport_normed

theorem kernel_integral (a b : ℝ) (hab : a < b) (n : ℕ) :
    ∫ t, kernel a b hab n t = 1 := (kernelBump a b hab n).integral_normed

theorem kernel_tsupport (a b : ℝ) (hab : a < b) (n : ℕ) :
    tsupport (kernel a b hab n) = Icc (-epsilon a b n) (epsilon a b n) := by
  rw [kernel, ContDiffBump.tsupport_normed_eq, Real.closedBall_eq_Icc]
  simp [kernelBump]

def zeroExtend {E : Type*} [Zero E] (a b : ℝ) (f : ℝ → E) : ℝ → E :=
  (Icc a b).indicator f

def smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ) : ℝ → E :=
  kernel a b hab n ⋆ zeroExtend a b f

def regularizedForm (a b : ℝ) (hab : a < b)
    (u : ℝ → W) (n : ℕ) (t : ℝ) : W :=
  smooth a b hab u n (timeMap a b n t)

def regularizedDual (a b : ℝ) (hab : a < b)
    (g : ℝ → StrongDual ℝ W) (n : ℕ) (t : ℝ) : StrongDual ℝ W :=
  compression a b n • smooth a b hab g n (timeMap a b n t)

theorem zeroExtend_memLp {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) :
    MemLp (zeroExtend a b f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Icc).2 hf

theorem zeroExtend_integrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) :
    Integrable (zeroExtend a b f) volume := by
  exact (integrable_indicator_iff measurableSet_Icc).2 (hf.integrable (by norm_num))

theorem smooth_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ) (x : ℝ) :
    smooth a b hab f n x =
      ∫ s, kernel a b hab n (x - s) • f s ∂timeMeasure a b := by
  rw [smooth, convolution_eq_swap]
  change (∫ s, kernel a b hab n (x - s) • zeroExtend a b f s) = _
  have indicator : (fun s => kernel a b hab n (x - s) • zeroExtend a b f s) =
      (Icc a b).indicator (fun s => kernel a b hab n (x - s) • f s) := by
    funext s
    by_cases hs : s ∈ Icc a b <;> simp [zeroExtend, hs]
  rw [indicator, integral_indicator measurableSet_Icc]
  rfl

theorem smooth_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ) :
    ContDiff ℝ ∞ (smooth a b hab f n) :=
  (kernel_compact a b hab n).contDiff_convolution_left (lsmul ℝ ℝ)
    (kernel_smooth a b hab n) (zeroExtend_integrable hf).locallyIntegrable

theorem smooth_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b))
    (n : ℕ) (x : ℝ) : HasDerivAt (smooth a b hab f n)
      (∫ s, deriv (kernel a b hab n) (x - s) • f s ∂timeMeasure a b) x := by
  have derivative := (kernel_compact a b hab n).hasDerivAt_convolution_left
    (lsmul ℝ ℝ) ((kernel_smooth a b hab n).of_le (by norm_num))
    (zeroExtend_integrable hf).locallyIntegrable x
  have integral : ((deriv (kernel a b hab n) ⋆ zeroExtend a b f : ℝ → E) x) =
      ∫ s, deriv (kernel a b hab n) (x - s) • f s ∂timeMeasure a b := by
    rw [convolution_eq_swap]
    change (∫ s, deriv (kernel a b hab n) (x - s) • zeroExtend a b f s) = _
    have indicator : (fun s => deriv (kernel a b hab n) (x - s) • zeroExtend a b f s) =
        (Icc a b).indicator (fun s => deriv (kernel a b hab n) (x - s) • f s) := by
      funext s
      by_cases hs : s ∈ Icc a b <;> simp [zeroExtend, hs]
    rw [indicator, integral_indicator measurableSet_Icc]
    rfl
  rwa [integral] at derivative

theorem kernel_test_support {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b) :
    tsupport (fun s => kernel a b hab n (timeMap a b n t - s)) ⊆ Ioo a b := by
  have compact := kernel_compact a b hab n
  have support : Function.support (fun s => kernel a b hab n (timeMap a b n t - s)) ⊆
      Icc (timeMap a b n t - epsilon a b n) (timeMap a b n t + epsilon a b n) := by
    intro s hs
    have member : timeMap a b n t - s ∈ tsupport (kernel a b hab n) :=
      subset_closure hs
    rw [kernel_tsupport] at member
    constructor <;> linarith [member.1, member.2]
  have closedSupport := closure_minimal support isClosed_Icc
  have margin := timeMap_mem hab n ht
  have positive := epsilon_pos hab n
  exact closedSupport.trans (fun s hs => ⟨by linarith [hs.1, margin.1],
    by linarith [hs.2, margin.2]⟩)

theorem kernel_test_deriv (a b : ℝ) (hab : a < b) (n : ℕ) (x s : ℝ) :
    deriv (fun y => kernel a b hab n (x - y)) s =
      -deriv (kernel a b hab n) (x - s) := by
  have derivative : HasDerivAt (kernel a b hab n)
      (deriv (kernel a b hab n) (x - s)) (x - s) :=
    ((kernel_smooth a b hab n).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have chain := derivative.comp s ((hasDerivAt_const s x).sub (hasDerivAt_id s))
  simpa only [Function.comp_def, zero_sub, mul_neg_one] using chain.deriv

theorem regularizedForm_contDiff {a b : ℝ} (hab : a < b)
    {u : ℝ → W} (hu : MemLp u 2 (timeMeasure a b)) (n : ℕ) :
    ContDiff ℝ ∞ (regularizedForm a b hab u n) := by
  exact (smooth_contDiff hab hu n).comp (by unfold timeMap; fun_prop)

theorem regularizedDual_contDiff {a b : ℝ} (hab : a < b)
    {g : ℝ → StrongDual ℝ W} (hg : MemLp g 2 (timeMeasure a b)) (n : ℕ) :
    ContDiff ℝ ∞ (regularizedDual a b hab g n) := by
  apply ContDiff.const_smul
  exact (smooth_contDiff hab hg n).comp (by unfold timeMap; fun_prop)

theorem kernel_test_compact {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b) :
    HasCompactSupport (fun s => kernel a b hab n (timeMap a b n t - s)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    ((kernel_test_support hab n ht).trans Ioo_subset_Icc_self)

private theorem derivative_weight_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ) (x : ℝ) :
    Integrable (fun s => deriv (kernel a b hab n) (x - s) • f s) (timeMeasure a b) := by
  have continuous : Continuous (deriv (kernel a b hab n)) :=
    (kernel_smooth a b hab n).continuous_deriv (by norm_num)
  obtain ⟨C, bound⟩ := continuous.bounded_above_of_compact_support (kernel_compact a b hab n).deriv
  exact (hf.integrable (by norm_num)).bdd_smul C
    (continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun s => bound (x - s))

theorem regularized_graph [CompleteSpace W] (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    {u : ℝ → W} {g : ℝ → StrongDual ℝ W}
    (hu : MemLp u 2 (timeMeasure a b)) (weak : HasWeakTimeDerivative I a b u g)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    formPivot I (deriv (regularizedForm a b hab u n) t) =
      regularizedDual a b hab g n t := by
  let x := timeMap a b n t
  have testSmooth : ContDiff ℝ ∞ (fun s => kernel a b hab n (x - s)) :=
    (kernel_smooth a b hab n).comp (contDiff_const.sub contDiff_id)
  have identity := weak (fun s => kernel a b hab n (x - s)) testSmooth
    (kernel_test_compact hab n ht) (kernel_test_support hab n ht)
  simp_rw [kernel_test_deriv, neg_smul, integral_neg] at identity
  have paired : (∫ s, deriv (kernel a b hab n) (x - s) • formPivot I (u s)
      ∂timeMeasure a b) = ∫ s, kernel a b hab n (x - s) • g s ∂timeMeasure a b :=
    neg_injective identity
  have timeDerivative : HasDerivAt (timeMap a b n) (compression a b n) t := by
    change HasDerivAt (fun y => a + 2 * epsilon a b n + compression a b n * (y - a)) _ _
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id t).sub_const a).const_mul (compression a b n) |>.const_add
        (a + 2 * epsilon a b n))
  have derivative := (smooth_hasDerivAt hab hu n (timeMap a b n t)).scomp t timeDerivative
  have derivativeValue : deriv (regularizedForm a b hab u n) t =
      compression a b n •
        (∫ s, deriv (kernel a b hab n) (x - s) • u s ∂timeMeasure a b) := by
    exact derivative.deriv
  rw [derivativeValue, map_smul]
  rw [← (formPivot I).integral_comp_comm (derivative_weight_integrable hab hu n x)]
  simp_rw [map_smul]
  rw [paired]
  exact congrArg (fun z => compression a b n • z) (smooth_eq_integral a b hab g n x).symm

private theorem eLpNorm_two_sq {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (μ : Measure ℝ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num))

private theorem kernel_mass (a b : ℝ) (hab : a < b) (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (kernel a b hab n t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_integral_eq_one (kernel_integral a b hab n))
    (.of_forall (kernel_nonneg a b hab n)), kernel_integral]
  simp

private theorem convolution_pointwise_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) (n : ℕ) (x : ℝ) :
    ‖((kernel a b hab n ⋆ f : ℝ → E) x)‖ₑ ^ 2 ≤
      ∫⁻ y, ENNReal.ofReal (kernel a b hab n y) * ‖f (x - y)‖ₑ ^ 2 := by
  let density := fun y => ENNReal.ofReal (kernel a b hab n y)
  let ν := volume.withDensity density
  have densityMeasurable : Measurable density := (kernel_smooth a b hab n).continuous.measurable.ennreal_ofReal
  have probability : ν univ = 1 := by
    rw [withDensity_apply density MeasurableSet.univ, Measure.restrict_univ]
    exact kernel_mass a b hab n
  letI : IsProbabilityMeasure ν := ⟨probability⟩
  have shifted : AEStronglyMeasurable (fun y => f (x - y)) volume :=
    hf.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have shiftedWeighted : AEStronglyMeasurable (fun y => f (x - y)) ν :=
    shifted.mono_ac (withDensity_absolutelyContinuous volume density)
  have integral : (∫ y, f (x - y) ∂ν) = (kernel a b hab n ⋆ f : ℝ → E) x := by
    rw [integral_withDensity_eq_integral_toReal_smul densityMeasurable
      (.of_forall fun y => ENNReal.ofReal_lt_top)]
    simp_rw [density, ENNReal.toReal_ofReal (kernel_nonneg a b hab n _)]
    rfl
  have estimate : ‖((kernel a b hab n ⋆ f : ℝ → E) x)‖ₑ ≤
      eLpNorm (fun y => f (x - y)) 2 ν := by
    rw [← integral]
    exact (enorm_integral_le_lintegral_enorm _).trans (by
      simpa only [eLpNorm_one_eq_lintegral_enorm] using
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) shiftedWeighted))
  have square := ENNReal.pow_le_pow_left (n := 2) estimate
  rw [eLpNorm_two_sq] at square
  rwa [lintegral_withDensity_eq_lintegral_mul₀ densityMeasurable.aemeasurable
    (shifted.enorm.pow_const 2)] at square

theorem convolution_L2_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) (n : ℕ) :
    eLpNorm (kernel a b hab n ⋆ f : ℝ → E) 2 volume ≤ eLpNorm f 2 volume := by
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1
  rw [eLpNorm_two_sq, eLpNorm_two_sq]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (kernel a b hab n y) * ‖f (x - y)‖ₑ ^ 2 :=
      lintegral_mono (convolution_pointwise_sq hab hf n)
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (kernel a b hab n y) * ‖f (x - y)‖ₑ ^ 2 := by
      apply lintegral_lintegral_swap
      exact ((kernel_smooth a b hab n).continuous.measurable.ennreal_ofReal.comp measurable_snd).aemeasurable.mul
        ((hf.enorm.pow_const 2).comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume))
    _ = ∫⁻ y, ENNReal.ofReal (kernel a b hab n y) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
      congr 1
      funext y
      rw [lintegral_const_mul' _ _ (by finiteness),
        lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ 2) y]
    _ = _ := by
      rw [lintegral_mul_const'' _
        (kernel_smooth a b hab n).continuous.measurable.ennreal_ofReal.aemeasurable,
        kernel_mass, one_mul]

theorem timeMap_map_volume {a b : ℝ} (hab : a < b) (n : ℕ) :
    Measure.map (timeMap a b n) volume =
      ENNReal.ofReal (compression a b n)⁻¹ • volume := by
  have positive : 0 < compression a b n := lt_of_lt_of_le (by norm_num) (compression_bounds hab n).1
  let c := a + 2 * epsilon a b n - compression a b n * a
  have identity : timeMap a b n = (fun x => c + x) ∘ (fun x => compression a b n * x) := by
    funext x
    dsimp [timeMap, c]
    ring
  rw [identity, ← Measure.map_map (measurable_const_add c) (measurable_const_mul _),
    Real.map_volume_mul_left positive.ne', Measure.map_smul,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]
  congr 1
  rw [abs_of_pos (inv_pos.mpr positive), ENNReal.ofReal_inv_of_pos positive]

theorem affine_pullback_L2_sq {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : AEStronglyMeasurable f volume) (n : ℕ) :
    eLpNorm (f ∘ timeMap a b n) 2 (timeMeasure a b) ^ 2 ≤
      (4 / 3 : ℝ≥0∞) * eLpNorm f 2 volume ^ 2 := by
  have measurable : Measurable (timeMap a b n) := by unfold timeMap; fun_prop
  have mapEquality := timeMap_map_volume hab n
  have asm : AEStronglyMeasurable f (Measure.map (timeMap a b n) volume) := by
    rw [mapEquality]
    exact hf.smul_measure _
  have full : eLpNorm (f ∘ timeMap a b n) 2 volume ^ 2 =
      ENNReal.ofReal (compression a b n)⁻¹ * eLpNorm f 2 volume ^ 2 := by
    rw [← eLpNorm_map_measure asm measurable.aemeasurable, mapEquality,
      eLpNorm_two_sq, eLpNorm_two_sq, lintegral_smul_measure]
    rfl
  calc
    _ ≤ eLpNorm (f ∘ timeMap a b n) 2 volume ^ 2 :=
      ENNReal.pow_le_pow_left (eLpNorm_restrict_le _ _ _ _)
    _ = _ := full
    _ ≤ _ := by
      apply mul_le_mul_left
      have inverse : (compression a b n)⁻¹ ≤ 4 / 3 := by
        have lower := (compression_bounds hab n).1
        have bound := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4) lower
        norm_num at bound
        exact bound
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_inv_of_pos
          (lt_of_lt_of_le (by norm_num) (compression_bounds hab n).1)] using ENNReal.ofReal_le_ofReal inverse

theorem affine_pullback_L2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : AEStronglyMeasurable f volume) (n : ℕ) :
    eLpNorm (f ∘ timeMap a b n) 2 (timeMeasure a b) ≤ 2 * eLpNorm f 2 volume := by
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1
  rw [mul_pow]
  exact (affine_pullback_L2_sq hab hf n).trans (by
    apply mul_le_mul_left
    norm_num
    exact ENNReal.div_le_of_le_mul (by norm_num))

def compressedConvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ) : ℝ → E :=
  (kernel a b hab n ⋆ f : ℝ → E) ∘ timeMap a b n

theorem compressedConvolution_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume) (n : ℕ) :
    ContDiff ℝ ∞ (compressedConvolution a b hab f n) := by
  have smooth := (kernel_compact a b hab n).contDiff_convolution_left (lsmul ℝ ℝ)
    (kernel_smooth a b hab n) (hf.locallyIntegrable (by norm_num))
  exact smooth.comp (by unfold timeMap; fun_prop)

theorem compressedConvolution_L2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume) (n : ℕ) :
    eLpNorm (compressedConvolution a b hab f n) 2 (timeMeasure a b) ≤
      2 * eLpNorm f 2 volume := by
  have continuous := ((kernel_compact a b hab n).contDiff_convolution_left (lsmul ℝ ℝ)
    (kernel_smooth a b hab n) (hf.locallyIntegrable (by norm_num))).continuous
  exact (affine_pullback_L2 hab continuous.aestronglyMeasurable n).trans
    (by gcongr; exact convolution_L2_contraction hab hf.aestronglyMeasurable n)

theorem compressedConvolution_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (compressedConvolution a b hab f n) 2 (timeMeasure a b) :=
  ⟨(compressedConvolution_contDiff hab hf n).continuous.aestronglyMeasurable,
    (compressedConvolution_L2 hab hf n).trans_lt (by finiteness)⟩

theorem timeMap_tendsto (a b t : ℝ) :
    Tendsto (fun n => timeMap a b n t) atTop (𝓝 t) := by
  have limit := ((tendsto_const_nhds (x := a)).add
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (epsilon_tendsto a b))).add
    ((compression_tendsto a b).mul_const (t - a))
  convert limit using 1
  · rfl
  · congr 1
    ring

theorem kernel_support_tendsto (a b : ℝ) (hab : a < b) :
    Tendsto (fun n => Function.support (kernel a b hab n)) atTop (𝓝 (0 : ℝ)).smallSets :=
  ContDiffBump.tendsto_support_normed_smallSets (μ := volume)
    (φ := kernelBump a b hab) (epsilon_tendsto a b)

theorem compressedConvolution_tendsto_pointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    Tendsto (fun n => compressedConvolution a b hab f n t) atTop (𝓝 (f t)) := by
  apply convolution_tendsto_right
    (.of_forall (kernel_nonneg a b hab)) (.of_forall (kernel_integral a b hab))
    (kernel_support_tendsto a b hab) (.of_forall fun _ => hf.aestronglyMeasurable)
  · exact hf.continuousAt.tendsto.comp tendsto_snd
  · exact timeMap_tendsto a b t

private theorem convolution_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ t, ‖f t‖ ≤ C) (n : ℕ) (t : ℝ) :
    ‖compressedConvolution a b hab f n t‖ ≤ C := by
  have support : Function.support (kernel a b hab n) ⊆ Metric.ball 0 (epsilon a b n) := by
    rw [kernel, ContDiffBump.support_normed_eq]
    exact Subset.rfl
  have estimate := dist_convolution_le hC support (kernel_nonneg a b hab n)
    (kernel_integral a b hab n) hf (fun x _ => by simpa only [dist_zero_right] using bound x)
      (x₀ := timeMap a b n t) (z₀ := (0 : E))
  simpa only [compressedConvolution, Function.comp_def, dist_zero_right] using estimate

private theorem compressedConvolution_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f h : ℝ → E} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) (n : ℕ) :
    compressedConvolution a b hab (f - h) n =
      compressedConvolution a b hab f n - compressedConvolution a b hab h n := by
  funext t
  have first := (kernel_compact a b hab n).convolutionExists_left (lsmul ℝ ℝ)
    (kernel_smooth a b hab n).continuous (hf.locallyIntegrable (by norm_num))
  have second := (kernel_compact a b hab n).convolutionExists_left (lsmul ℝ ℝ)
    (kernel_smooth a b hab n).continuous (hh.locallyIntegrable (by norm_num))
  simp only [compressedConvolution, Function.comp_def, convolution_lsmul, Pi.sub_apply, smul_sub]
  exact integral_sub (first _) (second _)

private theorem compact_compressedConvolution_L2_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : Continuous f) (hc : HasCompactSupport f)
    (hm : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm (compressedConvolution a b hab f n - f) 2 (timeMeasure a b))
      atTop (𝓝 0) := by
  obtain ⟨C, bound⟩ := hf.bounded_above_of_compact_support hc
  have nonnegative : 0 ≤ C := (norm_nonneg (f 0)).trans (bound 0)
  let error := fun n => compressedConvolution a b hab f n - f
  have continuous : ∀ n, Continuous (error n) := fun n =>
    (compressedConvolution_contDiff hab hm n).continuous.sub hf
  have domination : ∀ n, ∀ t, ‖error n t‖ ≤ 2 * C := by
    intro n t
    exact (norm_sub_le _ _).trans (by
      have first := convolution_bound hab hf.aestronglyMeasurable nonnegative bound n t
      have second := bound t
      linarith)
  have pointwise : ∀ t, Tendsto (fun n => ‖error n t‖ₑ ^ 2) atTop (𝓝 (0 : ℝ≥0∞)) := by
    intro t
    have limit : Tendsto (fun n => error n t) atTop (𝓝 0) := by
      simpa only [error, Pi.sub_apply, sub_self] using
        (compressedConvolution_tendsto_pointwise hab hf t).sub (tendsto_const_nhds (x := f t))
    simpa only [Function.comp_def, enorm_zero, ENNReal.rpow_two,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      ((continuous_enorm.continuousAt.tendsto.comp limit).ennrpow_const (2 : ℝ))
  have integralLimit : Tendsto (fun n => ∫⁻ t, ‖error n t‖ₑ ^ 2 ∂timeMeasure a b)
      atTop (𝓝 0) := by
    have limit := tendsto_lintegral_of_dominated_convergence
      (μ := timeMeasure a b) (f := fun _ => (0 : ℝ≥0∞))
      (fun _ => ENNReal.ofReal (2 * C) ^ 2)
      (fun n => (continuous n).enorm.measurable.pow_const 2)
      (fun n => .of_forall fun t => ENNReal.pow_le_pow_left (by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (domination n t)))
      (by simp only [lintegral_const]; finiteness) (.of_forall pointwise)
    simpa only [lintegral_zero] using limit
  have formula : ∀ n, eLpNorm (error n) 2 (timeMeasure a b) =
      (∫⁻ t, ‖error n t‖ₑ ^ 2 ∂timeMeasure a b) ^ (1 / 2 : ℝ) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  simpa only [← formula, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    integralLimit.ennrpow_const (1 / 2)

theorem compressedConvolution_L2_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm (compressedConvolution a b hab f n - f) 2 (timeMeasure a b))
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε positive
  let δ := ε / 4
  have deltaPositive : 0 < δ := ENNReal.div_pos positive.ne' (by norm_num)
  obtain ⟨h, compact, close, continuous, hm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) deltaPositive.ne'
  have limit := compact_compressedConvolution_L2_tendsto hab continuous compact hm
  filter_upwards [ENNReal.tendsto_nhds_zero.1 limit δ deltaPositive] with n small
  let first := compressedConvolution a b hab (f - h) n
  let second := compressedConvolution a b hab h n - h
  let third := h - f
  have firstMem := compressedConvolution_memLp hab (hf.sub hm) n
  have secondMem := (compressedConvolution_memLp hab hm n).sub (hm.restrict (Icc a b))
  have thirdMem := (hm.sub hf).restrict (Icc a b)
  have decomposition : compressedConvolution a b hab f n - f = (first + second) + third := by
    dsimp [first, second, third]
    rw [compressedConvolution_sub hab hf hm n]
    abel
  calc
    _ = eLpNorm ((first + second) + third) 2 (timeMeasure a b) := by rw [decomposition]
    _ ≤ (eLpNorm first 2 (timeMeasure a b) + eLpNorm second 2 (timeMeasure a b)) +
        eLpNorm third 2 (timeMeasure a b) :=
      (eLpNorm_add_le (p := 2) (firstMem.aestronglyMeasurable.add secondMem.aestronglyMeasurable)
        thirdMem.aestronglyMeasurable (by norm_num)).trans
        (add_le_add (eLpNorm_add_le (p := 2) firstMem.aestronglyMeasurable
          secondMem.aestronglyMeasurable (by norm_num)) le_rfl)
    _ ≤ (2 * δ + δ) + δ := by
      apply add_le_add
      · apply add_le_add
        · exact (compressedConvolution_L2 hab (hf.sub hm) n).trans (by gcongr)
        · exact small
      · exact (eLpNorm_restrict_le third 2 volume (Icc a b)).trans (by
          rw [eLpNorm_sub_comm]
          exact close)
    _ = ε := by
      calc
        _ = 4 * δ := by ring
        _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

theorem zeroExtend_ae {E : Type*} [Zero E] (a b : ℝ) (f : ℝ → E) :
    zeroExtend a b f =ᵐ[timeMeasure a b] f := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact indicator_of_mem ht f

theorem regularizedForm_L2_tendsto [CompleteSpace W] {a b : ℝ} (hab : a < b)
    {u : ℝ → W} (hu : MemLp u 2 (timeMeasure a b)) :
    Tendsto (fun n => eLpNorm (regularizedForm a b hab u n - u) 2 (timeMeasure a b))
      atTop (𝓝 0) := by
  have same : ∀ n, eLpNorm (regularizedForm a b hab u n - u) 2 (timeMeasure a b) =
      eLpNorm (compressedConvolution a b hab (zeroExtend a b u) n - zeroExtend a b u)
        2 (timeMeasure a b) := by
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [zeroExtend_ae a b u] with t ht
    change _ - u t = _ - zeroExtend a b u t
    rw [ht]
    rfl
  simp_rw [same]
  exact compressedConvolution_L2_tendsto hab (zeroExtend_memLp hu)

private theorem scaled_compressedConvolution_L2_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm
      (compression a b n • compressedConvolution a b hab f n - f) 2 (timeMeasure a b))
      atTop (𝓝 0) := by
  let size := eLpNorm f 2 (timeMeasure a b)
  have sizeFinite : size ≠ ⊤ := (hf.restrict (Icc a b)).eLpNorm_ne_top
  have scalarLimit : Tendsto (fun n => ‖compression a b n - 1‖ₑ) atTop (𝓝 0) := by
    have limit : Tendsto (fun n => compression a b n - 1) atTop (𝓝 0) := by
      simpa only [sub_self] using (compression_tendsto a b).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [Function.comp_def, enorm_zero] using continuous_enorm.continuousAt.tendsto.comp limit
  have correctionLimit : Tendsto (fun n => ‖compression a b n - 1‖ₑ * size) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const scalarLimit (Or.inr sizeFinite)
  have upperLimit := (compressedConvolution_L2_tendsto hab hf).add correctionLimit
  have bound : ∀ n, eLpNorm (compression a b n • compressedConvolution a b hab f n - f)
      2 (timeMeasure a b) ≤
      eLpNorm (compressedConvolution a b hab f n - f) 2 (timeMeasure a b) +
        ‖compression a b n - 1‖ₑ * size := by
    intro n
    have decomposition : compression a b n • compressedConvolution a b hab f n - f =
        compression a b n • (compressedConvolution a b hab f n - f) +
          (compression a b n - 1) • f := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have first := ((compressedConvolution_memLp hab hf n).sub (hf.restrict (Icc a b))).const_smul
      (compression a b n)
    have second := (hf.restrict (Icc a b)).const_smul (compression a b n - 1)
    rw [decomposition]
    calc
      _ ≤ _ := eLpNorm_add_le (p := 2) first.aestronglyMeasurable second.aestronglyMeasurable (by norm_num)
      _ = ‖compression a b n‖ₑ * eLpNorm (compressedConvolution a b hab f n - f) 2 (timeMeasure a b) +
          ‖compression a b n - 1‖ₑ * size := by rw [eLpNorm_const_smul, eLpNorm_const_smul]
      _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        have nonnegative : 0 ≤ compression a b n := le_trans (by norm_num) (compression_bounds hab n).1
        have scalarBound : ‖compression a b n‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal nonnegative]
          exact ENNReal.ofReal_le_one.mpr (compression_bounds hab n).2.le
        exact (mul_le_mul_left scalarBound _).trans_eq (one_mul _)
  have upper : Tendsto (fun n => eLpNorm (compressedConvolution a b hab f n - f) 2 (timeMeasure a b) +
      ‖compression a b n - 1‖ₑ * size) atTop (𝓝 0) := by
    simpa only [zero_add] using upperLimit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ => zero_le) bound

theorem regularizedDual_L2_tendsto {a b : ℝ} (hab : a < b)
    {g : ℝ → StrongDual ℝ W} (hg : MemLp g 2 (timeMeasure a b)) :
    Tendsto (fun n => eLpNorm (regularizedDual a b hab g n - g) 2 (timeMeasure a b))
      atTop (𝓝 0) := by
  have same : ∀ n, eLpNorm (regularizedDual a b hab g n - g) 2 (timeMeasure a b) =
      eLpNorm (compression a b n • compressedConvolution a b hab (zeroExtend a b g) n -
        zeroExtend a b g) 2 (timeMeasure a b) := by
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [zeroExtend_ae a b g] with t ht
    change _ - g t = _ - zeroExtend a b g t
    rw [ht]
    rfl
  simp_rw [same]
  exact scaled_compressedConvolution_L2_tendsto hab (zeroExtend_memLp hg)

theorem graph_approximation [CompleteSpace W] (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    {u : ℝ → W} {g : ℝ → StrongDual ℝ W}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative I a b u g) :
    (∀ n, ContDiff ℝ ∞ (regularizedForm a b hab u n)) ∧
    (∀ n, ContDiff ℝ ∞ (regularizedDual a b hab g n)) ∧
    (∀ n t, t ∈ Icc a b → formPivot I (deriv (regularizedForm a b hab u n) t) =
      regularizedDual a b hab g n t) ∧
    Tendsto (fun n => eLpNorm (regularizedForm a b hab u n - u) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (regularizedDual a b hab g n - g) 2 (timeMeasure a b)) atTop (𝓝 0) :=
  ⟨regularizedForm_contDiff hab hu, regularizedDual_contDiff hab hg,
    fun n _ ht => regularized_graph I hab hu weak n ht,
    regularizedForm_L2_tendsto hab hu, regularizedDual_L2_tendsto hab hg⟩

theorem exists_graph_approximation [CompleteSpace W] (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b)
    {u : ℝ → W} {g : ℝ → StrongDual ℝ W}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative I a b u g) :
    ∃ (v : ℕ → ℝ → W) (h : ℕ → ℝ → StrongDual ℝ W),
      (∀ n, ContDiff ℝ ∞ (v n)) ∧ (∀ n, ContDiff ℝ ∞ (h n)) ∧
      (∀ n t, t ∈ Icc a b → formPivot I (deriv (v n) t) = h n t) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (h n - g) 2 (timeMeasure a b)) atTop (𝓝 0) :=
  ⟨regularizedForm a b hab u, regularizedDual a b hab g, graph_approximation I hab hu hg weak⟩

theorem HasWeakTimeDerivative.congr (I : W →L[ℝ] X) {a b : ℝ}
    {u v : ℝ → W} {g h : ℝ → StrongDual ℝ W}
    (weak : HasWeakTimeDerivative I a b u g)
    (uv : u =ᵐ[timeMeasure a b] v) (gh : g =ᵐ[timeMeasure a b] h) :
    HasWeakTimeDerivative I a b v h := by
  intro θ smooth compact support
  have first : (∫ t, deriv θ t • formPivot I (u t) ∂timeMeasure a b) =
      ∫ t, deriv θ t • formPivot I (v t) ∂timeMeasure a b :=
    integral_congr_ae (uv.mono fun t same => congrArg (fun z => deriv θ t • formPivot I z) same)
  have second : (∫ t, θ t • g t ∂timeMeasure a b) =
      ∫ t, θ t • h t ∂timeMeasure a b :=
    integral_congr_ae (gh.mono fun t same => congrArg (fun z => θ t • z) same)
  rw [← first, ← second]
  exact weak θ smooth compact support

end

end Navier.Semantics.FreeSurfaceHilbertTimeRegularization
