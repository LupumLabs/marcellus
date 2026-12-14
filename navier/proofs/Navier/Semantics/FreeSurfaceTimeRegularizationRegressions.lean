import Navier.Semantics.FreeSurfaceTimeRegularization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Navier.Semantics.FreeSurfaceTimeRegularizationRegressions

open Set Filter MeasureTheory
open FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
open scoped Topology ENNReal Convolution ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem first_compression_at_arbitrary_real_cell {a b : ℝ} (hab : a < b) :
    epsilon a b 0 = (b - a) / 16 ∧ compression a b 0 = 3 / 4 ∧
      timeMap a b 0 a = a + (b - a) / 8 ∧
      timeMap a b 0 b = b - (b - a) / 8 := by
  have length := (sub_pos.mpr hab).ne'
  have eps : epsilon a b 0 = (b - a) / 16 := by norm_num [epsilon]
  have factor : compression a b 0 = 3 / 4 := by
    calc
      _ = 1 - (1 / 4) * ((b - a) / (b - a)) := by unfold compression; rw [eps]; ring
      _ = _ := by rw [div_self length]; norm_num
  refine ⟨eps, factor, ?_, ?_⟩
  · rw [(timeMap_endpoints hab 0).1, eps]
    ring
  · rw [(timeMap_endpoints hab 0).2, eps]
    ring

theorem closed_cell_has_strict_original_test_support {a b t : ℝ} (hab : a < b)
    (n : ℕ) (ht : t ∈ Icc a b) :
    HasCompactSupport (fun s => kernel a b hab n (timeMap a b n t - s)) ∧
      tsupport (fun s => kernel a b hab n (timeMap a b n t - s)) ⊆ Ioo a b :=
  ⟨kernel_test_compact hab n ht, kernel_test_support hab n ht⟩

theorem original_test_derivative_has_negative_sign (a b : ℝ) (hab : a < b)
    (n : ℕ) (t s : ℝ) :
    deriv (fun y => kernel a b hab n (timeMap a b n t - y)) s =
      -deriv (kernel a b hab n) (timeMap a b n t - s) :=
  kernel_test_deriv a b hab n _ s

private theorem test_endpoint_zero {a b : ℝ} {θ : ℝ → ℝ}
    (support : tsupport θ ⊆ Ioo a b) : θ a = 0 ∧ θ b = 0 := by
  constructor
  · apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (lt_irrefl a) (support h).1
  · apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (lt_irrefl b) (support h).2

private theorem affine_scalar_test {a b : ℝ} (hab : a < b) {θ : ℝ → ℝ}
    (smooth : ContDiff ℝ ∞ θ) (support : tsupport θ ⊆ Ioo a b) :
    (∫ t, deriv θ t * t ∂timeMeasure a b) = -(∫ t, θ t ∂timeMeasure a b) := by
  have ends := test_endpoint_zero support
  have derivativeContinuous := smooth.continuous_deriv (by norm_num)
  have integration := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := θ) (u' := deriv θ) (v := fun t : ℝ => t) (v' := fun _ => (1 : ℝ))
    smooth.continuous.continuousOn continuous_id.continuousOn
    (fun t _ => (smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (fun t _ => hasDerivAt_id t) (derivativeContinuous.intervalIntegrable a b) intervalIntegrable_const
  change (∫ t in Icc a b, deriv θ t * t) = -(∫ t in Icc a b, θ t)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
  simp only [mul_one, ends.1, ends.2, zero_mul, sub_self, zero_sub] at integration
  linarith

theorem affine_form_history_has_actual_weak_derivative (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) :
    HasWeakTimeDerivative p a b (fun t => t • v) (fun _ => formPivot p v) := by
  intro θ smooth _ support
  simp_rw [map_smul, smul_smul, integral_smul_const]
  rw [affine_scalar_test hab smooth support, neg_smul]

private theorem affine_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (v : E) : MemLp (fun t : ℝ => t • v) 2 (timeMeasure a b) := by
  apply MemLp.of_bound (by fun_prop) ((|a| + |b|) * ‖v‖)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  apply abs_le.mpr
  constructor
  · have lower := neg_abs_le a
    have nonnegative := abs_nonneg b
    linarith [ht.1]
  · have upper := le_abs_self b
    have nonnegative := abs_nonneg a
    linarith [ht.2]

theorem affine_history_constructs_actual_graph_approximation (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) :
    (∀ n t, t ∈ Icc a b →
      formPivot p (deriv (regularizedForm p a b hab (fun s => s • v) n) t) =
        regularizedDual p a b hab (fun _ => formPivot p v) n t) ∧
      Tendsto (fun n => eLpNorm (regularizedForm p a b hab (fun s => s • v) n -
        (fun s => s • v)) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (regularizedDual p a b hab (fun _ => formPivot p v) n -
        (fun _ => formPivot p v)) 2 (timeMeasure a b)) atTop (𝓝 0) := by
  exact (graph_approximation p hab (affine_memLp a b v) (memLp_const _)
    (affine_form_history_has_actual_weak_derivative p hab v)).2.2

theorem zero_history_has_actual_weak_derivative (p : Point) (a b : ℝ) :
    HasWeakTimeDerivative p a b 0 0 := by
  intro θ _ _ _
  simp

theorem zero_histories_regularize_to_zero (p : Point) (a b : ℝ) (hab : a < b)
    (n : ℕ) (t : ℝ) :
    regularizedForm p a b hab 0 n t = 0 ∧ regularizedDual p a b hab 0 n t = 0 := by
  simp [regularizedForm, regularizedDual, smooth_eq_integral]

private theorem update_ae {E : Type*} (a b : ℝ) (f : ℝ → E) (x : E) :
    Function.update f a x =ᵐ[timeMeasure a b] f := by
  classical
  letI : NoAtoms (timeMeasure a b) := by unfold timeMeasure; infer_instance
  filter_upwards [Measure.ae_ne (timeMeasure a b) a] with t ht
  exact Function.update_of_ne ht _ _

theorem arbitrary_raw_endpoint_values_preserve_weak_identity (p : Point) {a b : ℝ}
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (weak : HasWeakTimeDerivative p a b u g) (x : W p) (y : StrongDual ℝ (W p)) :
    HasWeakTimeDerivative p a b (Function.update u a x) (Function.update g a y) := by
  classical
  exact weak.congr p (update_ae a b u x).symm (update_ae a b g y).symm

theorem terminal_raw_endpoint_value_preserves_weak_identity (p : Point) {a b : ℝ}
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (weak : HasWeakTimeDerivative p a b u g) (x : W p) :
    HasWeakTimeDerivative p a b (Function.update u b x) g := by
  classical
  letI : NoAtoms (timeMeasure a b) := by unfold timeMeasure; infer_instance
  have same : u =ᵐ[timeMeasure a b] Function.update u b x := by
    filter_upwards [Measure.ae_ne (timeMeasure a b) b] with t ht
    rw [Function.update_of_ne ht]
  exact weak.congr p same ae_eq_rfl

theorem arbitrary_raw_endpoint_values_preserve_regularizations (p : Point)
    (a b : ℝ) (hab : a < b) (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (x : W p) (y : StrongDual ℝ (W p)) (n : ℕ) (t : ℝ) :
    regularizedForm p a b hab (Function.update u a x) n t = regularizedForm p a b hab u n t ∧
      regularizedDual p a b hab (Function.update g a y) n t = regularizedDual p a b hab g n t := by
  classical
  constructor
  · unfold regularizedForm
    rw [smooth_eq_integral, smooth_eq_integral]
    apply integral_congr_ae
    exact (update_ae a b u x).mono (fun s same => congrArg (fun z => kernel a b hab n (timeMap a b n t - s) • z) same)
  · unfold regularizedDual
    rw [smooth_eq_integral, smooth_eq_integral]
    congr 1
    apply integral_congr_ae
    exact (update_ae a b g y).mono (fun s same => congrArg (fun z => kernel a b hab n (timeMap a b n t - s) • z) same)

theorem constant_dual_regularizes_with_exact_compression (p : Point) {a b t : ℝ}
    (hab : a < b) (g : StrongDual ℝ (W p)) (n : ℕ) (ht : t ∈ Icc a b) :
    regularizedDual p a b hab (fun _ => g) n t = compression a b n • g := by
  have outside : ∀ s, s ∉ Icc a b → kernel a b hab n (timeMap a b n t - s) = 0 := by
    intro s hs
    apply image_eq_zero_of_notMem_tsupport (f := fun x => kernel a b hab n (timeMap a b n t - x))
    intro member
    exact hs (Ioo_subset_Icc_self (kernel_test_support hab n ht member))
  have mass : (∫ s, kernel a b hab n (timeMap a b n t - s) ∂timeMeasure a b) = 1 := by
    unfold timeMeasure
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside,
      integral_sub_left_eq_self (kernel a b hab n), kernel_integral]
  unfold regularizedDual
  rw [smooth_eq_integral, integral_smul_const, mass, one_smul]

theorem affine_history_first_dual_needs_chain_factor (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) (nonzero : v ≠ 0) :
    regularizedDual p a b hab (fun _ => formPivot p v) 0 a = (3 / 4 : ℝ) • formPivot p v ∧
      regularizedDual p a b hab (fun _ => formPivot p v) 0 a ≠ formPivot p v := by
  have factor := (first_compression_at_arbitrary_real_cell hab).2.1
  rw [constant_dual_regularizes_with_exact_compression p hab _ 0 ⟨le_rfl, hab.le⟩, factor]
  refine ⟨rfl, ?_⟩
  have injective : Function.Injective (formPivot p) :=
    (pivot_injective p).comp (stateInclusion_injective p)
  have dualNonzero : formPivot p v ≠ 0 := by
    intro same
    apply nonzero
    apply injective
    simpa only [map_zero] using same
  intro same
  have norms := congrArg norm same
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] at norms
  have positive := norm_pos_iff.mpr dualNonzero
  linarith

private def boundaryBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem zero_extension_has_nonzero_boundary_test_defect :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo (-1 : ℝ) 2 ∧
      (∫ t, deriv θ t * zeroExtend 0 1 (fun _ => (1 : ℝ)) t ∂timeMeasure (-1) 2) = -1 := by
  have smooth : ContDiff ℝ ∞ (fun s => boundaryBump s) := boundaryBump.contDiff
  refine ⟨boundaryBump, smooth, boundaryBump.hasCompactSupport, ?_, ?_⟩
  · rw [boundaryBump.tsupport_eq, Real.closedBall_eq_Icc]
    norm_num only [boundaryBump, sub_zero, zero_sub, zero_add]
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  · have origin : boundaryBump 0 = 1 := boundaryBump.one_of_mem_closedBall (by
      norm_num [Metric.mem_closedBall, boundaryBump])
    have endpoint : boundaryBump 1 = 0 := boundaryBump.zero_of_le_dist (by
      norm_num [boundaryBump, Real.dist_eq])
    have indicator : (fun t => deriv (fun s => boundaryBump s) t * zeroExtend 0 1 (fun _ => (1 : ℝ)) t) =
        (Icc (0 : ℝ) 1).indicator (deriv (fun s => boundaryBump s)) := by
      funext t
      by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [zeroExtend, ht]
    rw [indicator]
    unfold timeMeasure
    rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc (by norm_num) (by norm_num)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have fundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (fun _ _ => (smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      ((smooth.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
    simpa only [endpoint, origin, zero_sub] using fundamental

/-! Exact public statement guards retain the original binder names. -/

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (a b : ℝ),
    Measure ℝ :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure

example : ∀ (a b : ℝ),
    IsFiniteMeasure (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasureFinite

example : ∀ (p : Point),
    W p →L[ℝ] StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.formPivot

example : ∀ (p : Point) (a b : ℝ)
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p)),
    Prop :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative

example : ∀ (a b : ℝ) (n : ℕ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.epsilon

example : ∀ (a b : ℝ) (n : ℕ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compression

example : ∀ (a b : ℝ) (n : ℕ) (t : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMap

example : ∀ {a b : ℝ} (hab : a < b) (n : ℕ),
    0 < epsilon a b n :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_pos

example : ∀ {a b : ℝ} (hab : a < b) (n : ℕ),
    epsilon a b n ≤ (b - a) / 16 :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_le

example : ∀ {a b : ℝ} (hab : a < b) (n : ℕ),
    compression a b n * (b - a) = b - a - 4 * epsilon a b n :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compression_mul_length

example : ∀ {a b : ℝ} (hab : a < b) (n : ℕ),
    3 / 4 ≤ compression a b n ∧ compression a b n < 1 :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compression_bounds

example : ∀ {a b : ℝ} (hab : a < b) (n : ℕ),
    timeMap a b n a = a + 2 * epsilon a b n ∧
      timeMap a b n b = b - 2 * epsilon a b n :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_endpoints

example : ∀ {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b),
    timeMap a b n t ∈ Icc (a + 2 * epsilon a b n) (b - 2 * epsilon a b n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_mem

example : ∀ {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b),
    |timeMap a b n t - t| ≤ 2 * epsilon a b n :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_sub_bound

example : ∀ (a b : ℝ),
    Tendsto (epsilon a b) atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_tendsto

example : ∀ (a b : ℝ),
    Tendsto (compression a b) atTop (𝓝 1) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compression_tendsto

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ),
    ContDiffBump (0 : ℝ) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernelBump

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ),
    ℝ → ℝ :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ) (t : ℝ),
    0 ≤ kernel a b hab n t :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_nonneg

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ),
    ContDiff ℝ ∞ (kernel a b hab n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_smooth

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ),
    HasCompactSupport (kernel a b hab n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_compact

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ),
    ∫ t, kernel a b hab n t = 1 :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_integral

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ),
    tsupport (kernel a b hab n) = Icc (-epsilon a b n) (epsilon a b n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_tsupport

example : ∀ {E : Type*} [Zero E] (a b : ℝ) (f : ℝ → E),
    ℝ → E :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ),
    ℝ → E :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.smooth

example : ∀ (p : Point) (a b : ℝ) (hab : a < b)
    (u : ℝ → W p) (n : ℕ) (t : ℝ),
    W p :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm

example : ∀ (p : Point) (a b : ℝ) (hab : a < b)
    (g : ℝ → StrongDual ℝ (W p)) (n : ℕ) (t : ℝ),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual

example : ∀ {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)),
    MemLp (zeroExtend a b f) 2 volume :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_memLp

example : ∀ {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)),
    Integrable (zeroExtend a b f) volume :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_integrable

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ) (x : ℝ),
    smooth a b hab f n x =
      ∫ s, kernel a b hab n (x - s) • f s ∂timeMeasure a b :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.smooth_eq_integral

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ),
    ContDiff ℝ ∞ (smooth a b hab f n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.smooth_contDiff

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b))
    (n : ℕ) (x : ℝ),
    HasDerivAt (smooth a b hab f n)
      (∫ s, deriv (kernel a b hab n) (x - s) • f s ∂timeMeasure a b) x :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.smooth_hasDerivAt

example : ∀ {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b),
    tsupport (fun s => kernel a b hab n (timeMap a b n t - s)) ⊆ Ioo a b :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_support

example : ∀ (a b : ℝ) (hab : a < b) (n : ℕ) (x s : ℝ),
    deriv (fun y => kernel a b hab n (x - y)) s =
      -deriv (kernel a b hab n) (x - s) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_deriv

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} (hu : MemLp u 2 (timeMeasure a b)) (n : ℕ),
    ContDiff ℝ ∞ (regularizedForm p a b hab u n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm_contDiff

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {g : ℝ → StrongDual ℝ (W p)} (hg : MemLp g 2 (timeMeasure a b)) (n : ℕ),
    ContDiff ℝ ∞ (regularizedDual p a b hab g n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual_contDiff

example : ∀ {a b t : ℝ} (hab : a < b) (n : ℕ) (ht : t ∈ Icc a b),
    HasCompactSupport (fun s => kernel a b hab n (timeMap a b n t - s)) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_compact

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (weak : HasWeakTimeDerivative p a b u g)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b),
    formPivot p (deriv (regularizedForm p a b hab u n) t) =
      regularizedDual p a b hab g n t :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.regularized_graph

example : ∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) (n : ℕ),
    eLpNorm (kernel a b hab n ⋆ f : ℝ → E) 2 volume ≤ eLpNorm f 2 volume :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.convolution_L2_contraction

example : ∀ {a b : ℝ} (hab : a < b) (n : ℕ),
    Measure.map (timeMap a b n) volume =
      ENNReal.ofReal (compression a b n)⁻¹ • volume :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_map_volume

example : ∀ {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : AEStronglyMeasurable f volume) (n : ℕ),
    eLpNorm (f ∘ timeMap a b n) 2 (timeMeasure a b) ^ 2 ≤
      (4 / 3 : ℝ≥0∞) * eLpNorm f 2 volume ^ 2 :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.affine_pullback_L2_sq

example : ∀ {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : AEStronglyMeasurable f volume) (n : ℕ),
    eLpNorm (f ∘ timeMap a b n) 2 (timeMeasure a b) ≤ 2 * eLpNorm f 2 volume :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.affine_pullback_L2

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ),
    ℝ → E :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution

example : ∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume) (n : ℕ),
    ContDiff ℝ ∞ (compressedConvolution a b hab f n) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_contDiff

example : ∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume) (n : ℕ),
    eLpNorm (compressedConvolution a b hab f n) 2 (timeMeasure a b) ≤
      2 * eLpNorm f 2 volume :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_L2

example : ∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume) (n : ℕ),
    MemLp (compressedConvolution a b hab f n) 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_memLp

example : ∀ (a b t : ℝ),
    Tendsto (fun n => timeMap a b n t) atTop (𝓝 t) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_tendsto

example : ∀ (a b : ℝ) (hab : a < b),
    Tendsto (fun n => Function.support (kernel a b hab n)) atTop (𝓝 (0 : ℝ)).smallSets :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.kernel_support_tendsto

example : ∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : Continuous f) (t : ℝ),
    Tendsto (fun n => compressedConvolution a b hab f n t) atTop (𝓝 (f t)) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_tendsto_pointwise

example : ∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : MemLp f 2 volume),
    Tendsto (fun n => eLpNorm (compressedConvolution a b hab f n - f) 2 (timeMeasure a b))
      atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_L2_tendsto

example : ∀ {E : Type*} [Zero E] (a b : ℝ) (f : ℝ → E),
    zeroExtend a b f =ᵐ[timeMeasure a b] f :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_ae

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} (hu : MemLp u 2 (timeMeasure a b)),
    Tendsto (fun n => eLpNorm (regularizedForm p a b hab u n - u) 2 (timeMeasure a b))
      atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm_L2_tendsto

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {g : ℝ → StrongDual ℝ (W p)} (hg : MemLp g 2 (timeMeasure a b)),
    Tendsto (fun n => eLpNorm (regularizedDual p a b hab g n - g) 2 (timeMeasure a b))
      atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual_L2_tendsto

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g),
    (∀ n, ContDiff ℝ ∞ (regularizedForm p a b hab u n)) ∧
    (∀ n, ContDiff ℝ ∞ (regularizedDual p a b hab g n)) ∧
    (∀ n t, t ∈ Icc a b → formPivot p (deriv (regularizedForm p a b hab u n) t) =
      regularizedDual p a b hab g n t) ∧
    Tendsto (fun n => eLpNorm (regularizedForm p a b hab u n - u) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (regularizedDual p a b hab g n - g) 2 (timeMeasure a b)) atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.graph_approximation

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g),
    ∃ (v : ℕ → ℝ → W p) (h : ℕ → ℝ → StrongDual ℝ (W p)),
      (∀ n, ContDiff ℝ ∞ (v n)) ∧ (∀ n, ContDiff ℝ ∞ (h n)) ∧
      (∀ n t, t ∈ Icc a b → formPivot p (deriv (v n) t) = h n t) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (h n - g) 2 (timeMeasure a b)) atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.exists_graph_approximation

example : ∀ (p : Point) {a b : ℝ}
    {u v : ℝ → W p} {g h : ℝ → StrongDual ℝ (W p)}
    (weak : HasWeakTimeDerivative p a b u g)
    (uv : u =ᵐ[timeMeasure a b] v) (gh : g =ᵐ[timeMeasure a b] h),
    HasWeakTimeDerivative p a b v h :=
  @Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative.congr

example : ∀ {a b : ℝ} (hab : a < b),
    epsilon a b 0 = (b - a) / 16 ∧ compression a b 0 = 3 / 4 ∧
      timeMap a b 0 a = a + (b - a) / 8 ∧
      timeMap a b 0 b = b - (b - a) / 8 :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.first_compression_at_arbitrary_real_cell

example : ∀ {a b t : ℝ} (hab : a < b)
    (n : ℕ) (ht : t ∈ Icc a b),
    HasCompactSupport (fun s => kernel a b hab n (timeMap a b n t - s)) ∧
      tsupport (fun s => kernel a b hab n (timeMap a b n t - s)) ⊆ Ioo a b :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.closed_cell_has_strict_original_test_support

example : ∀ (a b : ℝ) (hab : a < b)
    (n : ℕ) (t s : ℝ),
    deriv (fun y => kernel a b hab n (timeMap a b n t - y)) s =
      -deriv (kernel a b hab n) (timeMap a b n t - s) :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.original_test_derivative_has_negative_sign

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p),
    HasWeakTimeDerivative p a b (fun t => t • v) (fun _ => formPivot p v) :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_form_history_has_actual_weak_derivative

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p),
    (∀ n t, t ∈ Icc a b →
      formPivot p (deriv (regularizedForm p a b hab (fun s => s • v) n) t) =
        regularizedDual p a b hab (fun _ => formPivot p v) n t) ∧
      Tendsto (fun n => eLpNorm (regularizedForm p a b hab (fun s => s • v) n -
        (fun s => s • v)) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (regularizedDual p a b hab (fun _ => formPivot p v) n -
        (fun _ => formPivot p v)) 2 (timeMeasure a b)) atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_history_constructs_actual_graph_approximation

example : ∀ (p : Point) (a b : ℝ),
    HasWeakTimeDerivative p a b 0 0 :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_history_has_actual_weak_derivative

example : ∀ (p : Point) (a b : ℝ) (hab : a < b)
    (n : ℕ) (t : ℝ),
    regularizedForm p a b hab 0 n t = 0 ∧ regularizedDual p a b hab 0 n t = 0 :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_histories_regularize_to_zero

example : ∀ (p : Point) {a b : ℝ}
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (weak : HasWeakTimeDerivative p a b u g) (x : W p) (y : StrongDual ℝ (W p)),
    HasWeakTimeDerivative p a b (Function.update u a x) (Function.update g a y) :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_weak_identity

example : ∀ (p : Point) {a b : ℝ}
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (weak : HasWeakTimeDerivative p a b u g) (x : W p),
    HasWeakTimeDerivative p a b (Function.update u b x) g :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.terminal_raw_endpoint_value_preserves_weak_identity

example : ∀ (p : Point)
    (a b : ℝ) (hab : a < b) (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (x : W p) (y : StrongDual ℝ (W p)) (n : ℕ) (t : ℝ),
    regularizedForm p a b hab (Function.update u a x) n t = regularizedForm p a b hab u n t ∧
      regularizedDual p a b hab (Function.update g a y) n t = regularizedDual p a b hab g n t :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_regularizations

example : ∀ (p : Point) {a b t : ℝ}
    (hab : a < b) (g : StrongDual ℝ (W p)) (n : ℕ) (ht : t ∈ Icc a b),
    regularizedDual p a b hab (fun _ => g) n t = compression a b n • g :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.constant_dual_regularizes_with_exact_compression

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) (nonzero : v ≠ 0),
    regularizedDual p a b hab (fun _ => formPivot p v) 0 a = (3 / 4 : ℝ) • formPivot p v ∧
      regularizedDual p a b hab (fun _ => formPivot p v) 0 a ≠ formPivot p v :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_history_first_dual_needs_chain_factor

example : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo (-1 : ℝ) 2 ∧
      (∫ t, deriv θ t * zeroExtend 0 1 (fun _ => (1 : ℝ)) t ∂timeMeasure (-1) 2) = -1 :=
  @Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_extension_has_nonzero_boundary_test_defect

end PublicStatementGuards

/-! Exact public axiom guards. -/

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasure

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasureFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMeasureFinite

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.formPivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.formPivot

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.epsilon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.epsilon

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compression

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMap

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_pos

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_le

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compression_mul_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compression_mul_length

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compression_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compression_bounds

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_mem

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_sub_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_sub_bound

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.epsilon_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compression_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compression_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernelBump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernelBump

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_smooth

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_compact

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_integral

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_tsupport

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.smooth

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_memLp

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_integrable

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.smooth_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.smooth_eq_integral

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.smooth_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.smooth_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.smooth_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.smooth_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_support

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_deriv

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_test_compact

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.regularized_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.regularized_graph

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.convolution_L2_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.convolution_L2_contraction

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_map_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_map_volume

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.affine_pullback_L2_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.affine_pullback_L2_sq

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.affine_pullback_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.affine_pullback_L2

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_L2

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_memLp

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.timeMap_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.kernel_support_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.kernel_support_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_tendsto_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_tendsto_pointwise

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.compressedConvolution_L2_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.zeroExtend_ae

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm_L2_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual_L2_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.exists_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.exists_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative.congr

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.first_compression_at_arbitrary_real_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.first_compression_at_arbitrary_real_cell

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.closed_cell_has_strict_original_test_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.closed_cell_has_strict_original_test_support

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.original_test_derivative_has_negative_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.original_test_derivative_has_negative_sign

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_form_history_has_actual_weak_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_form_history_has_actual_weak_derivative

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_history_constructs_actual_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_history_constructs_actual_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_history_has_actual_weak_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_history_has_actual_weak_derivative

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_histories_regularize_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_histories_regularize_to_zero

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.terminal_raw_endpoint_value_preserves_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.terminal_raw_endpoint_value_preserves_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_regularizations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_regularizations

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.constant_dual_regularizes_with_exact_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.constant_dual_regularizes_with_exact_compression

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_history_first_dual_needs_chain_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.affine_history_first_dual_needs_chain_factor

/-- info: 'Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_extension_has_nonzero_boundary_test_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceTimeRegularizationRegressions.zero_extension_has_nonzero_boundary_test_defect

end

end Navier.Semantics.FreeSurfaceTimeRegularizationRegressions
