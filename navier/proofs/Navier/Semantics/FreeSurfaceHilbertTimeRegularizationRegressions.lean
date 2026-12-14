import Navier.Semantics.FreeSurfaceHilbertTimeRegularization
import Navier.Semantics.FreeSurfaceTimeRegularization
import Navier.Semantics.FreeSurfaceModeStateSpace
import Navier.Semantics.FreeSurfaceModeFamilyRegressions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions

open Set Filter MeasureTheory
open FreeSurfaceHilbertTimeRegularization
open scoped Topology ENNReal Convolution ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {W X : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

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

theorem affine_form_history_has_actual_weak_derivative (I : W →L[ℝ] X) {a b : ℝ}
    (hab : a < b) (v : W) :
    HasWeakTimeDerivative I a b (fun t => t • v) (fun _ => formPivot I v) := by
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

theorem affine_history_constructs_actual_graph_approximation [CompleteSpace W] (I : W →L[ℝ] X) {a b : ℝ}
    (hab : a < b) (v : W) :
    (∀ n t, t ∈ Icc a b →
      formPivot I (deriv (regularizedForm a b hab (fun s => s • v) n) t) =
        regularizedDual a b hab (fun _ => formPivot I v) n t) ∧
      Tendsto (fun n => eLpNorm (regularizedForm a b hab (fun s => s • v) n -
        (fun s => s • v)) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (regularizedDual a b hab (fun _ => formPivot I v) n -
        (fun _ => formPivot I v)) 2 (timeMeasure a b)) atTop (𝓝 0) := by
  exact (graph_approximation I hab (affine_memLp a b v) (memLp_const _)
    (affine_form_history_has_actual_weak_derivative I hab v)).2.2

theorem zero_history_has_actual_weak_derivative (I : W →L[ℝ] X) (a b : ℝ) :
    HasWeakTimeDerivative I a b 0 0 := by
  intro θ _ _ _
  simp

theorem zero_histories_regularize_to_zero (a b : ℝ) (hab : a < b)
    (n : ℕ) (t : ℝ) :
    regularizedForm a b hab (0 : ℝ → W) n t = 0 ∧ regularizedDual a b hab (0 : ℝ → StrongDual ℝ W) n t = 0 := by
  simp [regularizedForm, regularizedDual, smooth_eq_integral]

private theorem update_ae {E : Type*} (a b : ℝ) (f : ℝ → E) (x : E) :
    Function.update f a x =ᵐ[timeMeasure a b] f := by
  classical
  letI : NoAtoms (timeMeasure a b) := by unfold timeMeasure; infer_instance
  filter_upwards [Measure.ae_ne (timeMeasure a b) a] with t ht
  exact Function.update_of_ne ht _ _

theorem arbitrary_raw_endpoint_values_preserve_weak_identity (I : W →L[ℝ] X) {a b : ℝ}
    {u : ℝ → W} {g : ℝ → StrongDual ℝ W}
    (weak : HasWeakTimeDerivative I a b u g) (x : W) (y : StrongDual ℝ W) :
    HasWeakTimeDerivative I a b (Function.update u a x) (Function.update g a y) := by
  classical
  exact weak.congr I (update_ae a b u x).symm (update_ae a b g y).symm

theorem terminal_raw_endpoint_value_preserves_weak_identity (I : W →L[ℝ] X) {a b : ℝ}
    {u : ℝ → W} {g : ℝ → StrongDual ℝ W}
    (weak : HasWeakTimeDerivative I a b u g) (x : W) :
    HasWeakTimeDerivative I a b (Function.update u b x) g := by
  classical
  letI : NoAtoms (timeMeasure a b) := by unfold timeMeasure; infer_instance
  have same : u =ᵐ[timeMeasure a b] Function.update u b x := by
    filter_upwards [Measure.ae_ne (timeMeasure a b) b] with t ht
    rw [Function.update_of_ne ht]
  exact weak.congr I same ae_eq_rfl

theorem arbitrary_raw_endpoint_values_preserve_regularizations
    (a b : ℝ) (hab : a < b) (u : ℝ → W) (g : ℝ → StrongDual ℝ W)
    (x : W) (y : StrongDual ℝ W) (n : ℕ) (t : ℝ) :
    regularizedForm a b hab (Function.update u a x) n t = regularizedForm a b hab u n t ∧
      regularizedDual a b hab (Function.update g a y) n t = regularizedDual a b hab g n t := by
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

theorem constant_dual_regularizes_with_exact_compression {a b t : ℝ}
    (hab : a < b) (g : StrongDual ℝ W) (n : ℕ) (ht : t ∈ Icc a b) :
    regularizedDual a b hab (fun _ => g) n t = compression a b n • g := by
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

def doubleInclusion : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

theorem doubleInclusion_apply (t : ℝ) : doubleInclusion t = 2 * t := rfl

theorem doubleInclusion_opNorm : ‖doubleInclusion‖ = 2 := by
  simp [doubleInclusion, norm_smul]

theorem double_gram_is_four : formPivot doubleInclusion 1 1 = 4 := by
  change inner ℝ (doubleInclusion 1) (doubleInclusion 1) = 4
  rw [real_inner_self_eq_norm_sq, doubleInclusion_apply]
  norm_num

theorem affine_double_history_needs_actual_chain_factor {a b : ℝ} (hab : a < b) :
    regularizedDual a b hab (fun _ => formPivot doubleInclusion 1) 0 a =
      (3 / 4 : ℝ) • formPivot doubleInclusion 1 ∧
    regularizedDual a b hab (fun _ => formPivot doubleInclusion 1) 0 a ≠ formPivot doubleInclusion 1 := by
  rw [constant_dual_regularizes_with_exact_compression hab _ 0 ⟨le_rfl,hab.le⟩,
    (first_compression_at_arbitrary_real_cell hab).2.1]
  refine ⟨rfl, ?_⟩
  intro same
  have evaluated := congrArg (fun ell : StrongDual ℝ ℝ => ell 1) same
  simp only [smul_apply, smul_eq_mul, double_gram_is_four] at evaluated
  norm_num at evaluated

theorem primary_pivot_specialization (p : FreeSurfaceHilbert.Point) :
    pivot (FreeSurfaceStateSpace.stateInclusion p) = FreeSurfaceStateSpace.pivot p := by
  ext x w
  rw [pivot_apply, FreeSurfaceStateSpace.pivot_apply]

theorem primary_formPivot_specialization (p : FreeSurfaceHilbert.Point) :
    formPivot (FreeSurfaceStateSpace.stateInclusion p) = FreeSurfaceTimeRegularization.formPivot p := by
  rw [formPivot, primary_pivot_specialization]
  rfl

theorem primary_original_weak_identity_specialization (p : FreeSurfaceHilbert.Point) (a b : ℝ)
    (u : ℝ → FreeSurfaceStateSpace.W p) (g : ℝ → StrongDual ℝ (FreeSurfaceStateSpace.W p)) :
    HasWeakTimeDerivative (FreeSurfaceStateSpace.stateInclusion p) a b u g ↔
      FreeSurfaceTimeRegularization.HasWeakTimeDerivative p a b u g := by
  unfold HasWeakTimeDerivative FreeSurfaceTimeRegularization.HasWeakTimeDerivative
  rw [primary_formPivot_specialization]
  rfl

theorem primary_regularizedForm_specialization (p : FreeSurfaceHilbert.Point)
    (a b : ℝ) (hab : a < b) (u : ℝ → FreeSurfaceStateSpace.W p) (n : ℕ) :
    regularizedForm a b hab u n = FreeSurfaceTimeRegularization.regularizedForm p a b hab u n := rfl

theorem primary_regularizedDual_specialization (p : FreeSurfaceHilbert.Point)
    (a b : ℝ) (hab : a < b) (g : ℝ → StrongDual ℝ (FreeSurfaceStateSpace.W p)) (n : ℕ) :
    regularizedDual a b hab g n = FreeSurfaceTimeRegularization.regularizedDual p a b hab g n := rfl

/-- The primary graph is derived from the generic result, not assumed as a premise. -/
theorem primary_graph_approximation_from_generic (p : FreeSurfaceHilbert.Point)
    {a b : ℝ} (hab : a < b) {u : ℝ → FreeSurfaceStateSpace.W p}
    {g : ℝ → StrongDual ℝ (FreeSurfaceStateSpace.W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : FreeSurfaceTimeRegularization.HasWeakTimeDerivative p a b u g) :
    (∀ n, ContDiff ℝ ∞ (FreeSurfaceTimeRegularization.regularizedForm p a b hab u n)) ∧
    (∀ n, ContDiff ℝ ∞ (FreeSurfaceTimeRegularization.regularizedDual p a b hab g n)) ∧
    (∀ n t, t ∈ Icc a b → FreeSurfaceTimeRegularization.formPivot p
      (deriv (FreeSurfaceTimeRegularization.regularizedForm p a b hab u n) t) =
        FreeSurfaceTimeRegularization.regularizedDual p a b hab g n t) ∧
    Tendsto (fun n => eLpNorm (FreeSurfaceTimeRegularization.regularizedForm p a b hab u n - u)
      2 (timeMeasure a b)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (FreeSurfaceTimeRegularization.regularizedDual p a b hab g n - g)
      2 (timeMeasure a b)) atTop (𝓝 0) := by
  have result := graph_approximation (FreeSurfaceStateSpace.stateInclusion p) hab hu hg
    ((primary_original_weak_identity_specialization p a b u g).mpr weak)
  simpa only [primary_regularizedForm_specialization, primary_regularizedDual_specialization,
    primary_formPivot_specialization] using result

theorem reversed_cell_weak_identity_is_vacuous (I : W →L[ℝ] X) {a b : ℝ}
    (reversed : b < a) (u : ℝ → W) (g : ℝ → StrongDual ℝ W) :
    timeMeasure a b = 0 ∧ HasWeakTimeDerivative I a b u g := by
  have empty : Icc a b = ∅ := Icc_eq_empty_of_lt reversed
  have measure : timeMeasure a b = 0 := by simp [timeMeasure, empty]
  refine ⟨measure, ?_⟩
  intro θ _ _ _
  simp [measure]

/-- Unit frequencies preserve both actual Hilbert norms and the included state. -/
theorem unit_frequency_state_and_form_isometries (p : FreeSurfaceHilbert.Point)
    (k : FreeSurfaceModeFamily.Frequency) (unit : FreeSurfaceModeFamily.waveNumber k = 1)
    (x : FreeSurfaceModeStateSpace.X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (w : FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    ‖FreeSurfaceModeStateSpace.stateUnit p k unit x‖ = ‖x‖ ∧
    ‖FreeSurfaceModeStateSpace.formStateUnit p k unit w‖ = ‖w‖ ∧
    FreeSurfaceModeStateSpace.stateUnit p k unit (FreeSurfaceModeStateSpace.stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w) =
      FreeSurfaceStateSpace.stateInclusion p (FreeSurfaceModeStateSpace.formStateUnit p k unit w) :=
  ⟨(FreeSurfaceModeStateSpace.stateUnit p k unit).norm_map x,
    (FreeSurfaceModeStateSpace.formStateUnit p k unit).norm_map w,
    FreeSurfaceModeStateSpace.stateInclusion_unit p k unit w⟩

theorem unitX_unitY_preserve_actual_state_and_form_norms (p : FreeSurfaceHilbert.Point)
    (x : FreeSurfaceModeStateSpace.X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) FreeSurfaceModeFamilyRegressions.unitX)
    (y : FreeSurfaceModeStateSpace.X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) FreeSurfaceModeFamilyRegressions.unitY)
    (v : FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) FreeSurfaceModeFamilyRegressions.unitX)
    (w : FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) FreeSurfaceModeFamilyRegressions.unitY) :
    ‖FreeSurfaceModeStateSpace.stateUnit p _ FreeSurfaceModeFamilyRegressions.unitX_waveNumber x‖ = ‖x‖ ∧
    ‖FreeSurfaceModeStateSpace.stateUnit p _ FreeSurfaceModeFamilyRegressions.unitY_waveNumber y‖ = ‖y‖ ∧
    ‖FreeSurfaceModeStateSpace.formStateUnit p _ FreeSurfaceModeFamilyRegressions.unitX_waveNumber v‖ = ‖v‖ ∧
    ‖FreeSurfaceModeStateSpace.formStateUnit p _ FreeSurfaceModeFamilyRegressions.unitY_waveNumber w‖ = ‖w‖ := by
  exact ⟨(FreeSurfaceModeStateSpace.stateUnit p _ _).norm_map x,
    (FreeSurfaceModeStateSpace.stateUnit p _ _).norm_map y,
    (FreeSurfaceModeStateSpace.formStateUnit p _ _).norm_map v,
    (FreeSurfaceModeStateSpace.formStateUnit p _ _).norm_map w⟩

/-- Form-dual transport is an explicit pullback through the form-state isometry. -/
theorem unit_form_gram_dual_pullback (p : FreeSurfaceHilbert.Point)
    (k : FreeSurfaceModeFamily.Frequency) (unit : FreeSurfaceModeFamily.waveNumber k = 1)
    (w : FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceModeStateSpace.unitFormDualPullback p k unit
      (formPivot (FreeSurfaceStateSpace.stateInclusion p)
        (FreeSurfaceModeStateSpace.formStateUnit p k unit w)) =
      formPivot (FreeSurfaceModeStateSpace.stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) w := by
  ext q
  rw [FreeSurfaceModeStateSpace.unitFormDualPullback_apply]
  change inner ℝ
    (FreeSurfaceStateSpace.stateInclusion p (FreeSurfaceModeStateSpace.formStateUnit p k unit w))
    (FreeSurfaceStateSpace.stateInclusion p (FreeSurfaceModeStateSpace.formStateUnit p k unit q)) =
      inner ℝ (FreeSurfaceModeStateSpace.stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k w)
        (FreeSurfaceModeStateSpace.stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k q)
  rw [
    ← FreeSurfaceModeStateSpace.stateInclusion_unit p k unit w,
    ← FreeSurfaceModeStateSpace.stateInclusion_unit p k unit q]
  exact (FreeSurfaceModeStateSpace.stateUnit p k unit).inner_map_map _ _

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

section PublicValueGuards

example (a b : ℝ) : timeMeasure a b = volume.restrict (Icc a b) := rfl

example (I : W →L[ℝ] X) (x : X) (w : W) : pivot I x w = inner ℝ x (I w) := rfl

example (I : W →L[ℝ] X) (v w : W) : formPivot I v w = inner ℝ (I v) (I w) := rfl

example (I : W →L[ℝ] X) (a b : ℝ) (u : ℝ → W) (g : ℝ → StrongDual ℝ W) :
    HasWeakTimeDerivative I a b u g =
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
        (∫ t, deriv θ t • formPivot I (u t) ∂timeMeasure a b) =
          -(∫ t, θ t • g t ∂timeMeasure a b)) := rfl

example (a b : ℝ) (n : ℕ) : epsilon a b n = (b - a) / (16 * ((n : ℝ) + 1)) := rfl

example (a b : ℝ) (n : ℕ) : compression a b n = 1 - 4 * epsilon a b n / (b - a) := rfl

example (a b t : ℝ) (n : ℕ) :
    timeMap a b n t = a + 2 * epsilon a b n + compression a b n * (t - a) := rfl

example (a b : ℝ) (hab : a < b) (n : ℕ) :
    (kernelBump a b hab n).rIn = epsilon a b n / 2 := rfl

example (a b : ℝ) (hab : a < b) (n : ℕ) :
    (kernelBump a b hab n).rOut = epsilon a b n := rfl

example (a b : ℝ) (hab : a < b) (n : ℕ) (t : ℝ) :
    kernel a b hab n t = (kernelBump a b hab n).normed volume t := rfl

example {E : Type*} [Zero E] (a b : ℝ) (f : ℝ → E) (t : ℝ) :
    zeroExtend a b f t = (Icc a b).indicator f t := rfl

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ) (t : ℝ) :
    smooth a b hab f n t = (kernel a b hab n ⋆ zeroExtend a b f) t := rfl

example (a b : ℝ) (hab : a < b) (u : ℝ → W) (n : ℕ) (t : ℝ) :
    regularizedForm a b hab u n t = smooth a b hab u n (timeMap a b n t) := rfl

example (a b : ℝ) (hab : a < b) (g : ℝ → StrongDual ℝ W) (n : ℕ) (t : ℝ) :
    regularizedDual a b hab g n t = compression a b n • smooth a b hab g n (timeMap a b n t) := rfl

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (f : ℝ → E) (n : ℕ) (t : ℝ) :
    compressedConvolution a b hab f n t = (kernel a b hab n ⋆ f) (timeMap a b n t) := rfl

example (t : ℝ) : doubleInclusion t = 2 * t := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions

noncomputable section
section PublicStatementGuards

universe u_1 u_2 u_3

example :
    Real → Real → MeasureTheory.Measure.{0} Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure

example :
    ∀ (_a _b : Real),
      MeasureTheory.IsFiniteMeasure.{0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasureFinite

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        [_inst : NormedAddCommGroup.{u_1} _W] →
          [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
            [_inst_2 : NormedAddCommGroup.{u_2} _X] →
              [_inst_3 : InnerProductSpace.{0, u_2} Real _X] →
                ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X →
                  ContinuousLinearMap.{0, 0, u_2, u_1} (RingHom.id.{0} Real) _X (StrongDual.{0, u_1} Real _W) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) (_x : _X) (_w : _W),
      Eq.{1}
        (DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
          (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I) _x)
          _w)
        (Inner.inner.{0, u_2} Real _x (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot_apply

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) (_x : _X),
      LE.le.{0}
        (Norm.norm.{u_1}
          (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_2 + 1, u_1 + 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{u_1, u_2} _I) _x))
        (HMul.hMul.{0, 0, 0} (Norm.norm.{max u_1 u_2} _I) (Norm.norm.{u_2} _x)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot_norm_le

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        [_inst : NormedAddCommGroup.{u_1} _W] →
          [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
            [_inst_2 : NormedAddCommGroup.{u_2} _X] →
              [_inst_3 : InnerProductSpace.{0, u_2} Real _X] →
                ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X →
                  ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) _W (StrongDual.{0, u_1} Real _W) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot

example :
    {_W : Type u_1} →
      {_X : Type u_2} →
        [_inst : NormedAddCommGroup.{u_1} _W] →
          [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
            [_inst_2 : NormedAddCommGroup.{u_2} _X] →
              [_inst_3 : InnerProductSpace.{0, u_2} Real _X] →
                ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X →
                  Real → Real → (Real → _W) → (Real → StrongDual.{0, u_1} Real _W) → Prop :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative

example :
    Real → Real → Nat → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon

example :
    Real → Real → Nat → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression

example :
    Real → Real → Nat → Real → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap

example :
    ∀ {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          LT.lt.{0} (OfNat.ofNat.{0} (nat_lit 0)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_pos

example :
    ∀ {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          LE.le.{0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n)
            (HDiv.hDiv.{0, 0, 0} (HSub.hSub.{0, 0, 0} _b _a) (OfNat.ofNat.{0} (nat_lit 16))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_le

example :
    ∀ {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          Eq.{1}
            (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression _a _b _n)
              (HSub.hSub.{0, 0, 0} _b _a))
            (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} _b _a)
              (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 4))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_mul_length

example :
    ∀ {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          And
            (LE.le.{0} (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 3)) : Real) (OfNat.ofNat.{0} (nat_lit 4)))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression _a _b _n))
            (LT.lt.{0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression _a _b _n)
              (OfNat.ofNat.{0} (nat_lit 1))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_bounds

example :
    ∀ {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          And
            (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _a)
              (HAdd.hAdd.{0, 0, 0} _a
                (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n))))
            (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _b)
              (HSub.hSub.{0, 0, 0} _b
                (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_endpoints

example :
    ∀ {_a _b _t : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
            Membership.mem.{0, 0}
              (Set.Icc.{0}
                (HAdd.hAdd.{0, 0, 0} _a
                  (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n)))
                (HSub.hSub.{0, 0, 0} _b
                  (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n))))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_mem

example :
    ∀ {_a _b _t : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
            LE.le.{0}
              (abs.{0} (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) _t))
              (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_sub_bound

example :
    ∀ (_a _b : Real),
      Filter.Tendsto.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b) Filter.atTop.{0}
        (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_tendsto

example :
    ∀ (_a _b : Real),
      Filter.Tendsto.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression _a _b) Filter.atTop.{0}
        (nhds.{0} (OfNat.ofNat.{0} (nat_lit 1))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_tendsto

example :
    (_a _b : Real) → LT.lt.{0} _a _b → Nat → ContDiffBump.{0} (0 : Real) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernelBump

example :
    (_a _b : Real) → LT.lt.{0} _a _b → Nat → Real → Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b) (_n : Nat) (_t : Real),
      LE.le.{0} (OfNat.ofNat.{0} (nat_lit 0)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n _t) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_nonneg

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b) (_n : Nat),
      ContDiff.{0, 0, 0} Real (WithTop.some.{0} Top.top.{0})
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_smooth

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b) (_n : Nat),
      HasCompactSupport.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_compact

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b) (_n : Nat),
      Eq.{1}
        (MeasureTheory.integral.{0, 0} MeasureTheory.MeasureSpace.volume.{0} fun (_t : Real) =>
          Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n _t)
        (OfNat.ofNat.{0} (nat_lit 1)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_integral

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b) (_n : Nat),
      Eq.{1} (tsupport.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n))
        (Set.Icc.{0} (Neg.neg.{0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b _n)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_tsupport

example :
    {_E : Type u_3} → [Zero.{u_3} _E] → Real → Real → (Real → _E) → Real → _E :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend

example :
    {_E : Type u_3} →
      [_inst : NormedAddCommGroup.{u_3} _E] →
        [NormedSpace.{0, u_3} Real _E] → (_a _b : Real) → LT.lt.{0} _a _b → (Real → _E) → Nat → Real → _E :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth

example :
    {_W : Type u_1} →
      [_inst : NormedAddCommGroup.{u_1} _W] →
        [InnerProductSpace.{0, u_1} Real _W] → (_a _b : Real) → LT.lt.{0} _a _b → (Real → _W) → Nat → Real → _W :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm

example :
    {_W : Type u_1} →
      [_inst : NormedAddCommGroup.{u_1} _W] →
        [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
          (_a _b : Real) → LT.lt.{0} _a _b → (Real → StrongDual.{0, u_1} Real _W) → Nat → Real → StrongDual.{0, u_1} Real _W :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] {_a _b : Real} {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.MemLp.{0, u_3} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend.{u_3} _a _b _f)
          (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0} :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_memLp

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] {_a _b : Real} {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.Integrable.{u_3, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend.{u_3} _a _b _f)
          MeasureTheory.MeasureSpace.volume.{0} :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_integrable

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] (_a _b : Real)
      (_hab : LT.lt.{0} _a _b) (_f : Real → _E) (_n : Nat) (_x : Real),
      Eq.{u_3 + 1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth.{u_3} _a _b _hab _f _n _x)
        (MeasureTheory.integral.{0, u_3} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)
          fun (_s : Real) =>
          HSMul.hSMul.{0, u_3, u_3}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n (HSub.hSub.{0, 0, 0} _x _s)) (_f _s)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_eq_integral

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] {_a _b : Real}
      (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        ∀ (_n : Nat),
          ContDiff.{0, 0, u_3} Real (WithTop.some.{0} Top.top.{0})
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth.{u_3} _a _b _hab _f _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_contDiff

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] {_a _b : Real}
      (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        ∀ (_n : Nat) (_x : Real),
          HasDerivAt.{0, u_3} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth.{u_3} _a _b _hab _f _n)
            (MeasureTheory.integral.{0, u_3} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)
              fun (_s : Real) =>
              HSMul.hSMul.{0, u_3, u_3}
                (deriv.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n)
                  (HSub.hSub.{0, 0, 0} _x _s))
                (_f _s))
            _x :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_hasDerivAt

example :
    ∀ {_a _b _t : Real} (_hab : LT.lt.{0} _a _b) (_n : Nat),
      Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
        HasSubset.Subset.{0}
          (tsupport.{0, 0} fun (_s : Real) =>
            Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n
              (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) _s))
          (Set.Ioo.{0} _a _b) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_support

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b) (_n : Nat) (_x _s : Real),
      Eq.{1}
        (deriv.{0, 0}
          (fun (_y : Real) =>
            Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n (HSub.hSub.{0, 0, 0} _x _y))
          _s)
        (Neg.neg.{0}
          (deriv.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n) (HSub.hSub.{0, 0, 0} _x _s))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_deriv

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W] {_a _b : Real}
      (_hab : LT.lt.{0} _a _b) {_u : Real → _W},
      MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        ∀ (_n : Nat),
          ContDiff.{0, 0, u_1} Real (WithTop.some.{0} Top.top.{0})
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab _u _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm_contDiff

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W] {_a _b : Real}
      (_hab : LT.lt.{0} _a _b) {_g : Real → StrongDual.{0, u_1} Real _W},
      MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        ∀ (_n : Nat),
          ContDiff.{0, 0, u_1} Real (WithTop.some.{0} Top.top.{0})
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab _g _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual_contDiff

example :
    ∀ {_a _b _t : Real} (_hab : LT.lt.{0} _a _b) (_n : Nat),
      Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
        HasCompactSupport.{0, 0} fun (_s : Real) =>
          Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n
            (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) _s) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_compact

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [CompleteSpace.{u_1} _W]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_u : Real → _W}
      {_g : Real → StrongDual.{0, u_1} Real _W},
      MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g →
          ∀ (_n : Nat) {_t : Real},
            Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
              Eq.{u_1 + 1}
                (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I)
                  (deriv.{0, u_1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab _u _n)
                    _t))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab _g _n _t) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularized_graph

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] [CompleteSpace.{u_3} _E]
      {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      MeasureTheory.AEStronglyMeasurable.{0, u_3} _f MeasureTheory.MeasureSpace.volume.{0} →
        ∀ (_n : Nat),
          LE.le.{0}
            (MeasureTheory.eLpNorm.{0, u_3}
              (MeasureTheory.convolution.{0, 0, 0, u_3, u_3}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n) _f
                (ContinuousLinearMap.lsmul.{0, u_3, 0} Real Real) MeasureTheory.MeasureSpace.volume.{0})
              (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0})
            (MeasureTheory.eLpNorm.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0}) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.convolution_L2_contraction

example :
    ∀ {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_n : Nat),
          Eq.{1}
            (MeasureTheory.Measure.map.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n)
              MeasureTheory.MeasureSpace.volume.{0})
            (HSMul.hSMul.{0, 0, 0}
              (ENNReal.ofReal (Inv.inv.{0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression _a _b _n)))
              MeasureTheory.MeasureSpace.volume.{0}) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_map_volume

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_f : Real → _E},
          MeasureTheory.AEStronglyMeasurable.{0, u_3} _f MeasureTheory.MeasureSpace.volume.{0} →
            ∀ (_n : Nat),
              LE.le.{0}
                (HPow.hPow.{0, 0, 0}
                  (MeasureTheory.eLpNorm.{0, u_3}
                    (Function.comp.{1, 1, u_3 + 1} _f (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n))
                    (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                  (OfNat.ofNat.{0} (nat_lit 2)))
                (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 4)) : ENNReal) (OfNat.ofNat.{0} (nat_lit 3)))
                  (HPow.hPow.{0, 0, 0}
                    (MeasureTheory.eLpNorm.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0})
                    (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.affine_pullback_L2_sq

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_f : Real → _E},
          MeasureTheory.AEStronglyMeasurable.{0, u_3} _f MeasureTheory.MeasureSpace.volume.{0} →
            ∀ (_n : Nat),
              LE.le.{0}
                (MeasureTheory.eLpNorm.{0, u_3}
                  (Function.comp.{1, 1, u_3 + 1} _f (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n))
                  (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                  (MeasureTheory.eLpNorm.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0})) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.affine_pullback_L2

example :
    {_E : Type u_3} →
      [_inst : NormedAddCommGroup.{u_3} _E] →
        [NormedSpace.{0, u_3} Real _E] → (_a _b : Real) → LT.lt.{0} _a _b → (Real → _E) → Nat → Real → _E :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] {_a _b : Real}
      (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0} →
        ∀ (_n : Nat),
          ContDiff.{0, 0, u_3} Real (WithTop.some.{0} Top.top.{0})
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution.{u_3} _a _b _hab _f _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_contDiff

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] [CompleteSpace.{u_3} _E]
      {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0} →
        ∀ (_n : Nat),
          LE.le.{0}
            (MeasureTheory.eLpNorm.{0, u_3}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution.{u_3} _a _b _hab _f _n)
              (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
            (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
              (MeasureTheory.eLpNorm.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0})) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_L2

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] [CompleteSpace.{u_3} _E]
      {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0} →
        ∀ (_n : Nat),
          MeasureTheory.MemLp.{0, u_3}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution.{u_3} _a _b _hab _f _n)
            (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_memLp

example :
    ∀ (_a _b _t : Real),
      Filter.Tendsto.{0, 0} (fun (_n : Nat) => Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t)
        Filter.atTop.{0} (nhds.{0} _t) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_tendsto

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b),
      Filter.Tendsto.{0, 0}
        (fun (_n : Nat) => Function.support.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n))
        Filter.atTop.{0} (Filter.smallSets.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_support_tendsto

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] [CompleteSpace.{u_3} _E]
      {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      Continuous.{0, u_3} _f →
        ∀ (_t : Real),
          Filter.Tendsto.{0, u_3}
            (fun (_n : Nat) =>
              Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution.{u_3} _a _b _hab _f _n _t)
            Filter.atTop.{0} (nhds.{u_3} (_f _t)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_tendsto_pointwise

example :
    ∀ {_E : Type u_3} [_inst : NormedAddCommGroup.{u_3} _E] [_inst_1 : NormedSpace.{0, u_3} Real _E] [CompleteSpace.{u_3} _E]
      {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_f : Real → _E},
      MeasureTheory.MemLp.{0, u_3} _f (OfNat.ofNat.{0} (nat_lit 2)) MeasureTheory.MeasureSpace.volume.{0} →
        Filter.Tendsto.{0, 0}
          (fun (_n : Nat) =>
            MeasureTheory.eLpNorm.{0, u_3}
              (HSub.hSub.{u_3, u_3, u_3}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution.{u_3} _a _b _hab _f _n) _f)
              (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
          Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_L2_tendsto

example :
    ∀ {_E : Type u_3} [_inst : Zero.{u_3} _E] (_a _b : Real) (_f : Real → _E),
      Filter.EventuallyEq.{0, u_3}
        (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend.{u_3} _a _b _f) _f :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_ae

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [CompleteSpace.{u_1} _W] {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_u : Real → _W},
      MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        Filter.Tendsto.{0, 0}
          (fun (_n : Nat) =>
            MeasureTheory.eLpNorm.{0, u_1}
              (HSub.hSub.{u_1, u_1, u_1}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab _u _n) _u)
              (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
          Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm_L2_tendsto

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W] {_a _b : Real}
      (_hab : LT.lt.{0} _a _b) {_g : Real → StrongDual.{0, u_1} Real _W},
      MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        Filter.Tendsto.{0, 0}
          (fun (_n : Nat) =>
            MeasureTheory.eLpNorm.{0, u_1}
              (HSub.hSub.{u_1, u_1, u_1}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab _g _n) _g)
              (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
          Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual_L2_tendsto

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [CompleteSpace.{u_1} _W]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real} (_hab : LT.lt.{0} _a _b) {_u : Real → _W}
      {_g : Real → StrongDual.{0, u_1} Real _W},
      MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
          Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g →
            And
              (∀ (_n : Nat),
                ContDiff.{0, 0, u_1} Real (WithTop.some.{0} Top.top.{0})
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab _u _n))
              (And
                (∀ (_n : Nat),
                  ContDiff.{0, 0, u_1} Real (WithTop.some.{0} Top.top.{0})
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab _g _n))
                (And
                  (∀ (_n : Nat) (_t : Real),
                    Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                      Eq.{u_1 + 1}
                        (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I)
                          (deriv.{0, u_1}
                            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab _u _n) _t))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab _g _n _t))
                  (And
                    (Filter.Tendsto.{0, 0}
                      (fun (_n : Nat) =>
                        MeasureTheory.eLpNorm.{0, u_1}
                          (HSub.hSub.{u_1, u_1, u_1}
                            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab _u _n) _u)
                          (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                      Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))
                    (Filter.Tendsto.{0, 0}
                      (fun (_n : Nat) =>
                        MeasureTheory.eLpNorm.{0, u_1}
                          (HSub.hSub.{u_1, u_1, u_1}
                            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab _g _n) _g)
                          (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                      Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.graph_approximation

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [CompleteSpace.{u_1} _W]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_u : Real → _W} {_g : Real → StrongDual.{0, u_1} Real _W},
          MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
            MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
              Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g →
                Exists.{u_1 + 1} fun (_v : Nat → Real → _W) =>
                  Exists.{u_1 + 1} fun (_h : Nat → Real → StrongDual.{0, u_1} Real _W) =>
                    And (∀ (_n : Nat), ContDiff.{0, 0, u_1} Real (WithTop.some.{0} Top.top.{0}) (_v _n))
                      (And (∀ (_n : Nat), ContDiff.{0, 0, u_1} Real (WithTop.some.{0} Top.top.{0}) (_h _n))
                        (And
                          (∀ (_n : Nat) (_t : Real),
                            Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                              Eq.{u_1 + 1}
                                (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I)
                                  (deriv.{0, u_1} (_v _n) _t))
                                (_h _n _t))
                          (And
                            (Filter.Tendsto.{0, 0}
                              (fun (_n : Nat) =>
                                MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_v _n) _u)
                                  (OfNat.ofNat.{0} (nat_lit 2))
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                              Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))
                            (Filter.Tendsto.{0, 0}
                              (fun (_n : Nat) =>
                                MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_h _n) _g)
                                  (OfNat.ofNat.{0} (nat_lit 2))
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                              Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.exists_graph_approximation

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real} {_u _v : Real → _W}
      {_g _h : Real → StrongDual.{0, u_1} Real _W},
      Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g →
        Filter.EventuallyEq.{0, u_1}
            (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _u _v →
          Filter.EventuallyEq.{0, u_1}
              (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _g _h →
            Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _v _h :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.congr

example :
    ∀ {_a _b : Real},
      LT.lt.{0} _a _b →
        And
          (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon _a _b (OfNat.ofNat.{0} (nat_lit 0)))
            (HDiv.hDiv.{0, 0, 0} (HSub.hSub.{0, 0, 0} _b _a) (OfNat.ofNat.{0} (nat_lit 16))))
          (And
            (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression _a _b (OfNat.ofNat.{0} (nat_lit 0)))
              (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 3)) : Real) (OfNat.ofNat.{0} (nat_lit 4))))
            (And
              (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b (OfNat.ofNat.{0} (nat_lit 0)) _a)
                (HAdd.hAdd.{0, 0, 0} _a (HDiv.hDiv.{0, 0, 0} (HSub.hSub.{0, 0, 0} _b _a) (OfNat.ofNat.{0} (nat_lit 8)))))
              (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b (OfNat.ofNat.{0} (nat_lit 0)) _b)
                (HSub.hSub.{0, 0, 0} _b (HDiv.hDiv.{0, 0, 0} (HSub.hSub.{0, 0, 0} _b _a) (OfNat.ofNat.{0} (nat_lit 8))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.first_compression_at_arbitrary_real_cell

example :
    ∀ {_a _b _t : Real} (_hab : LT.lt.{0} _a _b) (_n : Nat),
      Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
        And
          (HasCompactSupport.{0, 0} fun (_s : Real) =>
            Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n
              (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) _s))
          (HasSubset.Subset.{0}
            (tsupport.{0, 0} fun (_s : Real) =>
              Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n
                (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) _s))
            (Set.Ioo.{0} _a _b)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.closed_cell_has_strict_original_test_support

example :
    ∀ (_a _b : Real) (_hab : LT.lt.{0} _a _b) (_n : Nat) (_t _s : Real),
      Eq.{1}
        (deriv.{0, 0}
          (fun (_y : Real) =>
            Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n
              (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) _y))
          _s)
        (Neg.neg.{0}
          (deriv.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel _a _b _hab _n)
            (HSub.hSub.{0, 0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap _a _b _n _t) _s))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.original_test_derivative_has_negative_sign

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_v : _W),
          Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b
            (fun (_t : Real) => HSMul.hSMul.{0, u_1, u_1} _t _v) fun (_x : Real) =>
            DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) _v :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_form_history_has_actual_weak_derivative

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [CompleteSpace.{u_1} _W]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real} (_hab : LT.lt.{0} _a _b) (_v : _W),
      And
        (∀ (_n : Nat) (_t : Real),
          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
            Eq.{u_1 + 1}
              (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I)
                (deriv.{0, u_1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab
                    (fun (_s : Real) => HSMul.hSMul.{0, u_1, u_1} _s _v) _n)
                  _t))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab
                (fun (_x : Real) =>
                  DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) _v)
                _n _t))
        (And
          (Filter.Tendsto.{0, 0}
            (fun (_n : Nat) =>
              MeasureTheory.eLpNorm.{0, u_1}
                (HSub.hSub.{u_1, u_1, u_1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab
                    (fun (_s : Real) => HSMul.hSMul.{0, u_1, u_1} _s _v) _n)
                  fun (_s : Real) => HSMul.hSMul.{0, u_1, u_1} _s _v)
                (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
            Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))
          (Filter.Tendsto.{0, 0}
            (fun (_n : Nat) =>
              MeasureTheory.eLpNorm.{0, u_1}
                (HSub.hSub.{u_1, u_1, u_1}
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab
                    (fun (_x : Real) =>
                      DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) _v)
                    _n)
                  fun (_x : Real) =>
                  DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) _v)
                (OfNat.ofNat.{0} (nat_lit 2)) (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
            Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_history_constructs_actual_graph_approximation

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) (_a _b : Real),
      Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b
        (OfNat.ofNat.{u_1} (nat_lit 0)) (OfNat.ofNat.{u_1} (nat_lit 0)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_history_has_actual_weak_derivative

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W] (_a _b : Real)
      (_hab : LT.lt.{0} _a _b) (_n : Nat) (_t : Real),
      And
        (Eq.{u_1 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab
            (0 : Real → _W) _n _t)
          (OfNat.ofNat.{u_1} (nat_lit 0)))
        (Eq.{u_1 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab
            (0 : Real → StrongDual Real _W) _n _t)
          (OfNat.ofNat.{u_1} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_histories_regularize_to_zero

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real} {_u : Real → _W}
      {_g : Real → StrongDual.{0, u_1} Real _W},
      Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g →
        ∀ (_x : _W) (_y : StrongDual.{0, u_1} Real _W),
          Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b
            (Function.update.{1, u_1 + 1} _u _a _x) (Function.update.{1, u_1 + 1} _g _a _y) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_weak_identity

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real} {_u : Real → _W}
      {_g : Real → StrongDual.{0, u_1} Real _W},
      Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g →
        ∀ (_x : _W),
          Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b
            (Function.update.{1, u_1 + 1} _u _b _x) _g :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.terminal_raw_endpoint_value_preserves_weak_identity

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W] (_a _b : Real)
      (_hab : LT.lt.{0} _a _b) (_u : Real → _W) (_g : Real → StrongDual.{0, u_1} Real _W) (_x : _W) (_y : StrongDual.{0, u_1} Real _W)
      (_n : Nat) (_t : Real),
      And
        (Eq.{u_1 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab
            (Function.update.{1, u_1 + 1} _u _a _x) _n _t)
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{u_1} _a _b _hab _u _n _t))
        (Eq.{u_1 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab
            (Function.update.{1, u_1 + 1} _g _a _y) _n _t)
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab _g _n _t)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_regularizations

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W] {_a _b _t : Real}
      (_hab : LT.lt.{0} _a _b) (_g : StrongDual.{0, u_1} Real _W) (_n : Nat),
      Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
        Eq.{u_1 + 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{u_1} _a _b _hab (fun (_x : Real) => _g) _n _t)
          (HSMul.hSMul.{0, u_1, u_1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression _a _b _n) _g) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.constant_dual_regularizes_with_exact_compression

example :
    ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} Real) Real Real :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion

example :
    ∀ (_t : Real),
      Eq.{1} (DFunLike.coe.{1, 1, 1} Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion _t)
        (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2)) _t) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion_apply

example :
    Eq.{1} (Norm.norm.{0} Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion)
      (OfNat.ofNat.{0} (nat_lit 2)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion_opNorm

example :
    Eq.{1}
      (DFunLike.coe.{1, 1, 1}
        (DFunLike.coe.{1, 1, 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
            Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion)
          (OfNat.ofNat.{0} (nat_lit 1)))
        (OfNat.ofNat.{0} (nat_lit 1)))
      (OfNat.ofNat.{0} (nat_lit 4)) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.double_gram_is_four

example :
    ∀ {_a _b : Real} (_hab : LT.lt.{0} _a _b),
      And
        (Eq.{1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{0} _a _b _hab
            (fun (_x : Real) =>
              DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
                  Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion)
                (OfNat.ofNat.{0} (nat_lit 1)))
            (OfNat.ofNat.{0} (nat_lit 0)) _a)
          (HSMul.hSMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} ((OfNat.ofNat.{0} (nat_lit 3)) : Real) (OfNat.ofNat.{0} (nat_lit 4)))
            (DFunLike.coe.{1, 1, 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
                Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion)
              (OfNat.ofNat.{0} (nat_lit 1)))))
        (Ne.{1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{0} _a _b _hab
            (fun (_x : Real) =>
              DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
                  Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion)
                (OfNat.ofNat.{0} (nat_lit 1)))
            (OfNat.ofNat.{0} (nat_lit 0)) _a)
          (DFunLike.coe.{1, 1, 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
              Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion)
            (OfNat.ofNat.{0} (nat_lit 1)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_double_history_needs_actual_chain_factor

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot.{0, 0}
          (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p))
        (Navier.Semantics.FreeSurfaceStateSpace.pivot _p) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_pivot_specialization

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point),
      Eq.{1}
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
          (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p))
        (Navier.Semantics.FreeSurfaceTimeRegularization.formPivot _p) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_formPivot_specialization

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_a _b : Real) (_u : Real → Navier.Semantics.FreeSurfaceStateSpace.W _p)
      (_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceStateSpace.W _p)),
      Iff
        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{0, 0}
          (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) _a _b _u _g)
        (Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative _p _a _b _u _g) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_original_weak_identity_specialization

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_a _b : Real) (_hab : LT.lt.{0} _a _b)
      (_u : Real → Navier.Semantics.FreeSurfaceStateSpace.W _p) (_n : Nat),
      Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm.{0} _a _b _hab _u _n)
        (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm _p _a _b _hab _u _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_regularizedForm_specialization

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_a _b : Real) (_hab : LT.lt.{0} _a _b)
      (_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceStateSpace.W _p)) (_n : Nat),
      Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual.{0} _a _b _hab _g _n)
        (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual _p _a _b _hab _g _n) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_regularizedDual_specialization

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_a _b : Real} (_hab : LT.lt.{0} _a _b)
      {_u : Real → Navier.Semantics.FreeSurfaceStateSpace.W _p}
      {_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceStateSpace.W _p)},
      MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
        MeasureTheory.MemLp.{0, 0} _g (OfNat.ofNat.{0} (nat_lit 2))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
          Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative _p _a _b _u _g →
            And
              (∀ (_n : Nat),
                ContDiff.{0, 0, 0} Real (WithTop.some.{0} Top.top.{0})
                  (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm _p _a _b _hab _u _n))
              (And
                (∀ (_n : Nat),
                  ContDiff.{0, 0, 0} Real (WithTop.some.{0} Top.top.{0})
                    (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual _p _a _b _hab _g _n))
                (And
                  (∀ (_n : Nat) (_t : Real),
                    Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                      Eq.{1}
                        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceTimeRegularization.formPivot _p)
                          (deriv.{0, 0} (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm _p _a _b _hab _u _n) _t))
                        (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual _p _a _b _hab _g _n _t))
                  (And
                    (Filter.Tendsto.{0, 0}
                      (fun (_n : Nat) =>
                        MeasureTheory.eLpNorm.{0, 0}
                          (HSub.hSub.{0, 0, 0}
                            (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedForm _p _a _b _hab _u _n) _u)
                          (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                      Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))
                    (Filter.Tendsto.{0, 0}
                      (fun (_n : Nat) =>
                        MeasureTheory.eLpNorm.{0, 0}
                          (HSub.hSub.{0, 0, 0}
                            (Navier.Semantics.FreeSurfaceTimeRegularization.regularizedDual _p _a _b _hab _g _n) _g)
                          (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                      Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_graph_approximation_from_generic

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _b _a →
        ∀ (_u : Real → _W) (_g : Real → StrongDual.{0, u_1} Real _W),
          And (Eq.{1} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) (OfNat.ofNat.{0} (nat_lit 0)))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.reversed_cell_weak_identity_is_vacuous

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_unit : Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber _k) (OfNat.ofNat.{0} (nat_lit 1)))
      (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k) (_w : Navier.Semantics.FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k),
      And
        (Eq.{1} (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit _p _k _unit) _x))
          (Norm.norm.{0} _x))
        (And
          (Eq.{1}
            (Norm.norm.{0} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit _p _k _unit) _w))
            (Norm.norm.{0} _w))
          (Eq.{1}
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit _p _k _unit)
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k) _w))
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p)
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit _p _k _unit) _w)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unit_frequency_state_and_form_isometries

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point)
      (_x : Navier.Semantics.FreeSurfaceModeStateSpace.X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX)
      (_y : Navier.Semantics.FreeSurfaceModeStateSpace.X (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY)
      (_v : Navier.Semantics.FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX)
      (_w : Navier.Semantics.FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY),
      And
        (Eq.{1}
          (Norm.norm.{0}
            (DFunLike.coe.{1, 1, 1}
              (Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit _p
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX
                Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX_waveNumber)
              _x))
          (Norm.norm.{0} _x))
        (And
          (Eq.{1}
            (Norm.norm.{0}
              (DFunLike.coe.{1, 1, 1}
                (Navier.Semantics.FreeSurfaceModeStateSpace.stateUnit _p
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY
                  Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY_waveNumber)
                _y))
            (Norm.norm.{0} _y))
          (And
            (Eq.{1}
              (Norm.norm.{0}
                (DFunLike.coe.{1, 1, 1}
                  (Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit _p
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitX_waveNumber)
                  _v))
              (Norm.norm.{0} _v))
            (Eq.{1}
              (Norm.norm.{0}
                (DFunLike.coe.{1, 1, 1}
                  (Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit _p
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY
                    Navier.Semantics.FreeSurfaceModeFamilyRegressions.unitY_waveNumber)
                  _w))
              (Norm.norm.{0} _w)))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unitX_unitY_preserve_actual_state_and_form_norms

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_unit : Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber _k) (OfNat.ofNat.{0} (nat_lit 1)))
      (_w : Navier.Semantics.FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback _p _k _unit)
          (DFunLike.coe.{1, 1, 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
              (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p))
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit _p _k _unit) _w)))
        (DFunLike.coe.{1, 1, 1}
          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
            (Navier.Semantics.FreeSurfaceModeStateSpace.stateInclusion (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k))
          _w) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unit_form_gram_dual_pullback

example :
    Exists.{1} fun (_θ : Real → Real) =>
      And (ContDiff.{0, 0, 0} Real (WithTop.some.{0} Top.top.{0}) _θ)
        (And (HasCompactSupport.{0, 0} _θ)
          (And
            (HasSubset.Subset.{0} (tsupport.{0, 0} _θ)
              (Set.Ioo.{0} (Neg.neg.{0} (OfNat.ofNat.{0} (nat_lit 1))) (OfNat.ofNat.{0} (nat_lit 2))))
            (Eq.{1}
              (MeasureTheory.integral.{0, 0}
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure
                  (Neg.neg.{0} (OfNat.ofNat.{0} (nat_lit 1))) (OfNat.ofNat.{0} (nat_lit 2)))
                fun (_t : Real) =>
                HMul.hMul.{0, 0, 0} (deriv.{0, 0} _θ _t)
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend.{0} (OfNat.ofNat.{0} (nat_lit 0))
                    (OfNat.ofNat.{0} (nat_lit 1)) (fun (_x : Real) => OfNat.ofNat.{0} (nat_lit 1)) _t))
              (Neg.neg.{0} (OfNat.ofNat.{0} (nat_lit 1)))))) :=
  @Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_extension_has_nonzero_boundary_test_defect

end PublicStatementGuards

section ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasureFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasureFinite

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot_apply

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.pivot_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_pos

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_le

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_mul_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_mul_length

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_bounds

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_mem

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_sub_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_sub_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.epsilon_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compression_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernelBump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernelBump

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_smooth

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_compact

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_integral

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_tsupport

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_memLp

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_integrable

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_eq_integral

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.smooth_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_support

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_deriv

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_test_compact

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularized_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularized_graph

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.convolution_L2_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.convolution_L2_contraction

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_map_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_map_volume

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.affine_pullback_L2_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.affine_pullback_L2_sq

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.affine_pullback_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.affine_pullback_L2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_L2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_memLp

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMap_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_support_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.kernel_support_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_tendsto_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_tendsto_pointwise

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.compressedConvolution_L2_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.zeroExtend_ae

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedForm_L2_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual_L2_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.regularizedDual_L2_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.exists_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.exists_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.congr

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.first_compression_at_arbitrary_real_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.first_compression_at_arbitrary_real_cell

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.closed_cell_has_strict_original_test_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.closed_cell_has_strict_original_test_support

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.original_test_derivative_has_negative_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.original_test_derivative_has_negative_sign

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_form_history_has_actual_weak_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_form_history_has_actual_weak_derivative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_history_constructs_actual_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_history_constructs_actual_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_history_has_actual_weak_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_history_has_actual_weak_derivative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_histories_regularize_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_histories_regularize_to_zero

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.terminal_raw_endpoint_value_preserves_weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.terminal_raw_endpoint_value_preserves_weak_identity

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_regularizations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.arbitrary_raw_endpoint_values_preserve_regularizations

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.constant_dual_regularizes_with_exact_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.constant_dual_regularizes_with_exact_compression

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion_apply

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion_opNorm

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.double_gram_is_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.double_gram_is_four

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_double_history_needs_actual_chain_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.affine_double_history_needs_actual_chain_factor

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_pivot_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_pivot_specialization

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_formPivot_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_formPivot_specialization

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_original_weak_identity_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_original_weak_identity_specialization

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_regularizedForm_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_regularizedForm_specialization

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_regularizedDual_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_regularizedDual_specialization

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_graph_approximation_from_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.primary_graph_approximation_from_generic

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.reversed_cell_weak_identity_is_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.reversed_cell_weak_identity_is_vacuous

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unit_frequency_state_and_form_isometries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unit_frequency_state_and_form_isometries

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unitX_unitY_preserve_actual_state_and_form_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unitX_unitY_preserve_actual_state_and_form_norms

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unit_form_gram_dual_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.unit_form_gram_dual_pullback

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_extension_has_nonzero_boundary_test_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.zero_extension_has_nonzero_boundary_test_defect

end ExactPublicAxiomGuards
end
