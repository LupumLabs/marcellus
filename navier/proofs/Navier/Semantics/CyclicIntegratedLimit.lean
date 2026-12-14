import Navier.Semantics.ContinuumSelfKernel

/-! Integrated self-kernel convergence, including every prefix of the time window. -/

namespace Navier.Semantics.CoupledAmount

open Filter Set MeasureTheory HybridModel CyclicSpectrum CyclicTransport
open scoped NNReal Topology

noncomputable section

variable {Grain : Type*} [Fintype Grain]

theorem Model.selfResponse_error_prefix_le {cells : ℕ} [NeZero cells] (m : Model cells Grain)
    (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ) (length : {L : ℝ // 0 < L})
    (grain : Grain) {t T : ℝ} (time : t ∈ Icc 0 T) :
    (∫ u in 0..t, |m.responseKernel grain grain (t - u) - continuumSelfKernel D v length (t - u)|) ≤
      ∫ u in 0..T, |m.responseKernel grain grain u - continuumSelfKernel D v length u| := by
  rw [intervalIntegral.integral_comp_sub_left
    (f := fun u => |m.responseKernel grain grain u - continuumSelfKernel D v length u|),
    sub_self, sub_zero]
  apply intervalIntegral.integral_mono_interval le_rfl time.1 time.2
    (Eventually.of_forall (fun _ => abs_nonneg _))
  exact (((m.responseKernel_continuous grain grain).intervalIntegrable 0 T).sub
    (continuumSelfKernel_integrable D diffusion v length (time.1.trans time.2))).abs

theorem Model.selfResponse_deposit_tendsto (m : ∀ n : ℕ, Model (n + 1) Grain)
    (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (grain : Grain) (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j grain) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    {t : ℝ} (time : 0 < t) :
    Tendsto (fun n => (m n).responseKernel grain grain t) atTop
      (𝓝 (continuumSelfKernel D v ⟨L, Fact.out⟩ t)) := by
  have complex_limit : Tendsto (fun n => ((m n).responseKernel grain grain t : ℂ)) atTop
      (𝓝 (continuumSelfResponse D v ⟨L, Fact.out⟩ t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε positive
    filter_upwards [Model.selfResponse_deposit_uniform m D diffusion v transport volume grain position weights
      time ⟨t, time.le⟩ positive] with n hn
    simpa only [dist_eq_norm] using hn t ⟨le_rfl, le_rfl⟩
  simpa only [Function.comp_def, Complex.ofReal_re, continuumSelfKernel] using
    Complex.continuous_re.continuousAt.tendsto.comp complex_limit

theorem Model.selfResponse_deposit_integral_tendsto (m : ∀ n : ℕ, Model (n + 1) Grain)
    (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (grain : Grain) (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j grain) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    {T : ℝ} (duration : 0 ≤ T) :
    Tendsto (fun n => ∫ t in 0..T,
      |(m n).responseKernel grain grain t - continuumSelfKernel D v ⟨L, Fact.out⟩ t|) atTop (𝓝 0) := by
  have length_positive : 0 < L := Fact.out
  let d : ℝ := 2 * D / L ^ 2
  let C : ℝ≥0 := ⟨1 / L, by positivity⟩
  have reference := continuumSelfKernel_integrable D diffusion v ⟨L, length_positive⟩ duration
  have limit := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := 0) (b := T) (μ := MeasureTheory.volume) (l := atTop)
    (F := fun n t => |(m n).responseKernel grain grain t - continuumSelfKernel D v ⟨L, length_positive⟩ t|)
    (f := fun _ => (0 : ℝ)) (fun t => 2 * smoothingEnvelope d C t) ?_ ?_
    ((smoothingEnvelope_integrable d C 0 T).const_mul 2) ?_
  · simpa only [intervalIntegral.integral_zero] using limit
  · apply Eventually.of_forall
    intro n
    rw [uIoc_of_le duration]
    exact ((((m n).responseKernel_continuous grain grain).intervalIntegrable 0 T).sub reference).abs.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le duration] at ht
    have scaling := (m n).diffusiveScaling_physical D diffusion v ⟨L, length_positive⟩ (transport n) (volume n)
    have discrete := (m n).responseKernel_smoothing scaling grain grain ht.1
    have continuum := continuumSelfKernel_smoothing D diffusion v ⟨L, length_positive⟩ ht.1
    rw [Real.norm_eq_abs, abs_abs]
    have bound := abs_sub ((m n).responseKernel grain grain t) (continuumSelfKernel D v ⟨L, length_positive⟩ t)
    change _ ≤ 2 * smoothingEnvelope (2 * D / L ^ 2) ⟨1 / L, by positivity⟩ t
    linarith
  · apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le duration] at ht
    simpa only [sub_self, abs_zero] using
      ((Model.selfResponse_deposit_tendsto m D diffusion v transport volume grain position weights ht.1).sub_const
        (continuumSelfKernel D v ⟨L, length_positive⟩ t)).abs

/-- One mesh threshold controls the shifted error integral on every prefix. -/
theorem Model.selfResponse_deposit_integral_uniform (m : ∀ n : ℕ, Model (n + 1) Grain)
    (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (grain : Grain) (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j grain) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    {T : ℝ} (duration : 0 ≤ T) {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 T,
      (∫ u in 0..t, |(m n).responseKernel grain grain (t - u) -
        continuumSelfKernel D v ⟨L, Fact.out⟩ (t - u)|) < ε := by
  have small := (tendsto_order.mp (Model.selfResponse_deposit_integral_tendsto
    m D diffusion v transport volume grain position weights duration)).2 ε tolerance
  filter_upwards [small] with n hn
  intro t ht
  exact ((m n).selfResponse_error_prefix_le D diffusion v ⟨L, Fact.out⟩ grain ht).trans_lt hn

end
end Navier.Semantics.CoupledAmount


/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_error_prefix_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_error_prefix_le

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_tendsto

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_integral_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_integral_tendsto

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_integral_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_integral_uniform
