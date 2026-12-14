import Navier.Semantics.FourierDensity
import Navier.Semantics.SmoothFourierTest
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Nonnegative smooth probes detect the sign of an absolutely summable Fourier profile. -/

namespace Navier.Semantics.FourierBackground.Profile

open Filter Set MeasureTheory CyclicTransport
open scoped Topology

noncomputable section

private theorem smooth_periodic_approximation (p : Profile) (length : {L : ℝ // 0 < L})
    {ε : ℝ} (positive : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 4 g ∧ Function.Periodic g (length : ℝ) ∧
      ∀ x, |p.density length x - g x| < ε := by
  classical
  have convergence : TendstoUniformly
      (fun s : Finset ℤ => fun x => ∑ k ∈ s, (p.amplitude k * phase length k x).re)
      (p.density length) atTop := by
    apply tendstoUniformly_tsum p.summable_norm
    intro k x
    exact (Complex.abs_re_le_norm _).trans_eq (by simp)
  obtain ⟨s, close⟩ := (Metric.tendstoUniformly_iff.mp convergence ε positive).exists
  refine ⟨fun x => ∑ k ∈ s, (p.amplitude k * phase length k x).re, ?_, ?_, ?_⟩
  · apply ContDiff.sum
    intro k _
    change ContDiff ℝ 4 (Complex.reCLM ∘ fun x : ℝ => p.amplitude k * phase length k x)
    apply Complex.reCLM.contDiff.comp
    have realCast : ContDiff ℝ 4 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold phase
    fun_prop
  · intro x
    simp only [phase_periodic length _ x]
  · intro x
    simpa only [density, Real.dist_eq] using close x

/-- A negative value admits a nonnegative smooth periodic probe with negative pairing. -/
theorem exists_nonnegative_probe_of_density_neg (p : Profile) (length : {L : ℝ // 0 < L})
    {x : ℝ} (negative : p.density length x < 0) :
    ∃ probe : Profile, (∀ z, 0 ≤ probe.density length z) ∧
      (∫ z in 0..(length : ℝ), probe.density length z * p.density length z) < 0 := by
  let a := toIcoMod length.property 0 x
  have location : a ∈ Icc (0 : ℝ) (length : ℝ) :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' length.property x)
  have same : p.density length a = p.density length x := by
    exact (p.density_periodic length).sub_zsmul_eq (toIcoDiv length.property 0 x)
  have below : p.density length a < 0 := by rwa [same]
  let ε := -p.density length a / 4
  have positive : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨g, smooth, periodic, close⟩ := p.smooth_periodic_approximation length positive
  let bump : ContDiffBump (g a) := ⟨ε / 2, ε, half_pos positive, by linarith⟩
  have probe_periodic : Function.Periodic (fun z => bump (g z)) (length : ℝ) := by
    intro z
    exact congrArg bump (periodic z)
  obtain ⟨test, density⟩ := exists_test_of_contDiff_periodic length.property probe_periodic
    (bump.contDiff.comp smooth)
  have nonnegative (z : ℝ) : 0 ≤ test.toProfile.density length z := by
    rw [density]
    exact bump.nonneg
  have product_nonpositive (z : ℝ) : test.toProfile.density length z * p.density length z ≤ 0 := by
    rw [density]
    by_cases zero : bump (g z) = 0
    · simp [zero]
    have supported : g z ∈ Metric.ball (g a) ε := by
      have mem : g z ∈ Function.support bump := zero
      simpa only [bump.support_eq] using mem
    have nearby := (abs_lt.mp (show |g z - g a| < ε by
      simpa only [Metric.mem_ball, Real.dist_eq] using supported)).2
    have at_point := (abs_lt.mp (close a)).1
    have at_sample := (abs_lt.mp (close z)).2
    have negative_sample : p.density length z < 0 := by dsimp [ε] at *; linarith
    exact mul_nonpos_of_nonneg_of_nonpos bump.nonneg negative_sample.le
  have at_point : test.toProfile.density length a = 1 := by
    rw [density]
    apply bump.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, dist_self] using (half_pos positive).le
  refine ⟨test.toProfile, nonnegative, ?_⟩
  have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    length.property ((test.toProfile.density_continuous length).mul
      (p.density_continuous length)).continuousOn continuousOn_const
    (fun z _ => product_nonpositive z)
    ⟨a, location, by simpa only [Pi.mul_apply, at_point, one_mul] using below⟩
  simpa only [Pi.mul_apply, intervalIntegral.integral_zero] using strict

theorem density_nonnegative_iff_probe_integrals (p : Profile) (length : {L : ℝ // 0 < L}) :
    (∀ z, 0 ≤ p.density length z) ↔
      ∀ probe : Profile, (∀ z, 0 ≤ probe.density length z) →
        0 ≤ ∫ z in 0..(length : ℝ), probe.density length z * p.density length z := by
  constructor
  · intro nonnegative probe positive
    exact intervalIntegral.integral_nonneg length.property.le
      (fun z _ => mul_nonneg (positive z) (nonnegative z))
  · intro integrals z
    by_contra negative
    obtain ⟨probe, positive, below⟩ := p.exists_nonnegative_probe_of_density_neg length
      (lt_of_not_ge negative)
    exact (not_lt_of_ge (integrals probe positive)) below

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.FourierBackground.Profile.exists_nonnegative_probe_of_density_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.exists_nonnegative_probe_of_density_neg

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_nonnegative_iff_probe_integrals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_nonnegative_iff_probe_integrals
