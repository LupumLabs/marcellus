import Navier.Semantics.FourierProbe
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Spatial integral semantics for absolutely summable real Fourier profiles. -/

namespace Navier.Semantics.CyclicTransport

open Set MeasureTheory

noncomputable section

theorem phase_fourier {L : ℝ} [Fact (0 < L)] (k : ℤ) (x : ℝ) :
    phase ⟨L, Fact.out⟩ k x = fourier (-k) (x : AddCircle L) := by
  rw [fourier_coe_apply]
  unfold phase waveNumber
  congr 1
  push_cast
  ring

theorem phase_integral (length : {L : ℝ // 0 < L}) (k : ℤ) :
    (∫ x in 0..(length : ℝ), phase length k x) = if k = 0 then (length : ℂ) else 0 := by
  letI : Fact (0 < (length : ℝ)) := ⟨length.property⟩
  have coefficient := congrFun (fourierCoeff_fourier (T := (length : ℝ)) (-k)) 0
  rw [fourierCoeff_eq_intervalIntegral _ 0 0] at coefficient
  simp only [neg_zero, fourier_zero, one_smul, zero_add, Pi.single_apply] at coefficient
  have identity := congrArg (fun z : ℂ => (length : ℝ) • z) coefficient
  rw [smul_smul, mul_one_div_cancel length.property.ne', one_smul] at identity
  simp only [← phase_fourier] at identity
  simpa [eq_comm, Complex.real_smul] using identity

theorem phase_periodic (length : {L : ℝ // 0 < L}) (k : ℤ) :
    Function.Periodic (phase length k) (length : ℝ) := by
  letI : Fact (0 < (length : ℝ)) := ⟨length.property⟩
  intro x
  change phase ⟨(length : ℝ), Fact.out⟩ k (x + (length : ℝ)) = phase ⟨(length : ℝ), Fact.out⟩ k x
  simp only [phase_fourier, AddCircle.coe_add_period]

end
end Navier.Semantics.CyclicTransport

namespace Navier.Semantics.FourierBackground.Profile

open Set MeasureTheory CyclicTransport TopologicalSpace

noncomputable section

private theorem integral_tsum_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℤ → ℝ → E) (continuous : ∀ k, Continuous (f k))
    (bound : ℤ → ℝ) (summable : Summable bound) (bounded : ∀ k x, ‖f k x‖ ≤ bound k)
    (a b : ℝ) : (∫ x in a..b, ∑' k, f k x) = ∑' k, ∫ x in a..b, f k x := by
  let maps : ℤ → C(ℝ, E) := fun k => ⟨f k, continuous k⟩
  let interval : Compacts ℝ := ⟨uIcc a b, isCompact_uIcc⟩
  have norms : Summable (fun k => ‖(maps k).restrict interval‖) := by
    apply summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    apply (ContinuousMap.norm_le _ ((norm_nonneg (f k 0)).trans (bounded k 0))).mpr
    intro x
    exact bounded k x
  exact (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm norms).symm

theorem density_summable (p : Profile) (length : {L : ℝ // 0 < L}) (x : ℝ) :
    Summable (fun k => (p.amplitude k * phase length k x).re) :=
  p.summable_norm.of_norm_bounded (fun k => (Complex.abs_re_le_norm _).trans_eq (by simp))

theorem density_continuous (p : Profile) (length : {L : ℝ // 0 < L}) :
    Continuous (p.density length) := by
  apply continuous_tsum (fun k => by unfold phase; fun_prop) p.summable_norm
  intro k x
  exact (Complex.abs_re_le_norm _).trans_eq (by simp)

theorem density_periodic (p : Profile) (length : {L : ℝ // 0 < L}) :
    Function.Periodic (p.density length) (length : ℝ) := by
  intro x
  simp only [density, phase_periodic length _ x]

theorem density_bound (p : Profile) (length : {L : ℝ // 0 < L}) (x : ℝ) :
    |p.density length x| ≤ ∑' k, ‖p.amplitude k‖ := by
  exact (norm_tsum_le_tsum_norm (p.density_summable length x).norm).trans
    ((p.density_summable length x).norm.tsum_le_tsum
      (fun k => (Complex.abs_re_le_norm _).trans_eq (by simp)) p.summable_norm)

theorem density_observedAmplitude (p : Profile) (length : {L : ℝ // 0 < L}) (x : ℝ) :
    (∑' k, (p.observedAmplitude k * phase length k x).re) = p.density length x := by
  have term (k : ℤ) : (p.observedAmplitude k * phase length k x).re =
      ((p.amplitude k * phase length k x).re + (p.amplitude (-k) * phase length (-k) x).re) / 2 := by
    rw [observedAmplitude, phase_neg]
    have identity : (p.amplitude k + star (p.amplitude (-k))) / 2 * phase length k x =
        (p.amplitude k * phase length k x + star (p.amplitude (-k) * star (phase length k x))) / 2 := by
      simp only [star_mul', star_star]
      ring
    rw [identity]
    simp [Complex.add_re]
  simp_rw [term]
  have reflected_sum : Summable (fun k : ℤ => (p.amplitude (-k) * phase length (-k) x).re) :=
    (p.density_summable length x).comp_injective (show Function.Injective (fun k : ℤ => -k) from neg_injective)
  rw [tsum_div_const, (p.density_summable length x).tsum_add reflected_sum]
  have reflected := Equiv.tsum_eq (Equiv.neg ℤ) (fun k => (p.amplitude k * phase length k x).re)
  change (∑' k, (p.amplitude (-k) * phase length (-k) x).re) =
    ∑' k, (p.amplitude k * phase length k x).re at reflected
  rw [reflected]
  change (p.density length x + p.density length x) / 2 = _
  ring

private theorem mode_integral (length : {L : ℝ // 0 < L}) (k j : ℤ) (a : ℂ) :
    (∫ x in 0..(length : ℝ), ((a * phase length j x).re : ℂ) * star (phase length k x)) =
      (length : ℂ) * ((if j = k then a else 0) + (if j = -k then star a else 0)) / 2 := by
  have identity (x : ℝ) : ((a * phase length j x).re : ℂ) * star (phase length k x) =
      (a * phase length (j-k) x + star a * phase length (-j-k) x) / 2 := by
    rw [Complex.re_eq_add_conj]
    rw [← phase_mul_star, ← phase_mul_star, phase_neg]
    simp only [map_mul, Complex.star_def]
    ring
  simp_rw [identity]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; unfold phase; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold phase; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, phase_integral, phase_integral]
  have negative : -j - k = 0 ↔ j = -k := by omega
  simp only [sub_eq_zero, negative]
  split_ifs <;> ring

theorem density_coefficient (p : Profile) (length : {L : ℝ // 0 < L}) (k : ℤ) :
    (∫ x in 0..(length : ℝ), (p.density length x : ℂ) * star (phase length k x)) =
      (length : ℂ) * p.observedAmplitude k := by
  simp only [density, Complex.ofReal_tsum, ← tsum_mul_right]
  rw [integral_tsum_bounded _ (fun j => by unfold phase; fun_prop) (fun j => ‖p.amplitude j‖)
    p.summable_norm (fun j x => by
      rw [norm_mul, norm_star, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans_eq (by simp))]
  simp_rw [mode_integral]
  rw [tsum_div_const, tsum_mul_left]
  have first : Summable (fun j : ℤ => if j = k then p.amplitude j else 0) :=
    summable_of_ne_finset_zero (s := {k}) (by intro j hj; simp only [Finset.mem_singleton] at hj; simp [hj])
  have second : Summable (fun j : ℤ => if j = -k then star (p.amplitude j) else 0) :=
    summable_of_ne_finset_zero (s := {-k}) (by intro j hj; simp only [Finset.mem_singleton] at hj; simp [hj])
  rw [first.tsum_add second]
  simp [observedAmplitude]
  ring

theorem density_integral (p : Profile) (length : {L : ℝ // 0 < L}) :
    (∫ x in 0..(length : ℝ), p.density length x) = (length : ℝ) * (p.amplitude 0).re := by
  have coefficient := p.density_coefficient length 0
  simp only [phase, waveNumber, Int.cast_zero, mul_zero, zero_div, zero_mul, neg_zero,
    Complex.ofReal_zero, Complex.exp_zero, star_one, mul_one, intervalIntegral.integral_ofReal,
    p.observedAmplitude_zero] at coefficient
  simpa using congrArg Complex.re coefficient

private theorem probe_mode_integral (q : Profile) (length : {L : ℝ // 0 < L})
    (k : ℤ) (a : ℂ) :
    (∫ x in 0..(length : ℝ), (a * phase length k x).re * q.density length x) =
      (length : ℝ) * (a * star (q.observedAmplitude k)).re := by
  have coefficient := q.density_coefficient length (-k)
  simp only [phase_neg, star_star, q.observedAmplitude_neg] at coefficient
  have identity (x : ℝ) : (a * phase length k x).re * q.density length x =
      (a * ((q.density length x : ℂ) * phase length k x)).re := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [identity]
  have integrable : IntervalIntegrable
      (fun x => a * ((q.density length x : ℂ) * phase length k x)) volume 0 (length : ℝ) := by
    apply Continuous.intervalIntegrable
    have density := q.density_continuous length
    unfold phase
    fun_prop
  have real_integral := Complex.reCLM.intervalIntegral_comp_comm integrable
  change (∫ x in 0..(length : ℝ), (a * ((q.density length x : ℂ) * phase length k x)).re) =
    (∫ x in 0..(length : ℝ), a * ((q.density length x : ℂ) * phase length k x)).re at real_integral
  rw [real_integral, intervalIntegral.integral_const_mul, coefficient]
  have eq : a * ((length : ℂ) * star (q.observedAmplitude k)) =
      (length : ℂ) * (a * star (q.observedAmplitude k)) := by ring
  rw [eq]
  simp

/-- The unnormalized spatial integral pairs concentration profiles over one period. -/
theorem integral_density_mul (p q : Profile) (length : {L : ℝ // 0 < L}) :
    (∫ x in 0..(length : ℝ), p.density length x * q.density length x) =
      (length : ℝ) * p.observe q.observedAmplitude := by
  simp only [density, ← tsum_mul_right]
  change (∫ x in 0..(length : ℝ), ∑' k, (p.amplitude k * phase length k x).re * q.density length x) = _
  rw [integral_tsum_bounded _ (fun k => by
    have density := q.density_continuous length
    unfold phase
    fun_prop) (fun k => ‖p.amplitude k‖ * ∑' j, ‖q.amplitude j‖)
    (p.summable_norm.mul_right _) (fun k x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((Complex.abs_re_le_norm _).trans_eq (by simp)) (q.density_bound length x)
        (abs_nonneg _) (norm_nonneg _))]
  simp_rw [probe_mode_integral]
  rw [tsum_mul_left]
  rfl

theorem integral_eq_observe_coefficient (p q : Profile) (length : {L : ℝ // 0 < L}) :
    (∫ x in 0..(length : ℝ), p.density length x * q.density length x) =
      p.observe (fun k => ∫ x in 0..(length : ℝ), (q.density length x : ℂ) * star (phase length k x)) := by
  rw [integral_density_mul]
  simp only [q.density_coefficient, observe, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp [mul_comm, mul_left_comm]

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.CyclicTransport.phase_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_fourier

/-- info: 'Navier.Semantics.CyclicTransport.phase_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_integral

/-- info: 'Navier.Semantics.CyclicTransport.phase_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_periodic

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_summable

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_continuous

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_periodic

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_bound

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_observedAmplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_observedAmplitude

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_coefficient

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_integral

/-- info: 'Navier.Semantics.FourierBackground.Profile.integral_density_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.integral_density_mul

/-- info: 'Navier.Semantics.FourierBackground.Profile.integral_eq_observe_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.integral_eq_observe_coefficient
