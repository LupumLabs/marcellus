import Navier.Semantics.FourierDensity
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Twice differentiable periodic probes with summable differentiated Fourier series. -/

namespace Navier.Semantics.CyclicTransport

noncomputable section

theorem phase_hasDerivAt (length : {L : ℝ // 0 < L}) (k : ℤ) (x : ℝ) :
    HasDerivAt (phase length k)
      ((-(waveNumber length k : ℂ) * Complex.I) * phase length k x) x := by
  change HasDerivAt (fun y => phase length k y) _ x
  have derivative := (((hasDerivAt_id x).const_mul (waveNumber length k)).neg.ofReal_comp.mul_const Complex.I).cexp
  simpa [phase, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using derivative

end
end Navier.Semantics.CyclicTransport

namespace Navier.Semantics.FourierBackground

open Set MeasureTheory CyclicTransport
open scoped NNReal

noncomputable section

namespace Profile

theorem density_hasDerivAt (p q : Profile) (length : {L : ℝ // 0 < L})
    (amplitude : ∀ k, q.amplitude k = p.amplitude k * (-(waveNumber length k : ℂ) * Complex.I))
    (x : ℝ) : HasDerivAt (p.density length) (q.density length x) x := by
  change HasDerivAt (fun y => ∑' k, (p.amplitude k * phase length k y).re)
    (∑' k, (q.amplitude k * phase length k x).re) x
  refine hasDerivAt_tsum (g := fun k y => (p.amplitude k * phase length k y).re)
    (g' := fun k y => (q.amplitude k * phase length k y).re)
    q.summable_norm ?_ ?_ (p.density_summable length 0) x
  · intro k y
    have derivative := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      ((phase_hasDerivAt length k y).const_mul (p.amplitude k))
    simpa only [amplitude, Complex.reCLM_apply, Function.comp_def, mul_assoc] using derivative
  · intro k y
    exact (Complex.abs_re_le_norm _).trans_eq (by simp)

end Profile

/-- The quadratic weight controls both spatial derivatives independently of period. -/
structure Test extends Profile where
  summable_second : Summable (fun k => ‖amplitude k‖ * (k : ℝ) ^ 2)

namespace Test

variable (p : Test)

theorem summable_first : Summable (fun k => ‖p.amplitude k‖ * |(k : ℝ)|) := by
  apply (p.summable_norm.add p.summable_second).of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  intro k
  have bound : |(k : ℝ)| ≤ 1 + (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (|(k : ℝ)| - 1), sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_left bound (norm_nonneg (p.amplitude k))]

theorem summable_wave (length : {L : ℝ // 0 < L}) :
    Summable (fun k => ‖p.amplitude k‖ * |waveNumber length k|) := by
  have identity (k : ℤ) : ‖p.amplitude k‖ * |waveNumber length k| =
      (‖p.amplitude k‖ * |(k : ℝ)|) * (2 * Real.pi / (length : ℝ)) := by
    simp only [waveNumber, abs_div, abs_mul, abs_of_pos length.property,
      abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  simp_rw [identity]
  exact p.summable_first.mul_right _

theorem summable_wave_sq (length : {L : ℝ // 0 < L}) :
    Summable (fun k => ‖p.amplitude k‖ * waveNumber length k ^ 2) := by
  have identity (k : ℤ) : ‖p.amplitude k‖ * waveNumber length k ^ 2 =
      (‖p.amplitude k‖ * (k : ℝ) ^ 2) * (2 * Real.pi / (length : ℝ)) ^ 2 := by
    unfold waveNumber
    ring
  simp_rw [identity]
  exact p.summable_second.mul_right _

def first (length : {L : ℝ // 0 < L}) : Profile where
  amplitude k := p.amplitude k * (-(waveNumber length k : ℂ) * Complex.I)
  summable_norm := by simpa using p.summable_wave length

def second (length : {L : ℝ // 0 < L}) : Profile where
  amplitude k := p.amplitude k * (-(waveNumber length k : ℂ) ^ 2)
  summable_norm := by simpa [norm_pow, sq_abs] using p.summable_wave_sq length

theorem first_derivative (length : {L : ℝ // 0 < L}) (x : ℝ) :
    HasDerivAt (p.toProfile.density length) ((p.first length).density length x) x :=
  p.toProfile.density_hasDerivAt (p.first length) length (fun _ => rfl) x

theorem second_derivative (length : {L : ℝ // 0 < L}) (x : ℝ) :
    HasDerivAt ((p.first length).density length) ((p.second length).density length x) x := by
  apply (p.first length).density_hasDerivAt (p.second length) length _ x
  intro k
  simp only [first, second]
  have square := Complex.I_mul_I
  linear_combination -(p.amplitude k * (waveNumber length k : ℂ) ^ 2) * square

theorem deriv_density (length : {L : ℝ // 0 < L}) :
    deriv (p.toProfile.density length) = (p.first length).density length :=
  funext (fun x => (p.first_derivative length x).deriv)

theorem deriv_deriv_density (length : {L : ℝ // 0 < L}) :
    deriv (deriv (p.toProfile.density length)) = (p.second length).density length := by
  rw [p.deriv_density]
  exact funext (fun x => (p.second_derivative length x).deriv)

def generator (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) : Profile where
  amplitude k := (D : ℂ) * (p.second length).amplitude k + (v : ℂ) * (p.first length).amplitude k
  summable_norm := by
    apply (((p.second length).summable_norm.mul_left ‖(D : ℂ)‖).add
      ((p.first length).summable_norm.mul_left ‖(v : ℂ)‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])

theorem generator_amplitude (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (k : ℤ) :
    (p.generator D v length).amplitude k = p.amplitude k * star (continuumSymbol D v (waveNumber length k)) := by
  simp only [generator, first, second, continuumSymbol, Complex.star_def]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem generator_density (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (x : ℝ) :
    (p.generator D v length).density length x =
      (D : ℝ) * deriv (deriv (p.toProfile.density length)) x + v * deriv (p.toProfile.density length) x := by
  rw [p.deriv_deriv_density, p.deriv_density]
  have real_mul (a : ℝ) (z : ℂ) : ((a : ℂ) * z).re = a * z.re := by simp
  simp only [Profile.density, generator, add_mul, mul_assoc, Complex.add_re,
    real_mul]
  rw [((p.second length).density_summable length x).mul_left (D : ℝ) |>.tsum_add
    (((p.first length).density_summable length x).mul_left v), tsum_mul_left, tsum_mul_left]

end Test
end
end Navier.Semantics.FourierBackground

/-- info: 'Navier.Semantics.CyclicTransport.phase_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.phase_hasDerivAt

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_hasDerivAt

/-- info: 'Navier.Semantics.FourierBackground.Test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test

/-- info: 'Navier.Semantics.FourierBackground.Test.summable_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.summable_first

/-- info: 'Navier.Semantics.FourierBackground.Test.summable_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.summable_wave

/-- info: 'Navier.Semantics.FourierBackground.Test.summable_wave_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.summable_wave_sq

/-- info: 'Navier.Semantics.FourierBackground.Test.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.first

/-- info: 'Navier.Semantics.FourierBackground.Test.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.second

/-- info: 'Navier.Semantics.FourierBackground.Test.first_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.first_derivative

/-- info: 'Navier.Semantics.FourierBackground.Test.second_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.second_derivative

/-- info: 'Navier.Semantics.FourierBackground.Test.deriv_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.deriv_density

/-- info: 'Navier.Semantics.FourierBackground.Test.deriv_deriv_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.deriv_deriv_density

/-- info: 'Navier.Semantics.FourierBackground.Test.generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.generator

/-- info: 'Navier.Semantics.FourierBackground.Test.generator_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.generator_amplitude

/-- info: 'Navier.Semantics.FourierBackground.Test.generator_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Test.generator_density
