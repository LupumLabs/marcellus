import Navier.Semantics.StokesResidual

/-! Algebra for the bounded nominal channel certificate.

These are semantic theorems over the stated finite model. The rational grid
coercivity constants, native implementation correspondence and continuum
accuracy are separate obligations; no extraction claim is made here.
-/

namespace Navier.Semantics.ChannelCertificate

open Finset TransientStokes

noncomputable section

variable {cells faces links walls : ℕ}

theorem bdf2_regroup (u previous older k : ℝ) :
    3 / (2 * k) * u - (4 * previous - older) / (2 * k) =
      (3 * (u - previous) - (previous - older)) / (2 * k) := by
  ring

theorem coefficient_bridge (h g b storedH storedG storedB u pressure : ℝ) :
    h * u + g * pressure - b =
      (storedH * u + storedG * pressure - storedB) +
        (h - storedH) * u + (g - storedG) * pressure - (b - storedB) := by
  ring

/-- Both signs are required before squaring the pressure acceptance margin. -/
theorem root_free_pressure (a b target : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (margin : 0 ≤ target - a ^ 2 - b ^ 2)
    (discriminant : 4 * a ^ 2 * b ^ 2 ≤ (target - a ^ 2 - b ^ 2) ^ 2) :
    (a + b) ^ 2 ≤ target := by
  have positive : 0 ≤ 2 * a * b := mul_nonneg (mul_nonneg (by norm_num) ha) hb
  have identity : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
  have squared : (2 * a * b) ^ 2 ≤ (target - a ^ 2 - b ^ 2) ^ 2 := by
    rw [identity]
    exact discriminant
  have cross := (sq_le_sq₀ positive margin).mp squared
  nlinarith

theorem witness_identity (m : ChannelViscosity.Model faces links walls)
    (alpha : ℝ) (r z x : Fin faces → ℝ) (dual : helmholtz m alpha z = r) :
    metric m alpha z z = 2 * dot r x - metric m alpha x x +
      metric m alpha (z - x) (z - x) := by
  have pairing : dot r x = metric m alpha z x := by
    rw [metric_symm m alpha z x]
    change dot r x = dot x (helmholtz m alpha z)
    rw [dual, dot_comm]
  rw [metric_difference, ← pairing]
  ring

theorem inverse_energy_upper (m : ChannelViscosity.Model faces links walls)
    (alpha mu : ℝ) (ha : 0 ≤ alpha) (hmu : 0 < mu)
    (coercive : ∀ v, mu * dot v v ≤ metric m alpha v v)
    (f z : Fin faces → ℝ) (dual : helmholtz m alpha z = f) :
    metric m alpha z z ≤ dot f f / mu := by
  have pairing : metric m alpha z z = dot z f := by simp [metric, dual]
  have cs : (dot z f) ^ 2 ≤ dot z z * dot f f := by
    simpa [dot, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z f
  rw [← pairing] at cs
  have en := metric_nonnegative m alpha ha z
  have fn := dot_self_nonnegative f
  have scaled := mul_le_mul_of_nonneg_left cs hmu.le
  have bound := mul_le_mul_of_nonneg_right (coercive z) fn
  have product : metric m alpha z z * (mu * metric m alpha z z) ≤
      metric m alpha z z * dot f f := by nlinarith [scaled, bound]
  have linear : mu * metric m alpha z z ≤ dot f f := by
    by_cases hz : metric m alpha z z = 0
    · simpa [hz] using fn
    · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne en (Ne.symm hz))).mp product
  apply (le_div_iff₀ hmu).mpr
  simpa [mul_comm] using linear

theorem witness_upper (m : ChannelViscosity.Model faces links walls)
    (alpha mu : ℝ) (ha : 0 ≤ alpha) (hmu : 0 < mu)
    (coercive : ∀ v, mu * dot v v ≤ metric m alpha v v)
    (r z x : Fin faces → ℝ) (dual : helmholtz m alpha z = r) :
    metric m alpha z z ≤ 2 * dot r x - metric m alpha x x +
      dot (r - helmholtz m alpha x) (r - helmholtz m alpha x) / mu := by
  have remainder : helmholtz m alpha (z - x) = r - helmholtz m alpha x := by
    rw [map_sub, dual]
  have tail := inverse_energy_upper m alpha mu ha hmu coercive
    (r - helmholtz m alpha x) (z - x) remainder
  rw [witness_identity m alpha r z x dual]
  linarith

/-- The pressure constant remains in ordinary error even though G removes it. -/
theorem gauge_decomposition {n : ℕ} (q : Fin n → ℝ) (mean : ℝ)
    (closed : ∑ i, q i = 0) :
    dot (fun i => q i + mean) (fun i => q i + mean) =
      dot q q + (n : ℝ) * mean ^ 2 := by
  have point (i : Fin n) :
      (q i + mean) * (q i + mean) = q i * q i + (2 * mean) * q i + mean ^ 2 := by ring
  simp only [dot, point, sum_add_distrib, ← mul_sum, closed, mul_zero, add_zero,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem pressure_mean_violation (projected mean eps : ℝ)
    (hp : 0 ≤ projected) (violation : eps ^ 2 < mean ^ 2) :
    eps ^ 2 < projected + mean ^ 2 := by linarith

/-- Ordinary RMS conversion is conditional on the actual H and gauged S
coercivity, consistently normalized energies, and the complete-pair theorem. -/
theorem ordinary_acceptance (velocitySq pressureQ0Sq mean a b h s epsU epsP : ℝ)
    (hh : 0 < h) (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (velocity : h * velocitySq ≤ a ^ 2 + b ^ 2)
    (pressure : s * pressureQ0Sq ≤ (a + b) ^ 2)
    (velocityGate : a ^ 2 + b ^ 2 ≤ h * epsU ^ 2)
    (pressureMargin : 0 ≤ s * (epsP ^ 2 - mean ^ 2) - a ^ 2 - b ^ 2)
    (pressureGate : 4 * a ^ 2 * b ^ 2 ≤
      (s * (epsP ^ 2 - mean ^ 2) - a ^ 2 - b ^ 2) ^ 2) :
    velocitySq ≤ epsU ^ 2 ∧ pressureQ0Sq + mean ^ 2 ≤ epsP ^ 2 := by
  have gate := root_free_pressure a b (s * (epsP ^ 2 - mean ^ 2))
    ha hb pressureMargin pressureGate
  constructor
  · nlinarith [velocity, velocityGate]
  · nlinarith [pressure, gate]

end
end Navier.Semantics.ChannelCertificate

/-- info: 'Navier.Semantics.ChannelCertificate.root_free_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ChannelCertificate.root_free_pressure

/-- info: 'Navier.Semantics.ChannelCertificate.witness_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ChannelCertificate.witness_upper

/-- info: 'Navier.Semantics.ChannelCertificate.gauge_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ChannelCertificate.gauge_decomposition

/-- info: 'Navier.Semantics.ChannelCertificate.ordinary_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ChannelCertificate.ordinary_acceptance
