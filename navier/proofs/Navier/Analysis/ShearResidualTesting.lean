import Navier.Analysis.ShearAdjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
#. Testing a weak competitor about a forced reference

The reference W enters through its tested rate. Only v needs a weak
balance. The strain bound is diagonal, while the linearized defect
includes both orders of convection in every energy direction.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v W ψ A R : ℝ → H} {B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
  {t ε d : ℝ} {σ Z G u : ℝ → ℝ}

def testedCenter (W ψ A : ℝ → H) (B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (t : ℝ) : ℝ :=
  ⟪ψ 0, W 0⟫_ℝ + ∫ s in (0 : ℝ)..t, ⟪A s, W s⟫_ℝ + B s (W s) (W s)

/-- For a smooth reference with forcing R, subtract the signed pairing. -/
theorem testedCenter_eq_sub (ht : 0 ≤ t)
    (rate : IntervalIntegrable (fun s => ⟪A s, W s⟫_ℝ + B s (W s) (W s)) volume 0 t)
    (forcing : IntervalIntegrable (fun s => ⟪ψ s, R s⟫_ℝ) volume 0 t)
    (deriv : ∀ s ∈ Icc 0 t, HasDerivAt (fun r => ⟪ψ r, W r⟫_ℝ)
      (⟪A s, W s⟫_ℝ + B s (W s) (W s) + ⟪ψ s, R s⟫_ℝ) s) :
    testedCenter W ψ A B t = ⟪ψ t, W t⟫_ℝ - ∫ s in (0 : ℝ)..t, ⟪ψ s, R s⟫_ℝ := by
  rw [← uIcc_of_le ht] at deriv
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (rate.add forcing)
  rw [intervalIntegral.integral_add rate forcing] at eq
  unfold testedCenter
  linarith only [eq]

structure ResidualTesting (v W ψ A : ℝ → H) (B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (t : ℝ) (σ Z : ℝ → ℝ) : Prop where
  continuous : ContinuousOn ψ (Icc 0 t)
  balance : WeakBalance v ψ A B t
  rate : IntervalIntegrable (fun s => ⟪A s, W s⟫_ℝ + B s (W s) (W s)) volume 0 t
  strain : ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ σ s ∧ ∀ x : H, |B s x x| ≤ σ s * ‖x‖^2
  defect : ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ Z s ∧ ∀ x : H,
    |⟪A s, x⟫_ℝ + B s (W s) x + B s x (W s)| ≤ Z s * ‖x‖

/-- Coefficients of the three powers of the initial displacement. -/
structure ResidualCaps where
  quadratic : ℝ
  directional : ℝ
  constant : ℝ

def scalarCaps : ResidualCaps := ⟨253, 168, 949⟩

/-- G propagates the initial difference and u bounds the forced response. -/
structure ResidualBudget (σ Z G u : ℝ → ℝ) (t ε : ℝ)
    (caps : ResidualCaps := scalarCaps) : Prop where
  stressInt : IntervalIntegrable (fun s => σ s * G s^2) volume 0 t
  linearInt : IntervalIntegrable (fun s => 2 * σ s * G s * u s + Z s * G s) volume 0 t
  offsetInt : IntervalIntegrable (fun s => σ s * u s^2 + Z s * u s) volume 0 t
  stress : (∫ s in (0 : ℝ)..t, σ s * G s^2) ≤ caps.quadratic
  linear : (∫ s in (0 : ℝ)..t, 2 * σ s * G s * u s + Z s * G s) ≤ caps.directional * ε^2
  offset : (∫ s in (0 : ℝ)..t, σ s * u s^2 + Z s * u s) ≤ caps.constant * ε^5

private theorem tested_difference {a w y : H} {b : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {c z m : ℝ}
    (strain : 0 ≤ c ∧ ∀ x : H, |b x x| ≤ c * ‖x‖^2)
    (defect : 0 ≤ z ∧ ∀ x : H, |⟪a, x⟫_ℝ + b w x + b x w| ≤ z * ‖x‖)
    (rel : ‖y - w‖ ≤ m) :
    |(⟪a, y⟫_ℝ + b y y) - (⟪a, w⟫_ℝ + b w w)| ≤ c * m^2 + z * m := by
  have eq : (⟪a, y⟫_ℝ + b y y) - (⟪a, w⟫_ℝ + b w w) =
      b (y - w) (y - w) + (⟪a, y - w⟫_ℝ + b w (y - w) + b (y - w) w) := by
    simp only [inner_sub_right, map_sub, LinearMap.sub_apply]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ((strain.2 _).trans ?_) ((defect.2 _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) rel 2) strain.1
  · exact mul_le_mul_of_nonneg_left rel defect.1

variable {caps : ResidualCaps}

theorem ResidualTesting.endpoint_abs (h : ResidualTesting v W ψ A B t σ Z)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (hd : 0 ≤ d) (b : ResidualBudget σ Z G u t ε caps)
    (relative : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖v s - W s‖ ≤ ε * G s * d + u s) :
    |⟪ψ t, v t⟫_ℝ - testedCenter W ψ A B t - ⟪ψ 0, v 0 - W 0⟫_ℝ| ≤
      caps.quadratic * ε^2 * d^2 + caps.directional * ε^3 * d + caps.constant * ε^5 := by
  have eq : ⟪ψ t, v t⟫_ℝ - testedCenter W ψ A B t - ⟪ψ 0, v 0 - W 0⟫_ℝ =
      ∫ s in (0 : ℝ)..t, (⟪A s, v s⟫_ℝ + B s (v s) (v s)) -
        (⟪A s, W s⟫_ℝ + B s (W s) (W s)) := by
    rw [h.balance.endpoint h.continuous (right_mem_Icc.mpr ht), testedCenter, inner_sub_right,
      intervalIntegral.integral_sub h.balance.integrable h.rate]
    ring
  rw [eq]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  have q := b.stressInt.mul_const (ε^2 * d^2)
  have l := b.linearInt.mul_const (ε * d)
  refine (intervalIntegral.integral_mono_ae_restrict ht (h.balance.integrable.sub h.rate).abs
    ((q.add l).add b.offsetInt) ?_).trans ?_
  · filter_upwards [h.strain, h.defect, relative] with s hs hz hr
    exact (tested_difference hs hz hr).trans_eq (by ring)
  · rw [intervalIntegral.integral_add (q.add l) b.offsetInt, intervalIntegral.integral_add q l,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    linarith only [mul_le_mul_of_nonneg_right b.stress (show 0 ≤ ε^2 * d^2 by positivity),
      mul_le_mul_of_nonneg_right b.linear (mul_nonneg he hd), b.offset]

/-- The comparison used at a fixed reading time, with d determined by the data. -/
theorem ResidualTesting.compare (test : ResidualTesting v W ψ A B t σ Z)
    {k h : H} {μ F y : ℝ} (ht : 0 ≤ t) (he : 0 ≤ ε) (b : ResidualBudget σ Z G u t ε caps)
    (relative : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖v s - W s‖ ≤ ε * G s * ‖k - h‖ + u s)
    (initial : v 0 = ε • k) (seed : W 0 = ε • h) (radial : ψ 0 = μ • h)
    (reading : ⟪ψ t, v t⟫_ℝ = y) (center : testedCenter W ψ A B t = F) :
    |y - F - ⟪μ • h, ε • k - ε • h⟫_ℝ| ≤
      caps.quadratic * ε^2 * ‖k - h‖^2 + caps.directional * ε^3 * ‖k - h‖ + caps.constant * ε^5 := by
  have bound := test.endpoint_abs ht he (norm_nonneg _) b relative
  rwa [reading, center, initial, seed, radial] at bound

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.testedCenter_eq_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.testedCenter_eq_sub

/-- info: 'Navier.Shear.Nonlinear.ResidualTesting.endpoint_abs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ResidualTesting.endpoint_abs

/-- info: 'Navier.Shear.Nonlinear.ResidualTesting.compare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ResidualTesting.compare
