import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Weak testing against the full shear adjoint

For one moving test `ψ`, let `A` represent `ψ' + L* ψ` and `B s a b` the
scalar pairing of `ψ s` with the ordered convection of `a` and `b`.
The convection need not take values in the energy space. We assume the
weak balances for this test, the backward equation, and a relative energy
estimate. Constructing these data for the PDE is a separate obligation.

The weak balances need only hold at almost every endpoint. Weak continuity
and bounded energy identify their traces at every observation time.
-/

namespace Navier.Shear.Nonlinear

open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {u v W ψ A : ℝ → H} {B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
variable {t Q : ℝ} {g E : ℝ → ℝ}

/-- Weak evolution tested against `ψ`, with the time derivative and the
linear spatial operator transferred to the test. -/
structure WeakBalance (u ψ A : ℝ → H) (B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (t : ℝ) : Prop where
  weak : ∀ x : H, ContinuousOn (fun s => ⟪x, u s⟫_ℝ) (Icc 0 t)
  bounded : ∃ C : ℝ, ∀ s ∈ Icc 0 t, ‖u s‖ ≤ C
  integrable : IntervalIntegrable (fun s => ⟪A s, u s⟫_ℝ + B s (u s) (u s)) volume 0 t
  test : ∀ᵐ r ∂volume.restrict (Icc 0 t), ⟪ψ r, u r⟫_ℝ = ⟪ψ 0, u 0⟫_ℝ +
    ∫ s in (0 : ℝ)..r, ⟪A s, u s⟫_ℝ + B s (u s) (u s)

private theorem WeakBalance.continuous_pairing (h : WeakBalance u ψ A B t)
    (hψ : ContinuousOn ψ (Icc 0 t)) :
    ContinuousOn (fun s => ⟪ψ s, u s⟫_ℝ) (Icc 0 t) := by
  intro r hr
  obtain ⟨C, bound⟩ := h.bounded
  have err : Tendsto (fun s => ⟪ψ s - ψ r, u s⟫_ℝ) (𝓝[Icc 0 t] r) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => ‖ψ s - ψ r‖ * C) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bound s hs) (norm_nonneg _))
    · simpa only [zero_mul] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (hψ r hr).tendsto).mul_const C
  simpa only [ContinuousWithinAt, inner_sub_left, sub_add_cancel, zero_add] using
    err.add (h.weak (ψ r) r hr).tendsto

/-- The specified weak representative obeys the balance even at exceptional
endpoints, including the degenerate slab `[0,0]`. -/
theorem WeakBalance.endpoint (h : WeakBalance u ψ A B t)
    (hψ : ContinuousOn ψ (Icc 0 t)) {r : ℝ} (hr : r ∈ Icc 0 t) :
    ⟪ψ r, u r⟫_ℝ = ⟪ψ 0, u 0⟫_ℝ +
      ∫ s in (0 : ℝ)..r, ⟪A s, u s⟫_ℝ + B s (u s) (u s) := by
  rcases hr.1.eq_or_lt with hzero | hpos
  · simp [← hzero]
  have ht := hpos.trans_le hr.2
  have hc := intervalIntegral.continuousOn_primitive_interval' h.integrable left_mem_uIcc
  rw [uIcc_of_le ht.le] at hc
  exact Measure.eqOn_Icc_of_ae_eq volume ht.ne h.test (h.continuous_pairing hψ)
    (continuousOn_const.add hc) hr

/-- Both evolutions use the same test. The adjoint equation holds in every
energy direction and includes both orders of convection about `W`. -/
structure AdjointTesting (v W ψ A : ℝ → H) (B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (t : ℝ) : Prop where
  continuous : ContinuousOn ψ (Icc 0 t)
  competitor : WeakBalance v ψ A B t
  reference : WeakBalance W ψ A B t
  adjoint : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x : H,
    ⟪A s, x⟫_ℝ + B s (W s) x + B s x (W s) = 0

private theorem AdjointTesting.cancel (h : AdjointTesting v W ψ A B t) (ht : 0 ≤ t) :
    (fun s => (⟪A s, v s⟫_ℝ + B s (v s) (v s)) - (⟪A s, W s⟫_ℝ + B s (W s) (W s)))
      =ᵐ[volume.restrict (Ι (0 : ℝ) t)] fun s => B s (v s - W s) (v s - W s) := by
  rw [uIoc_of_le ht]
  filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) h.adjoint] with s hs
  have hadj := hs (v s - W s)
  simp only [inner_sub_right, map_sub, LinearMap.sub_apply] at hadj ⊢
  linarith only [hadj]

/-- The surviving quadratic term is integrable by subtraction of the weak
balances. No integrability of a strong nonlinear forcing is required. -/
theorem AdjointTesting.residual_integrable (h : AdjointTesting v W ψ A B t) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => B s (v s - W s) (v s - W s)) volume 0 t :=
  (h.competitor.integrable.sub h.reference.integrable).congr_ae (h.cancel ht)

/-- Exact terminal difference after cancellation of both mixed terms. -/
theorem AdjointTesting.identity (h : AdjointTesting v W ψ A B t) (ht : 0 ≤ t) :
    ⟪ψ t, v t - W t⟫_ℝ = ⟪ψ 0, v 0 - W 0⟫_ℝ +
      ∫ s in (0 : ℝ)..t, B s (v s - W s) (v s - W s) := by
  have hmem := right_mem_Icc.mpr ht
  rw [inner_sub_right, inner_sub_right, h.competitor.endpoint h.continuous hmem,
    h.reference.endpoint h.continuous hmem, ← intervalIntegral.integral_congr_ae_restrict (h.cancel ht),
    intervalIntegral.integral_sub h.competitor.integrable h.reference.integrable]
  linarith

/-- The gradient bound `g` controls the tested bilinear form. The relative
energy factor `E` controls the squared physical difference from the reference. -/
structure AdjointComparison (v W ψ : ℝ → H) (t : ℝ) (g E : ℝ → ℝ) : Prop where
  testing : ∃ (A : ℝ → H) (B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ), AdjointTesting v W ψ A B t ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ g s ∧ ∀ a b : H, |B s a b| ≤ g s * ‖a‖ * ‖b‖
  relative : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    ‖v s - W s‖ ^ 2 ≤ E s * ‖v 0 - W 0‖ ^ 2

/-- Two-sided observation estimate for any terminal time, including zero.
The only integrated majorant needed is the product of the gradient and
relative energy bounds. -/
theorem AdjointComparison.endpoint_abs (h : AdjointComparison v W ψ t g E) (ht : 0 ≤ t)
    (hi : IntervalIntegrable (fun s => g s * E s) volume 0 t)
    (hQ : (∫ s in (0 : ℝ)..t, g s * E s) ≤ Q) :
    |⟪ψ t, v t - W t⟫_ℝ - ⟪ψ 0, v 0 - W 0⟫_ℝ| ≤ Q * ‖v 0 - W 0‖ ^ 2 := by
  obtain ⟨A, B, test, grad⟩ := h.testing
  rw [test.identity ht, add_sub_cancel_left]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hQ (sq_nonneg _))
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_ae_restrict ht (test.residual_integrable ht).abs (hi.mul_const _)
  filter_upwards [grad, h.relative] with s hg he
  refine (hg.2 _ _).trans ?_
  rw [mul_assoc, ← sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left he hg.1

theorem AdjointComparison.endpoint_le (h : AdjointComparison v W ψ t g E) (ht : 0 ≤ t)
    (hi : IntervalIntegrable (fun s => g s * E s) volume 0 t)
    (hQ : (∫ s in (0 : ℝ)..t, g s * E s) ≤ Q) :
    ⟪ψ t, v t - W t⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + Q * ‖v 0 - W 0‖ ^ 2 := by
  linarith only [(abs_le.mp (h.endpoint_abs ht hi hQ)).2]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.WeakBalance.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakBalance.endpoint

/-- info: 'Navier.Shear.Nonlinear.AdjointTesting.residual_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.AdjointTesting.residual_integrable

/-- info: 'Navier.Shear.Nonlinear.AdjointTesting.identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.AdjointTesting.identity

/-- info: 'Navier.Shear.Nonlinear.AdjointComparison.endpoint_abs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.AdjointComparison.endpoint_abs

/-- info: 'Navier.Shear.Nonlinear.AdjointComparison.endpoint_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.AdjointComparison.endpoint_le
