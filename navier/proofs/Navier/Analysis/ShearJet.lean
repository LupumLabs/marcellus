import Navier.Analysis.ShearAdjoint
import Mathlib.Tactic.LinearCombination

/-!
# Testing a weak competitor with a two-term adjoint

Write the approximate physical trajectory as ε f + ε² g. The linear
adjoint and its first correction pair with convection through b and c.
Only the competitor satisfies a weak balance. The trajectory need not
solve the nonlinear equation or start in the ball.

At each instant the adjoint correction cancels the leading mixed terms.
In the shear problem f and the first adjoint are odd under translation
by π in y, while g and the adjoint correction are even. The three parity
identities below remove the remaining terms of degrees two and four.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace Interval

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v f g ψ A : ℝ → H} {b c : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
  {h k z : H} {t ε C R M D E : ℝ}

/-- The adjoint equation in every energy direction, two linearized test
forms and the parity cancellations along the two primal coefficients. -/
structure JetTesting (v f g ψ A : ℝ → H) (b c : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (t ε : ℝ) : Prop where
  continuous : ContinuousOn ψ (Icc 0 t)
  balance : WeakBalance v ψ A (fun s => b s + ε • c s) t
  adjoint : ∀ s ∈ Icc 0 t, ∀ x : H, ⟪A s, x⟫_ℝ = -ε * (b s (f s) x + b s x (f s))
  parity : ∀ s ∈ Icc 0 t, b s (f s) (f s) = 0 ∧ b s (g s) (g s) = 0 ∧
    c s (f s) (g s) + c s (g s) (f s) = 0
  integrable : IntervalIntegrable (fun s => c s (f s) (f s)) volume 0 t

/-- A common translation gives all three selection rules. Only its
action on the two paths and on the tested forms is used. -/
theorem JetTesting.parity_of_translation (τ : H → H)
    (hf : ∀ s ∈ Icc 0 t, τ (f s) = -f s) (hg : ∀ s ∈ Icc 0 t, τ (g s) = g s)
    (hb : ∀ s ∈ Icc 0 t, ∀ x y, b s (τ x) (τ y) = -b s x y)
    (hc : ∀ s ∈ Icc 0 t, ∀ x y, c s (τ x) (τ y) = c s x y) :
    ∀ s ∈ Icc 0 t, b s (f s) (f s) = 0 ∧ b s (g s) (g s) = 0 ∧
      c s (f s) (g s) + c s (g s) (f s) = 0 := by
  intro s hs
  have ff := hb s hs (f s) (f s)
  have gg := hb s hs (g s) (g s)
  have fg := hc s hs (f s) (g s)
  have gf := hc s hs (g s) (f s)
  simp only [hf s hs, hg s hs, map_neg, LinearMap.neg_apply, neg_neg] at ff gg fg gf
  exact ⟨by linarith only [ff], by linarith only [gg], by linarith only [fg, gf]⟩

/-- A pointwise obstruction if the mixed parity identity is dropped.
Take f = g = 1, b = 0, c ordinary multiplication, and zero distance
from the jet. Both b cancellations hold, but the error after removing
the cubic term exceeds any fixed fifth-order allowance for small ε. -/
theorem JetTesting.mixed_parity_obstruction (hε : 0 < ε) (small : C * ε < 2) :
    let c := LinearMap.mul ℝ ℝ
    let w := ε + ε^2
    C * ε^5 < ε * c w w - ε^3 * c 1 1 := by
  change C * ε^5 < ε * ((ε + ε^2) * (ε + ε^2)) - ε^3 * (1 * 1)
  linarith only [mul_lt_mul_of_pos_right small (show 0 < ε^4 by positivity),
    pow_nonneg hε.le 5]

/-- After subtracting the frozen cubic term the error is quadratic in the
distance to the jet, linear with an ε² factor, or already of degree five. -/
theorem JetTesting.expand (j : JetTesting v f g ψ A b c t ε) {s : ℝ} (hs : s ∈ Icc 0 t)
    {e : H} (he : v s = e + (ε • f s + ε^2 • g s)) :
    let B := b s + ε • c s
    ⟪A s, v s⟫_ℝ + B (v s) (v s) - ε^3 * c s (f s) (f s) =
      B e e + ε^2 * (B (g s) e + B e (g s) + c s (f s) e + c s e (f s)) +
        ε^5 * c s (g s) (g s) := by
  obtain ⟨ff, gg, fg⟩ := j.parity s hs
  dsimp only
  rw [j.adjoint s hs, he]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    smul_eq_mul, ff, gg]
  linear_combination ε^4 * fg

private theorem form_sum_bound {L : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {x y : H}
    (bound : ∀ u w, |L u w| ≤ M * ‖u‖ * ‖w‖) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ E)
    (hM : 0 ≤ M) : |L x y| ≤ M * C * E := by
  have := (norm_nonneg _).trans hx
  exact (bound x y).trans (by gcongr)

private theorem JetTesting.pointwise (j : JetTesting v f g ψ A b c t ε)
    (hε : ε ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M) {s : ℝ} (hs : s ∈ Icc 0 t)
    (hf : ‖f s‖ ≤ M) (hg : ‖g s‖ ≤ M)
    (hb : ∀ x y, |b s x y| ≤ M * ‖x‖ * ‖y‖)
    (hc : ∀ x y, |c s x y| ≤ M * ‖x‖ * ‖y‖)
    (he : ‖v s - (ε • f s + ε^2 • g s)‖ ≤ E) :
    |⟪A s, v s⟫_ℝ + (b s + ε • c s) (v s) (v s) - ε^3 * c s (f s) (f s)| ≤
      2 * M * E^2 + 6 * M^2 * ε^2 * E + ε^5 * M^3 := by
  let e := v s - (ε • f s + ε^2 • g s)
  let B := b s + ε • c s
  have hB (x y : H) : |B x y| ≤ 2 * M * ‖x‖ * ‖y‖ := by
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hε.1]
    linarith only [hb x y, hc x y, mul_le_of_le_one_left (abs_nonneg (c s x y)) hε.2]
  have h₂ : 0 ≤ 2 * M := by positivity
  have mix : |B (g s) e + B e (g s) + c s (f s) e + c s e (f s)| ≤ 6 * M^2 * E := by
    have ab := abs_add_le (B (g s) e) (B e (g s))
    have abc := abs_add_le (B (g s) e + B e (g s)) (c s (f s) e)
    refine (abs_add_le _ _).trans ?_
    linarith only [ab, abc, form_sum_bound hB hg he h₂, form_sum_bound hB he hg h₂,
      form_sum_bound hc hf he hM, form_sum_bound hc he hf hM]
  rw [j.expand hs (show v s = e + (ε • f s + ε^2 • g s) from (sub_add_cancel _ _).symm)]
  have h₅ := pow_nonneg hε.1 5
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg h₅]
  linarith only [form_sum_bound hB he he h₂, mul_le_mul_of_nonneg_left mix (sq_nonneg ε),
    mul_le_mul_of_nonneg_left (form_sum_bound hc hg hg hM) h₅]

/-- The relative estimate can come from a forced energy comparison. Its
R ε³ term pays for the residual of the approximate physical trajectory.
D is the time integral of the frozen cubic term. -/
structure JetComparison (v f g ψ : ℝ → H) (t ε C R M D : ℝ) (k h z : H) : Prop where
  time : t ∈ Icc (0 : ℝ) 1
  nonneg : 0 ≤ C ∧ 0 ≤ R ∧ 0 ≤ M
  initial : v 0 = ε • k
  seed : f 0 = h ∧ g 0 = z
  testing : ∃ A b c, JetTesting v f g ψ A b c t ε ∧
    D = (∫ s in (0 : ℝ)..t, c s (f s) (f s)) ∧
    ∀ s ∈ Icc 0 t, ‖f s‖ ≤ M ∧ ‖g s‖ ≤ M ∧
      (∀ x y, |b s x y| ≤ M * ‖x‖ * ‖y‖) ∧ (∀ x y, |c s x y| ≤ M * ‖x‖ * ‖y‖)
  relative : ∀ s ∈ Icc 0 t, ‖v s - (ε • f s + ε^2 • g s)‖ ≤
    C * ε * ‖k - (h + ε • z)‖ + R * ε^3

/-- A scalar error bound for a single competitor. No normalization,
attainment, or regularity of a maximizing input is assumed. -/
theorem JetComparison.endpoint (j : JetComparison v f g ψ t ε C R M D k h z)
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    let E := C * ε * ‖k - (h + ε • z)‖ + R * ε^3
    |⟪ψ t, v t⟫_ℝ - ε * ⟪ψ 0, k⟫_ℝ - ε^3 * D| ≤
      2 * M * E^2 + 6 * M^2 * ε^2 * E + ε^5 * M^3 := by
  intro E
  obtain ⟨A, b, c, test, rfl, size⟩ := j.testing
  rw [test.balance.endpoint test.continuous (right_mem_Icc.mpr j.time.1),
    j.initial, real_inner_smul_right, add_sub_cancel_left,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      test.balance.integrable (test.integrable.const_mul _), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    2 * M * E^2 + 6 * M^2 * ε^2 * E + ε^5 * M^3) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le j.time.1] at hs
    have h := Ioc_subset_Icc_self hs
    obtain ⟨hf, hg, hb, hc⟩ := size s h
    rw [Real.norm_eq_abs]
    exact test.pointwise hε j.nonneg.2.2 h hf hg hb hc (j.relative s h)
  · rw [sub_zero, abs_of_nonneg j.time.1]
    have := j.nonneg.2.2
    have := j.nonneg.2.1
    have := j.nonneg.1
    have := hε.1
    unfold E
    exact mul_le_of_le_one_right (by positivity) j.time.2

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.JetTesting.parity_of_translation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetTesting.parity_of_translation

/-- info: 'Navier.Shear.Nonlinear.JetTesting.mixed_parity_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetTesting.mixed_parity_obstruction

/-- info: 'Navier.Shear.Nonlinear.JetTesting.expand' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetTesting.expand

/-- info: 'Navier.Shear.Nonlinear.JetComparison.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetComparison.endpoint
