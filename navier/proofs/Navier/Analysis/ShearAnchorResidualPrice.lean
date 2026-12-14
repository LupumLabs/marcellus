import Navier.Analysis.ShearAnchorResidualTest
import Navier.Analysis.ShearAnchorPrice

/-!
# Pricing inexact forward and backward tests at one percent

Use a smaller Young coefficient for the integrated stress than for
the isolated trace error. The former must fit under the radial
coefficient of the launch, the latter multiplies a short adjoint increment.
The two dynamic defects use integrated squares, in physical units
against energy directions. Their budgets on the whole slab automatically
cover every earlier stopping time.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A scalar density can be a sum of squared residual channels. No pointwise
smallness is imposed on this density. -/
def ResidualEnergy (P : EnergyForms V H) (r : ℝ → V →ₗ[ℝ] ℝ) (T D : ℝ) : Prop :=
  ∃ E : ℝ → ℝ, IntervalIntegrable E volume 0 T ∧ (∫ s in (0 : ℝ)..T, E s) ≤ D^2 ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ E s ∧ ∀ x, (r s x)^2 ≤ E s * ‖P.lift x‖^2

theorem ResidualEnergy.restrict {P : EnergyForms V H} {r : ℝ → V →ₗ[ℝ] ℝ} {T D t : ℝ}
    (h : ResidualEnergy P r T D) (ht : t ∈ Icc 0 T) : ResidualEnergy P r t D := by
  obtain ⟨E, hi, cap, point⟩ := h
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  refine ⟨E, hi.mono_set ?_, ?_, ae_mono (Measure.restrict_mono sub le_rfl) point⟩
  · rwa [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
  · refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ hi).trans cap
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) point]
      with s hs using hs.1

/-- Subtract the nonnegative rate allowance before applying weak Gronwall.
Only an integrated budget is needed, even for exceptional terminal times. -/
theorem EnergyTests.integrated {P : EnergyForms V H} {v W : ℝ → H} {u w : ℝ → V}
    {r : ℝ → V →ₗ[ℝ] ℝ} {T t K D : ℝ} {E : ℝ → ℝ}
    (tests : EnergyTests P v W u w r T) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hi : IntervalIntegrable E volume 0 T) (cap : (∫ s in (0 : ℝ)..T, E s) ≤ D)
    (rate : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ E s ∧ ∀ x : V,
      2 * (P.L x x + P.B x (w s) x - r s x) ≤ K * ‖P.lift x‖^2 + E s)
    (ht : t ∈ Icc 0 T) :
    ‖v t - W t‖^2 ≤ exp (K * t) * (‖v 0 - W 0‖^2 + D) := by
  have i := ((tests.competitor.add tests.reference).sub tests.cross).sub hi
  refine weak_gronwall (e := fun s => v s - W s) hK (le_add_of_nonneg_right hD)
    tests.weak i ?_ ?_ ht
  · filter_upwards [tests.balances, ae_restrict_mem measurableSet_Icc] with s hb hs
    have sub : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc_right hs.2
    have a := tests.competitor.mono_set sub
    have b := tests.reference.mono_set sub
    have c := tests.cross.mono_set sub
    have budget : (∫ z in (0 : ℝ)..s, E z) ≤ D := by
      refine (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_ hi).trans cap
      filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) rate]
        with z hz using hz.1
    rw [norm_sub_sq_real, norm_sub_sq_real, intervalIntegral.integral_sub ((a.add b).sub c)
      (hi.mono_set sub), intervalIntegral.integral_sub (a.add b) c, intervalIntegral.integral_add a b]
    linarith only [hb.1, hb.2.1, hb.2.2, budget]
  · filter_upwards [rate, tests.traces] with s cost rep
    have h := cost.2 (u s - w s)
    rw [map_sub P.lift, rep.1, rep.2, ← P.cancellation] at h
    linarith only [h]

/-- Two finite space-time tests, with no equations imposed on their coefficients.
Both residuals and both diagonal bounds are independent of the weak competitor. -/
structure ResidualAnchor (P : EnergyForms V H) (w p : MovingTest V H) (T R A : ℝ) : Prop where
  forward : MovingTest.Elementary P T w
  backward : MovingTest.Elementary P T p
  strain : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x (w.form s) x ≤ 0.1 * ‖P.lift x‖^2
  stress : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, |P.B x x (p.form s)| ≤ 7.5 * ‖P.lift x‖^2
  primal : ResidualEnergy P (fun s => w.dt s - P.drift (w.form s)) T R
  dual : ResidualEnergy P (fun s => p.dt s - P.adjoint (w.form s) (p.form s)) T A

namespace ResidualAnchor

variable {P : EnergyForms V H} {w p : MovingTest V H} {v : ℝ → H} {u : ℝ → V}
  {T R A t : ℝ}

theorem restrict (pair : ResidualAnchor P w p T R A) (ht : t ∈ Icc 0 T) :
    ResidualAnchor P w p t R A := by
  have sub := Measure.restrict_mono (μ := volume) (ν := volume)
    (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right ht.2) le_rfl
  exact ⟨pair.forward.restrict ht, pair.backward.restrict ht, ae_mono sub pair.strain,
    ae_mono sub pair.stress, pair.primal.restrict ht, pair.dual.restrict ht⟩

private theorem exp_four : exp 4 ≤ 55 := by
  have h := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h]

private theorem price (hT : T ≤ 0.648295) :
    (∫ s in (0 : ℝ)..T, 7.75 * exp (6.154 * s)) ≤ 69 := by
  have h := (exp_le_exp.mpr (show 6.154 * T ≤ 4 by linarith only [hT])).trans exp_four
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (by norm_num : (6.154 : ℝ) ≠ 0),
    integral_exp, mul_zero, exp_zero, smul_eq_mul]
  linarith only [h]

private theorem growth (hT : T ≤ 0.648295) : exp (6.954 * T) ≤ 121 := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (4 - 6.954 * T))
    (exp_pos (6.954 * T)).le
  rw [← exp_add, add_sub_cancel] at h
  have lo := mul_le_mul_of_nonneg_left (show 0.48 ≤ 4 - 6.954 * T + 1 by linarith only [hT])
    (exp_pos (6.954 * T)).le
  linarith only [lo, h, exp_four]

variable (pair : ResidualAnchor P w p T R A)
  (linear : ∀ x, P.L x x ≤ 2877/1000 * ‖P.lift x‖^2)
  (h : WeakCompetitor P v u T) (hT : T ∈ Icc (0 : ℝ) 0.648295)

include pair linear h hT in
private theorem relative (ht : t ∈ Icc 0 T) :
    ‖v t - w.trace t‖^2 ≤ exp (6.154 * t) * (‖v 0 - w.trace 0‖^2 + 5 * R^2) := by
  obtain ⟨E, hi, cap, point⟩ := pair.primal
  refine (pair.forward.energy_tests h hT.1).integrated (by norm_num) (by positivity)
    (hi.const_mul 5) ?_ ?_ ht
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left cap (by norm_num)
  filter_upwards [pair.strain, point] with s hs hr
  refine ⟨mul_nonneg (by norm_num) hr.1, fun x => ?_⟩
  have cost : -(w.dt s - P.drift (w.form s)) x ≤ √(E s) * ‖P.lift x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq, mul_pow, sq_sqrt hr.1]
    exact hr.2 x
  linarith only [linear x, hs x, cost, sq_sqrt hr.1, sq_nonneg (‖P.lift x‖ - 5 * √(E s))]

include pair linear h hT in
theorem trace_error (seed : v 0 = w.trace 0) :
    ‖v T - w.trace T‖ ≤ 11 * |R| := by
  obtain ⟨E, hi, cap, point⟩ := pair.primal
  have rel := (pair.forward.energy_tests h hT.1).integrated
    (by norm_num : (0 : ℝ) ≤ 6.954) (sq_nonneg R) hi cap (by
      filter_upwards [pair.strain, point] with s hs hr
      refine ⟨hr.1, fun x => ?_⟩
      have cost : -(w.dt s - P.drift (w.form s)) x ≤ √(E s) * ‖P.lift x‖ := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [neg_sq, mul_pow, sq_sqrt hr.1]
        exact hr.2 x
      linarith only [linear x, hs x, cost, sq_sqrt hr.1, sq_nonneg (‖P.lift x‖ - √(E s))])
    (right_mem_Icc.mpr hT.1)
  rw [seed, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at rel
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  exact rel.trans (mul_le_mul_of_nonneg_right ((growth hT.2).trans (by norm_num)) (sq_nonneg _))

private theorem rate_error (x : V) (s : ℝ)
    (stress : ∀ y, |P.B y y (p.form s)| ≤ 7.5 * ‖P.lift y‖^2)
    (dual : ∀ y, |(p.dt s - P.adjoint (w.form s) (p.form s)) y| ≤ A * ‖P.lift y‖) :
    |p.rate P s x - p.rate P s (w.form s)| ≤ 7.75 * ‖P.lift (x - w.form s)‖^2 + A^2 := by
  have eq : p.rate P s x - p.rate P s (w.form s) =
      P.B (x - w.form s) (x - w.form s) (p.form s) +
        (p.dt s - P.adjoint (w.form s) (p.form s)) (x - w.form s) := by
    rw [← P.adjoint_cancel]
    simp only [MovingTest.rate, LinearMap.sub_apply, map_sub]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  linarith only [stress (x - w.form s), dual (x - w.form s),
    sq_nonneg (‖P.lift (x - w.form s)‖ - 2 * A)]

include pair linear h hT in
/-- At either stopping time, leave the signed center integral intact.
The error constant is quadratic in both dynamic defects. -/
theorem tested_center :
    |⟪p.trace T, v T⟫_ℝ - ⟪p.trace 0, v 0⟫_ℝ -
      ∫ s in (0 : ℝ)..T, p.rate P s (w.form s)| ≤
      69 * (‖v 0 - w.trace 0‖^2 + 5 * R^2) + A^2 := by
  obtain ⟨E, hi, cap, point⟩ := pair.dual
  have test := h.toWeakEquation.elementary hT.1 pair.backward
  have center := pair.backward.rate_integrable pair.forward
  rw [test.2 T (right_mem_Icc.mpr hT.1), add_sub_cancel_left,
    ← intervalIntegral.integral_sub test.1 center]
  let d := ‖v 0 - w.trace 0‖^2 + 5 * R^2
  have iq : IntervalIntegrable (fun s => 7.75 * exp (6.154 * s) * d) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine (intervalIntegral.abs_integral_le_integral_abs hT.1).trans
    ((intervalIntegral.integral_mono_ae_restrict hT.1 (test.1.sub center).abs
      (iq.add hi) ?_).trans ?_)
  · filter_upwards [pair.stress, point, h.traces, ae_restrict_mem measurableSet_Icc]
      with s hs hd hu ht
    have est := rate_error (w := w) (A := √(E s)) (u s) s hs (by
      intro x
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs, mul_pow, sq_sqrt hd.1]
      exact hd.2 x)
    rw [sq_sqrt hd.1] at est
    rw [map_sub P.lift, hu, pair.forward.lift_eq s] at est
    refine est.trans (add_le_add ?_ le_rfl)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pair.relative linear h hT ht) (by norm_num)
  · rw [intervalIntegral.integral_add iq hi, intervalIntegral.integral_mul_const]
    exact add_le_add (mul_le_mul_of_nonneg_right (price hT.2) (by unfold d; positivity)) cap

end ResidualAnchor
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.EnergyTests.integrated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.EnergyTests.integrated

/-- info: 'Navier.Shear.Nonlinear.ResidualAnchor.trace_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ResidualAnchor.trace_error

/-- info: 'Navier.Shear.Nonlinear.ResidualAnchor.tested_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ResidualAnchor.tested_center
