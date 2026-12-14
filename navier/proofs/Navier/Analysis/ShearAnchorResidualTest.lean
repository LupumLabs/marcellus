import Navier.Analysis.ShearWeakTest

/-!
# Finite moving tests with arbitrary residuals

A finite sum of fixed form vectors with absolutely continuous coefficients
has an exact energy balance with its own time derivative. In particular
the comparison with a weak path needs no evolution equation for the sum.
The weak path may stop before the last knot of the test.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {a b c : MovingTest V H} {T t : ℝ}

namespace MovingTest.Elementary

theorem restrict (ha : Elementary P T a) (ht : t ∈ Icc 0 T) : Elementary P t a := by
  induction ha with
  | mode f x hf =>
    apply Elementary.mode _ _ (hf.mono ?_)
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  | plus _ _ ia ib => exact .plus ia ib

theorem lift_eq (ha : Elementary P T a) (s : ℝ) : P.lift (a.form s) = a.trace s := by
  induction ha with
  | mode f x hf => simp [MovingTest.mode]
  | plus _ _ ia ib => simp [MovingTest.plus, ia, ib]

private theorem cont (ha : Elementary P T a) : ContinuousOn a.trace (uIcc 0 T) := by
  induction ha with
  | mode f x hf => exact hf.continuousOn.smul continuousOn_const
  | plus _ _ ia ib => exact ia.add ib

private theorem linear (ha : Elementary P T a) (L : V →ₗ[ℝ] ℝ) :
    ContinuousOn (fun s => L (a.form s)) (uIcc 0 T) := by
  induction ha with
  | mode f x hf =>
    simp only [MovingTest.mode, map_smul, smul_eq_mul]
    exact hf.continuousOn.mul continuousOn_const
  | plus _ _ ia ib =>
    simp only [MovingTest.plus, Pi.add_apply, map_add]
    exact ia.add ib

private theorem bilinear (ha : Elementary P T a) (hb : Elementary P T b)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ContinuousOn (fun s => L (a.form s) (b.form s)) (uIcc 0 T) := by
  induction ha with
  | mode f x hf =>
    simp only [MovingTest.mode, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact hf.continuousOn.mul (hb.linear (L x))
  | plus _ _ ia ib =>
    simp only [MovingTest.plus, Pi.add_apply, map_add, LinearMap.add_apply]
    exact ia.add ib

private theorem trilinear (ha : Elementary P T a) (hb : Elementary P T b)
    (hc : Elementary P T c) :
    ContinuousOn (fun s => P.B (a.form s) (b.form s) (c.form s)) (uIcc 0 T) := by
  induction ha with
  | mode f x hf =>
    simp only [MovingTest.mode, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact hf.continuousOn.mul (hb.bilinear hc (P.B x))
  | plus _ _ ia ib =>
    simp only [MovingTest.plus, Pi.add_apply, map_add, LinearMap.add_apply]
    exact ia.add ib

private theorem derivative (ha : Elementary P T a) (hb : Elementary P T b) :
    IntervalIntegrable (fun s => a.dt s (b.form s)) volume 0 T := by
  induction ha with
  | mode f x hf =>
    simp only [MovingTest.mode, LinearMap.smul_apply, smul_eq_mul]
    exact hf.intervalIntegrable_deriv.mul_continuousOn (hb.linear _)
  | plus _ _ ia ib =>
    simp only [MovingTest.plus, Pi.add_apply, LinearMap.add_apply]
    exact ia.add ib

theorem rate_integrable (ha : Elementary P T a) (hb : Elementary P T b) :
    IntervalIntegrable (fun s => a.rate P s (b.form s)) volume 0 T :=
  (ha.derivative hb).add (((hb.bilinear ha P.L).add
    (hb.trilinear hb ha)).intervalIntegrable)

private def ProductRule (a b : MovingTest V H) (T : ℝ) : Prop :=
  ⟪a.trace T, b.trace T⟫_ℝ - ⟪a.trace 0, b.trace 0⟫_ℝ =
    ∫ s in (0 : ℝ)..T, a.dt s (b.form s) + b.dt s (a.form s)

private theorem ProductRule.symm (h : ProductRule a b T) : ProductRule b a T := by
  unfold ProductRule at *
  simpa only [real_inner_comm (b.trace _), add_comm (b.dt _ _)] using h

private theorem ProductRule.add (ha : Elementary P T a) (hb : Elementary P T b)
    (hc : Elementary P T c) (ac : ProductRule a c T) (bc : ProductRule b c T) :
    ProductRule (a.plus b) c T := by
  unfold ProductRule at *
  simp only [MovingTest.plus, Pi.add_apply, inner_add_left, LinearMap.add_apply, map_add]
  rw [add_sub_add_comm, ac, bc, ← intervalIntegral.integral_add
    ((ha.derivative hc).add (hc.derivative ha)) ((hb.derivative hc).add (hc.derivative hb))]
  exact intervalIntegral.integral_congr fun _ _ => add_add_add_comm _ _ _ _

private theorem product (ha : Elementary P T a) (hb : Elementary P T b) :
    ProductRule a b T := by
  induction ha with
  | plus ha hb ia ib => exact ProductRule.add ha hb ‹Elementary P T _› ia ib
  | mode f x hf =>
    induction hb with
    | plus hc hd ic id =>
      exact (ProductRule.add hc hd (.mode f x hf) ic.symm id.symm).symm
    | mode g y hg =>
      simp only [ProductRule, MovingTest.mode, LinearMap.smul_apply, LinearMap.comp_apply,
        smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
      change _ = ∫ s in (0 : ℝ)..T, deriv f s * ⟪P.lift x, P.lift (g s • y)⟫_ℝ +
        deriv g s * ⟪P.lift y, P.lift (f s • x)⟫_ℝ
      simp only [map_smul, real_inner_smul_right, real_inner_comm (P.lift x) (P.lift y)]
      rw [show g T * (f T * ⟪P.lift x, P.lift y⟫_ℝ) -
          g 0 * (f 0 * ⟪P.lift x, P.lift y⟫_ℝ) =
          (f T * g T - f 0 * g 0) * ⟪P.lift x, P.lift y⟫_ℝ by ring,
        ← hf.integral_deriv_mul_eq_sub hg, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun _ _ => by ring

/-- The force is the difference of the actual derivative and the drift. -/
theorem energy_tests (ha : Elementary P T a) {v : ℝ → H} {u : ℝ → V}
    (h : WeakCompetitor P v u T) (hT : 0 ≤ T) :
    EnergyTests P v a.trace u a.form (fun s => a.dt s - P.drift (a.form s)) T := by
  have cross := h.toWeakEquation.elementary hT ha
  simp only [WeakEquation.Tested, rate] at cross
  constructor
  · intro x
    simp only [inner_sub_right]
    have hc := ha.cont
    rw [uIcc_of_le hT] at hc
    exact (h.weak x).sub (continuousOn_const.inner hc)
  · filter_upwards [h.traces] with s hs using ⟨hs, ha.lift_eq s⟩
  · simp only [EnergyForms.drift_self]
    exact h.energy.const_mul 2
  · simp only [add_sub_cancel]
    exact (ha.derivative ha).const_mul 2
  · simp only [add_sub_cancel, add_comm (P.drift (u _) _)]
    exact cross.1.const_mul 2
  · filter_upwards [h.inequality, ae_restrict_mem measurableSet_Icc] with s hi hs
    simp only [add_sub_cancel, EnergyForms.drift_self]
    refine ⟨hi, ?_, ?_⟩
    · have eq := (ha.restrict hs).product (ha.restrict hs)
      simpa only [ProductRule, real_inner_self_eq_norm_sq, ← two_mul,
        sub_eq_iff_eq_add', add_comm (‖a.trace 0‖ ^ 2)] using eq
    · rw [real_inner_comm, real_inner_comm (a.trace 0), cross.2 s hs, mul_add,
        ← intervalIntegral.integral_const_mul]
      simp only [add_comm (P.drift (u _) _)]

end MovingTest.Elementary

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.MovingTest.Elementary.rate_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MovingTest.Elementary.rate_integrable

/-- info: 'Navier.Shear.Nonlinear.MovingTest.Elementary.energy_tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MovingTest.Elementary.energy_tests
