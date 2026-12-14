import Navier.Analysis.ShearColumnPhaseExchangeStencil
import Navier.Analysis.ShearColumnPhaseGrid

/-!
# Row prices with an imaginary trial correction

Use X + i d Q in the rotated positive sector and a real dual P.
The correction contributes to both parts of the primal defect.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def row (a b c d T t : ℝ) (X P Q dX dP dQ : ℤ → ℝ) (j : ℤ) :=
  let r := dX j + (j:ℝ)^2 * X j - transportRow a b (T-t) X j + d * imagRow c d (T-t) Q j
  let v := d * (dQ j + (j:ℝ)^2 * Q j - transportRow a b (T-t) Q j) - imagRow c d (T-t) X j
  let s := dP j - (j:ℝ)^2 * P j - transportRow a b (T-t) P j + sourceRow t j
  2 * (sourceRow t j * X j - P j * r) + 2 * (r - t/2*s)^2 +
    2 * (v + t/2*imagRow c d (T-t) P j)^2

variable {x p : ℝ → strip.Field} {X P Q dX dP dQ : ℤ → ℝ}

theorem density_eq (a b c d T t : ℝ)
    (hX : ∀ j, 6 < |j| → X j = 0) (hP : ∀ j, 6 < |j| → P j = 0)
    (hQ : ∀ j, 6 < |j| → Q j = 0)
    (hx : x t = lift X + d • imagLift Q) (hp : p t = lift P)
    (hdx : deriv x t = lift dX + d • imagLift dQ) (hdp : deriv p t = lift dP) :
    density (velocity a b c d) T x p t =
      ∑ i ∈ Finset.range 17, row a b c d T t X P Q dX dP dQ ((i : ℤ)-8) := by
  let r := dX + (fun j : ℤ => (j:ℝ)^2 * X j) - transportRow a b (T-t) X + d • imagRow c d (T-t) Q
  let v := d • (dQ + (fun j : ℤ => (j:ℝ)^2 * Q j) - transportRow a b (T-t) Q) - imagRow c d (T-t) X
  let s := dP - (fun j : ℤ => (j:ℝ)^2 * P j) - transportRow a b (T-t) P + sourceRow t
  have primal : primalDefect (velocity a b c d) T x t = lift r + imagLift v := by
    simp only [primalDefect, reverseOp, generator, LinearMap.sub_apply, hx, hdx, r, v,
      map_add, map_sub, map_smul, transport_lift _ _ _ _ _ X hX,
      transport_imagLift _ _ _ _ _ Q hQ, damping_lift, damping_imagLift, smul_add, smul_sub]
    abel
  have dual : dualDefect (velocity a b c d) T p t = lift s - imagLift (imagRow c d (T-t) P) := by
    simp only [dualDefect, hp, hdp, s, map_add, map_sub,
      transport_lift _ _ _ _ _ P hP, damping_lift, source_lift]
    abel
  have residual : lift r + imagLift v - (t/2) • (lift s - imagLift (imagRow c d (T-t) P)) =
      lift (r - (t/2) • s) + imagLift (v + (t/2) • imagRow c d (T-t) P) := by
    simp only [map_sub, map_add, map_smul, smul_sub]
    abel
  simp only [density, primal, dual, residual, hx, hp, source_lift,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_right,
    lift_imagLift, imagLift_lift, imagLift_inner, mul_zero, add_zero, zero_add, lift_inner,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [row, r, s, v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem endpoint_eq (d T : ℝ) (hx : x T = lift X + d • imagLift Q) (hp : p T = lift P) :
    endpoint T x p = ∑ i ∈ Finset.range 17, (endpointRow T X P ((i:ℤ)-8) +
      (2 * massPrice 0.192 T + 4*T*(2*massPrice 0.192 T)^2) * (Q ((i:ℤ)-8))^2 * d^2) := by
  let c := massPrice 0.192 T
  have residual : lift (sourceRow T) + (2*c) • (lift X + d • imagLift Q) - lift P =
      lift (sourceRow T + (2*c) • X - P) + (2*c) • d • imagLift Q := by
    rw [map_sub, map_add, map_smul, smul_add]
    abel
  unfold c at residual
  simp only [endpoint, hx, hp, source_lift, residual,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_left, lift_imagLift, imagLift_lift,
    imagLift_inner, mul_zero, add_zero, zero_add, lift_inner,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [endpointRow, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.density_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.density_eq

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.endpoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.endpoint_eq
