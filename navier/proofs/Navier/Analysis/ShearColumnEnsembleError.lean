import Navier.Analysis.ShearColumnEnsembleSlab
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residual control for the moment path

Compare in normalized time on the unit interval. The coupling is skew,
so the heat rates alone can absorb three independent residuals. The
estimate propagates squared endpoint errors across the switch without
taking square roots at the intermediate time.
-/

namespace Navier.Shear.Nonlinear.Column.Ensemble

open Set

set_option autoImplicit false
noncomputable section

private theorem young {i ε : ℝ} (x : ℝ) (hi : |i| ≤ ε) :
    -2*x*i ≤ 0.5*x^2 + 2*ε^2 := by
  linarith only [sq_nonneg (x + 2*i), sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2]

private theorem dissipation {h b c d i j k ε : ℝ}
    (unit : c^2 + d^2 = 1) (length : 0.3 ≤ h)
    (hi : |i| ≤ ε) (hj : |j| ≤ ε) (hk : |k| ≤ ε) (x y z : ℝ) :
    2*x*(h*(-x + b*z*c) - i) + 2*y*(h*(-2*y + b*z*d) - j) +
      2*z*(h*(-(c^2+2*d^2)*z - b*(c*x + d*y)) - k) ≤ 6*ε^2 := by
  have pos : 0 ≤ h := by linarith only [length]
  have lower : 0.3 ≤ h * (c^2+2*d^2) := by
    linarith only [length, congrArg (fun a => h*a) unit, mul_nonneg pos (sq_nonneg d)]
  have heat (w : ℝ) {g : ℝ} (h : 0.3 ≤ g) : 0.5*w^2 ≤ 2*g*w^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [h]) (sq_nonneg w)
  linarith only [heat x length, heat y (show 0.3 ≤ 2*h by linarith only [length]),
    heat z lower, young x hi, young y hj, young z hk]

/-- An error bound in each of the three normalized equations pays at
most six times its square in the final squared Euclidean distance. -/
theorem Slab.error {s r A p q v : ℝ → ℝ} {b c d l u ε : ℝ}
    (path : Slab s r A b c d l u) (length : 0.3 ≤ u-l)
    (cont : ContinuousOn p (Icc 0 1) ∧ ContinuousOn q (Icc 0 1) ∧ ContinuousOn v (Icc 0 1))
    (rate : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ i j k : ℝ,
      HasDerivAt p ((u-l)*(-p x + 6 + b*v x*c) + i) x ∧
      HasDerivAt q ((u-l)*(-2*q x + b*v x*d) + j) x ∧
      HasDerivAt v ((u-l)*(-(c^2+2*d^2)*v x - b*(c*p x + d*q x)) + k) x ∧
      |i| ≤ ε ∧ |j| ≤ ε ∧ |k| ≤ ε) :
    (s u-p 1)^2 + (r u-q 1)^2 + (A u-v 1)^2 ≤
      (s l-p 0)^2 + (r l-q 0)^2 + (A l-v 0)^2 + 6*ε^2 := by
  let t := fun x => l + (u-l)*x
  let X := fun x => s (t x) - p x
  let Y := fun x => r (t x) - q x
  let Z := fun x => A (t x) - v x
  let E := fun x => X x ^ 2 + Y x ^ 2 + Z x ^ 2 - 6*ε^2*x
  have pos : 0 < u-l := by linarith only [length]
  have maps : MapsTo t (Icc 0 1) (Icc l u) := by
    intro x hx
    unfold t
    exact ⟨le_add_of_nonneg_right (mul_nonneg pos.le hx.1),
      by linarith only [mul_le_mul_of_nonneg_left hx.2 pos.le]⟩
  have ct : ContinuousOn t (Icc 0 1) := by unfold t; fun_prop
  have ce : ContinuousOn E (Icc 0 1) := by
    obtain ⟨cs, cr, ca⟩ := path.continuous
    obtain ⟨cp, cq, cv⟩ := cont
    have cx : ContinuousOn X (Icc 0 1) := (cs.comp ct maps).sub cp
    have cy : ContinuousOn Y (Icc 0 1) := (cr.comp ct maps).sub cq
    have cz : ContinuousOn Z (Icc 0 1) := (ca.comp ct maps).sub cv
    unfold E
    fun_prop
  have step (x : ℝ) (hx : x ∈ Ioo 0 1) : ∃ a, HasDerivAt E a x ∧ a ≤ 0 := by
    have mem : t x ∈ Ioo l u := by
      unfold t
      exact ⟨lt_add_of_pos_right _ (mul_pos pos hx.1),
        by linarith only [mul_lt_mul_of_pos_left hx.2 pos]⟩
    have dt : HasDerivAt t (u-l) x := by
      simpa [t] using (((hasDerivAt_id' x).const_mul (u-l)).const_add l)
    obtain ⟨ds, dr, da⟩ := path.rates (t x) mem
    obtain ⟨i,j,k,dp,dq,dv,hi,hj,hk⟩ := rate x hx
    have dx : HasDerivAt X ((u-l)*(-X x + b*Z x*c) - i) x :=
      ((ds.comp x dt).sub dp).congr_deriv (by unfold X Z; ring)
    have dy : HasDerivAt Y ((u-l)*(-2*Y x + b*Z x*d) - j) x :=
      ((dr.comp x dt).sub dq).congr_deriv (by unfold Y Z; ring)
    have dz : HasDerivAt Z ((u-l)*(-(c^2+2*d^2)*Z x - b*(c*X x + d*Y x)) - k) x :=
      ((da.comp x dt).sub dv).congr_deriv (by unfold X Y Z; ring)
    refine ⟨_, (((dx.pow 2).add (dy.pow 2)).add (dz.pow 2)).sub
      ((hasDerivAt_id' x).const_mul (6*ε^2)), ?_⟩
    norm_num
    linarith only [dissipation (b := b) path.unit length hi hj hk (X x) (Y x) (Z x)]
  have mono : AntitoneOn E (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ce
    · rw [interior_Icc]
      exact fun x hx => (step x hx).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(step x hx).choose_spec.1.deriv]
    exact (step x hx).choose_spec.2
  have bound := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [E, X, Y, Z, t, sub_le_iff_le_add] using bound

end
end Navier.Shear.Nonlinear.Column.Ensemble

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.Slab.error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.Slab.error
