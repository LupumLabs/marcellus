import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Navier.Analysis.ShearColumnPhysicalFlow

/-!
# Physical velocity, detector and energy normalizations
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

open Complex AddCircle MeasureTheory
open scoped Real ComplexConjugate

set_option autoImplicit false
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem wave_lift (n : ℤ) (y : ℝ) :
    fourier n (y : Angle) = ↑(Real.cos (n * y)) + ↑(Real.sin (n * y)) * I := by
  rw [fourier_coe_apply, ofReal_cos, ofReal_sin, ← exp_mul_I]
  push_cast
  congr 1
  field_simp

theorem detector_lift (y z : ℝ) :
    (fourier 1 (y : Angle) * fourier 1 (z : Angle)).re = Real.cos (y+z) := by
  rw [wave_lift, wave_lift]
  simp [Real.cos_add, -ofReal_cos, -ofReal_sin]

theorem gradient_lift (z : ℝ) :
    gradient (z : Angle) = ↑(12 * Real.cos z) := by
  simp only [gradient, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.add_apply,
    fourier_neg, wave_lift, Int.cast_one, one_mul, map_add, map_mul, conj_ofReal, conj_I]
  push_cast
  ring

def speed (a b s y : ℝ) :=
  -2*a*Real.exp (-s)*Real.cos y + 2*b*Real.exp (-4*s)*Real.sin (2*y)

theorem profile_lift (a b s y : ℝ) : profile a b s (y : Angle) = ↑(speed a b s y) := by
  simp only [profile, speed, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, fourier_neg, wave_lift, Int.cast_one, one_mul,
    map_add, map_mul, conj_ofReal, conj_I]
  push_cast
  ring_nf
  simp [I_sq]

/-- The roll has no y component or z variation, so the time derivative
equals its y Laplacian without an advection term. -/
theorem heat (a b s y : ℝ) :
    HasDerivAt (fun t => speed a b t y) (deriv (deriv (speed a b s)) y) s := by
  have dy (x : ℝ) : HasDerivAt (speed a b s)
      (2*a*Real.exp (-s)*Real.sin x + 4*b*Real.exp (-4*s)*Real.cos (2*x)) x := by
    have h := hasDerivAt_id' x
    refine (((h.cos).const_mul (-2*a*Real.exp (-s))).add
      (((h.const_mul 2).sin).const_mul (2*b*Real.exp (-4*s)))).congr_deriv ?_
    ring
  rw [show deriv (speed a b s) = _ from funext fun x => (dy x).deriv]
  have h := hasDerivAt_id' y
  erw [(((h.sin).const_mul (2*a*Real.exp (-s))).add
    (((h.const_mul 2).cos).const_mul (4*b*Real.exp (-4*s)))).deriv]
  have t := hasDerivAt_id' s
  refine ((((t.neg.exp).const_mul (-2*a)).mul_const (Real.cos y)).add
    ((((t.const_mul (-4)).exp).const_mul (2*b)).mul_const (Real.sin (2*y)))).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- The physical velocity launch cost. -/
def spend (a b : ℝ) := (∫ y, ‖profile a b 0 y‖^2 ∂haarAddCircle) / 2

theorem spend_eq (a b : ℝ) : spend a b = a^2 + b^2 := by
  rw [spend, ← (parseval _).tsum_eq, tsum_eq_sum (s := ({1,-1,2,-2} : Finset ℤ))]
  · simp only [profile, map_add, map_sub, map_smul, mode_wave, smul_eq_mul]
    norm_num [norm_mul, Real.norm_eq_abs, sq_abs]
    ring
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp [profile, map_smul, mode_wave, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.heat

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.spend_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.spend_eq
