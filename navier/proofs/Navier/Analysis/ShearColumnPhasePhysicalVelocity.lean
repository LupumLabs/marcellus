import Navier.Analysis.ShearColumnPhaseFlow
import Navier.Analysis.ShearColumnPhysicalClassical

/-!
# Both phases of the second harmonic and a vertical mean

Use Cartesian amplitudes in the transport stencil. The polar form
exhibits the relative phase and the phase independence of launch cost.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Complex AddCircle MeasureTheory
open Physical (Angle Line mode mode_wave mode_shift series parseval periodMean)
open scoped Real ComplexConjugate

set_option autoImplicit false
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def speed (a b c d s y : ℝ) :=
  -2*a*Real.exp (-s)*Real.cos y + 2*b*Real.exp (-4*s)*Real.sin (2*y) +
    2*c*Real.exp (-4*s)*Real.cos (2*y) + d

theorem speed_polar (a r θ d s y : ℝ) :
    speed a (r*Real.cos θ) (r*Real.sin θ) d s y =
      -2*a*Real.exp (-s)*Real.cos y + 2*r*Real.exp (-4*s)*Real.sin (2*y + θ) + d := by
  rw [speed, Real.sin_add]
  ring

/-- Only the vertical component is nonzero and it is independent of z. -/
theorem heat (a b c d s y : ℝ) :
    HasDerivAt (fun t => speed a b c d t y) (deriv (deriv (speed a b c d s)) y) s := by
  have dy (x : ℝ) : HasDerivAt (speed a b c d s)
      (2*a*Real.exp (-s)*Real.sin x + 4*b*Real.exp (-4*s)*Real.cos (2*x) -
        4*c*Real.exp (-4*s)*Real.sin (2*x)) x := by
    have h := hasDerivAt_id' x
    refine (((((h.cos).const_mul (-2*a*Real.exp (-s))).add
      (((h.const_mul 2).sin).const_mul (2*b*Real.exp (-4*s)))).add
      (((h.const_mul 2).cos).const_mul (2*c*Real.exp (-4*s)))).add_const d).congr_deriv ?_
    ring
  rw [show deriv (speed a b c d s) = _ from funext fun x => (dy x).deriv]
  have h := hasDerivAt_id' y
  erw [((((h.sin).const_mul (2*a*Real.exp (-s))).add
    (((h.const_mul 2).cos).const_mul (4*b*Real.exp (-4*s)))).sub
    (((h.const_mul 2).sin).const_mul (4*c*Real.exp (-4*s)))).deriv]
  have t := hasDerivAt_id' s
  refine ((((((t.neg.exp).const_mul (-2*a)).mul_const (Real.cos y)).add
    ((((t.const_mul (-4)).exp).const_mul (2*b)).mul_const (Real.sin (2*y)))).add
    ((((t.const_mul (-4)).exp).const_mul (2*c)).mul_const (Real.cos (2*y)))).add_const d).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

def profile (a b c d s : ℝ) : Line :=
  Physical.profile a b s + (↑(c * Real.exp (-4*s)) : ℂ) • (fourier 2 + fourier (-2)) +
    (d : ℂ) • fourier 0

theorem profile_lift (a b c d s y : ℝ) :
    profile a b c d s (y : Angle) = ↑(speed a b c d s y) := by
  simp only [profile, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Physical.profile_lift, Physical.speed, speed, fourier_neg, Physical.wave_lift,
    map_add, map_mul, conj_ofReal, conj_I, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
  push_cast
  ring

theorem profile_mode (a b c d s : ℝ) (j : ℤ) :
    mode j (profile a b c d s) = forcing a b c d s j := by
  simp only [profile, Physical.profile, map_add, map_sub, map_smul, smul_eq_mul,
    mode_wave, forcing]

theorem profile_transport (a b c d s : ℝ) (j : ℤ) (f : Line) :
    mode j (profile a b c d s * (I • f)) = advection a b c d s (series f) j := by
  simp only [profile, Physical.profile, mul_smul_comm, add_mul, sub_mul, smul_mul_assoc,
    map_smul, map_add, map_sub, mode_shift, smul_eq_mul, sub_neg_eq_add, sub_zero,
    advection, show ∀ k, mode k f = series f k from fun _ => rfl]

def spend (a b c d : ℝ) := (∫ y, ‖profile a b c d 0 y‖^2 ∂haarAddCircle) / 2

theorem spend_lift (a b c d : ℝ) :
    spend a b c d = periodMean (fun y => (speed a b c d 0 y)^2) / 2 := by
  rw [spend, integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0,
    zero_add, smul_eq_mul, periodMean]
  simp only [profile_lift, norm_real, Real.norm_eq_abs, sq_abs]

theorem spend_eq (a b c d : ℝ) : spend a b c d = a^2 + b^2 + c^2 + d^2 / 2 := by
  rw [spend, ← (parseval _).tsum_eq, tsum_eq_sum (s := ({0,1,-1,2,-2} : Finset ℤ))]
  · norm_num [profile_mode, forcing, Complex.sq_norm, Complex.normSq_apply]
    ring
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp [profile_mode, forcing, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2]

theorem spend_polar (a r θ d : ℝ) :
    spend a (r*Real.cos θ) (r*Real.sin θ) d = a^2 + r^2 + d^2 / 2 := by
  rw [spend_eq]
  linear_combination r^2 * (Real.sin_sq_add_cos_sq θ)

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.heat

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.spend_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.spend_eq
