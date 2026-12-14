import Navier.Analysis.ShearColumnExteriorEnergy
import Navier.Analysis.ShearColumnPhaseFlow

/-!
# Two vertical harmonics and constant drift

The additional cosine contributes equal real coefficients at ±2.
The drift contributes only at zero.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Pair Complex
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def velocity (a b c d s : ℝ) : Velocity where
  y _ := 0
  z j := (TwoRoll.velocity a b s).z j +
    ↑c * ((if j = (2,0) then ↑(Real.exp (-4*s)) else 0) +
      (if j = -(2,0) then ↑(Real.exp (-4*s)) else 0)) +
    (if j = (0,0) then ↑d else 0)
  real_y _ := by simp
  real_z j := by
    rw [Velocity.real_z]
    simp only [neg_eq_iff_eq_neg, neg_neg, Prod.neg_mk, neg_zero, map_add, map_mul,
      apply_ite (conj : ℂ → ℂ), conj_ofReal, map_zero]
    ring
  divergence := by
    intro j
    have h := (TwoRoll.velocity a b s).divergence j
    change (j.1 : ℂ) * 0 + (j.2 : ℂ) * _ = 0 at h
    rcases j with ⟨i,k⟩
    by_cases hk : k = 0
    · simp [hk]
    simpa [Prod.ext_iff, hk] using h

theorem velocity_z (a b c d s : ℝ) (j : Index) :
    (velocity a b c d s).z j = (TwoRoll.velocity a b s).z j +
      ↑c * ((if j = (2,0) then ↑(Real.exp (-4*s)) else 0) +
        (if j = -(2,0) then ↑(Real.exp (-4*s)) else 0)) +
      (if j = (0,0) then ↑d else 0) := rfl

theorem velocity_zero (a b s : ℝ) :
    velocity a b 0 0 s = TwoRoll.velocity a b s := by
  simp [velocity]
  rfl

theorem velocity_forcing (a b c d s : ℝ) (j : ℤ) :
    (velocity a b c d s).z (j,0) = forcing a b c d s j := by
  simp only [velocity_z, TwoRoll.velocity_z, forcing, Prod.neg_mk, neg_zero,
    Prod.mk.injEq, and_true, map_mul, map_neg, conj_I, conj_ofReal, ofReal_mul]
  split_ifs <;> ring

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.velocity_forcing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.velocity_forcing
