import Navier.Analysis.ShearColumnPhaseExchangeVelocity

/-!
# Exact convolution on both vertical signs

The same zero extension computes the two trial residuals and identifies
the rows where projection of the infinite sector is exact.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Pair Complex
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {S : Band}

private theorem tap (q : S.Field) (j h : Index) (z : ℂ) :
    ∑ m : S.waves, (if j - m.val = h then z else 0) * q m = z * coeff q (j-h) := by
  have rep (m : S.waves) : (if j - m.val = h then z else 0) * q m =
      if m.val = j-h then z * coeff q m.val else 0 := by
    simp only [coeff, dif_pos m.property, ite_mul, zero_mul,
      sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm h, eq_comm (a := j)]
  simp only [rep]
  rw [Finset.sum_coe_sort S.waves (fun m => if m = j-h then z * coeff q m else 0),
    Finset.sum_ite_eq']
  split <;> simp [coeff, *]

theorem transport_coeff (a b c d s : ℝ) (q : S.Field) (j : S.waves) :
    S.transport (velocity a b c d s) q j =
      (j.val.2 : ℂ) * advection a b c d s (fun k => coeff q (k,j.val.2)) j.val.1 := by
  have h (m : S.waves) : (velocity a b c d s).edge j m * q m =
      I * (j.val.2 : ℂ) * ((velocity a b c d s).z (j.val-m.val) * q m) := by
    rw [Velocity.on_output, show (velocity a b c d s).y (j.val-m.val) = 0 from rfl]
    ring
  change ∑ m : S.waves, (velocity a b c d s).edge j m * q m = _
  simp only [h, ← Finset.mul_sum, velocity_z, TwoRoll.velocity_z, add_mul, mul_assoc,
    Finset.sum_add_distrib, tap]
  rcases j with ⟨⟨k,l⟩,hkl⟩
  simp only [advection, Prod.mk_sub_mk, Prod.neg_mk, sub_zero, neg_zero, sub_neg_eq_add,
    map_neg, map_mul, conj_I, conj_ofReal, ofReal_mul]
  ring

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.transport_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.transport_coeff
