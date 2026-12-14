import Navier.Analysis.ShearColumnExteriorBand

/-!
# The two guard rows

Interior rows of the compressed generator include every contributing
horizontal frequency. Only rows seven and eight can see the exterior.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Pair Set Complex
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {S : Band}

private theorem sampled_shift (v : Sector) (j : S.waves) (d : Index)
    (hd : j.val-d ∈ S.waves) (z : ℂ) :
    ∑ m : S.waves, (if j.val - m.val = d then z else 0) * sample S v m =
      z * signed v (j.val-d) := by
  rw [Finset.sum_eq_single (⟨j.val-d,hd⟩ : S.waves)]
  · simp [sample_apply]
  · intro m _ hm
    have off : j.val - m.val ≠ d := by
      intro e
      exact hm (Subtype.ext (by simp [← e]))
    rw [if_neg off, zero_mul]
  simp

private theorem sampled_transport (strip_eq : IsStrip S) (v : Sector) (a b s : ℝ)
    (j : S.waves) (hj : |j.val.1| ≤ 6) :
    S.transport (velocity a b s) (sample S v) j =
      (j.val.2 : ℂ) * advection a b s (fun k => signed v (k,j.val.2)) j.val.1 := by
  have inside (d : Index) (hd : |d.1| ≤ 2) (hz : d.2 = 0) : j.val-d ∈ S.waves := by
    rw [strip_eq _, Prod.fst_sub, Prod.snd_sub, hz, sub_zero]
    exact ⟨by simp only [abs_le] at hj hd ⊢; omega, ((strip_eq _).mp j.property).2⟩
  have h (m : S.waves) : (velocity a b s).edge j m * sample S v m =
      I * (j.val.2 : ℂ) * ((velocity a b s).z (j.val-m.val) * sample S v m) := by
    rw [Velocity.on_output, show (velocity a b s).y (j.val-m.val) = 0 from rfl]
    ring
  change ∑ m : S.waves, (velocity a b s).edge j m * sample S v m = _
  simp only [h, ← Finset.mul_sum, velocity_z, add_mul, mul_assoc, Finset.sum_add_distrib,
    sampled_shift v j (1,0) (inside _ (by norm_num) rfl),
    sampled_shift v j (2,0) (inside _ (by norm_num) rfl),
    sampled_shift v j (-(1,0)) (inside _ (by norm_num) rfl),
    sampled_shift v j (-(2,0)) (inside _ (by norm_num) rfl)]
  rcases j with ⟨⟨k,l⟩,hkl⟩
  simp only [advection, Prod.mk_sub_mk, Prod.neg_mk, sub_zero, neg_zero, sub_neg_eq_add,
    map_neg, map_mul, conj_I, conj_ofReal, ofReal_mul]
  ring

def leak (S : Band) (a b s : ℝ) (v w : Sector) :=
  sample S w - S.damping (sample S v) - S.transport (velocity a b s) (sample S v)

theorem leak_guard (strip_eq : IsStrip S) (v w : Sector) (a b s : ℝ)
    (row : ∀ j : ℤ, w j = ((j : ℝ)^2) • v j + advection a b s v j)
    (x : S.Field) (hx : ∀ j : S.waves, 6 < |j.val.1| → x j = 0) :
    ⟪leak S a b s v w, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt |j.val.1| 6 with hj|hj
  · suffices leak S a b s v w j = 0 by rw [this, inner_zero_left]
    simp only [leak, PiLp.sub_apply, sampled_transport strip_eq v a b s j hj,
      damping, LinearMap.coe_mk, AddHom.coe_mk, sample_apply]
    rcases j with ⟨⟨k,l⟩,hkl⟩
    rcases ((strip_eq _).mp hkl).2 with hl|hl <;> change l = _ at hl <;> subst l
    · simp [signed_pos, row, gap]
    simp only [signed, if_neg (by norm_num : (-1 : ℤ) ≠ 1), row, advection, gap,
      Complex.real_smul, map_add, map_sub, map_mul, map_neg, conj_I, conj_ofReal,
      neg_sub, neg_add]
    push_cast
    ring_nf
  rw [hx _ hj, inner_zero_right]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.leak_guard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.leak_guard
