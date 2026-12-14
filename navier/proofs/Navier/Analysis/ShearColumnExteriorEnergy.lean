import Navier.Analysis.ShearColumnExteriorFlow

/-!
# Reverse evolution on the whole horizontal lattice

Pair the two directions of each jump in the absolutely convergent
energy series. The reverse heat term pays for any finite subset.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Pair Set Complex
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {a b T t : ℝ} {f : ℝ → Sector}

def background : Sector := lp.single 2 0 (-6 * I)

def reverseState (T : ℝ) (f : ℝ → Sector) (t : ℝ) :=
  (Real.exp (-t) / 2) • (f (T-t) + background)

def sourceSector (t : ℝ) := (Real.exp (-t) / 2) • background

theorem velocity_z (a b s : ℝ) (j : Index) :
    (velocity a b s).z j =
      a * ((if j = (1,0) then -(Real.exp (-s) : ℂ) else 0) +
        (if j = -(1,0) then conj (-(Real.exp (-s) : ℂ)) else 0)) +
      b * ((if j = (2,0) then -I * Real.exp (-4*s) else 0) +
        (if j = -(2,0) then conj (-I * Real.exp (-4*s)) else 0)) := rfl

private theorem background_row (a b s : ℝ) (j : ℤ) :
    advection a b s background j = 6 * (velocity a b s).z (j,0) := by
  simp only [advection, background, lp.single_apply, Pi.single_apply, velocity_z,
    Prod.neg_mk, Prod.mk.injEq, neg_zero, and_true, sub_eq_zero, add_eq_zero_iff_eq_neg,
    map_mul, map_neg, conj_I, conj_ofReal, ofReal_mul]
  split_ifs <;> ring_nf <;> simp [I_sq] <;> ring

theorem reverseState_cont (state : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (reverseState T f) (Icc 0 T) := by
  refine (show ContinuousOn (fun t => Real.exp (-t) / 2) (Icc 0 T) by fun_prop).smul
    ((state.comp (f := fun t => T-t) (by fun_prop) ?_).add continuousOn_const)
  intro t h
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem Evolution.reverse_cont (flow : Evolution a b T f) :
    ContinuousOn (reverseState T f) (Icc 0 T) :=
  reverseState_cont flow.state

theorem Evolution.reverse_row (flow : Evolution a b T f) (ht : t ∈ Ioo 0 T) :
    ∃ w : Sector, HasDerivAt (reverseState T f) w t ∧
      ∀ j : ℤ, (w + sourceSector t) j =
        ((j : ℝ)^2) • reverseState T f t j +
          advection a b (T-t) (reverseState T f t) j := by
  obtain ⟨w,hw,row⟩ := flow.row (T-t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  have h := (hw.scomp t ((hasDerivAt_id' t).const_sub T)).add_const background
  refine ⟨_, (((hasDerivAt_id' t).neg.exp).div_const 2).smul h, fun j => ?_⟩
  have bg : (j : ℂ)^2 * background j = 0 := by
    by_cases hj : j = 0 <;> simp [background, hj]
  simp only [reverseState, sourceSector, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, neg_smul, one_smul, lp.coeFn_neg, row, ← background_row,
    advection, Complex.real_smul]
  push_cast
  linear_combination -(Complex.exp (-↑t) / 2 : ℂ) * bg

theorem jump_sum (f : Sector) (k : ℤ) (z : ℂ) :
    HasSum (fun j : ℤ => ⟪f j, z * f (j-k) - conj z * f (j+k)⟫_ℝ) 0 := by
  let g : Sector := ⟨fun j => f (j-k), by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp f.property
    exact (memℓp_gen_iff (by norm_num)).mpr
      (h.comp_injective (i := fun j => j-k) (fun _ _ h => by dsimp at h; omega))⟩
  have h := lp.hasSum_inner (𝕜 := ℝ) f (z • g)
  have e := h.sub ((Equiv.addRight k).hasSum_iff.mpr h)
  rw [sub_self] at e
  refine e.congr_fun fun j => ?_
  simp only [inner_sub_right, Function.comp_apply, Equiv.coe_addRight, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, g, add_sub_cancel_right]
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  simp only [RCLike.inner_apply, starRingEnd_apply]
  simp
  ring

theorem advection_sum (f : Sector) (a b s : ℝ) :
    HasSum (fun j => ⟪f j, advection a b s f j⟫_ℝ) 0 := by
  have h := (jump_sum f 1 (I * -↑(a * Real.exp (-s)))).add
    (jump_sum f 2 (I * (-I * ↑(b * Real.exp (-4*s)))))
  rw [add_zero] at h
  refine h.congr_fun fun j => ?_
  rw [← inner_add_right]
  congr 1
  simp only [advection, map_mul, map_neg, conj_ofReal, conj_I]
  ring

theorem reverse_work_of_skew (v w : Sector) (A : ℤ → ℂ)
    (skew : HasSum (fun j => ⟪v j, A j⟫_ℝ) 0)
    (row : ∀ j : ℤ, w j = ((j : ℝ)^2) • v j + A j)
    (J : Finset ℤ) : ∑ j ∈ J, (j : ℝ)^2 * ‖v j‖^2 ≤ ⟪v,w⟫_ℝ := by
  have h : HasSum (fun j : ℤ => (j : ℝ)^2 * ‖v j‖^2) ⟪v,w⟫_ℝ := by
    have e := (lp.hasSum_inner (𝕜 := ℝ) v w).sub skew
    rw [sub_zero] at e
    refine e.congr_fun fun j => ?_
    simp only [row, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      add_sub_cancel_right]
  exact (h.summable.sum_le_tsum J (fun j _ => by positivity)).trans_eq h.tsum_eq

theorem reverse_work (v w : Sector) (a b s : ℝ)
    (row : ∀ j : ℤ, w j = ((j : ℝ)^2) • v j + advection a b s v j)
    (J : Finset ℤ) : ∑ j ∈ J, (j : ℝ)^2 * ‖v j‖^2 ≤ ⟪v,w⟫_ℝ :=
  reverse_work_of_skew v w _ (advection_sum v a b s) row J

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.reverse_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.reverse_work
