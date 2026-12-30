import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Pair

/-! # The single-point obstruction has a nonzero derivative -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X a v b : Space}

theorem quad_euler (hx : X ≠ 0) (v b : Space) :
    fderiv ℝ (quad v b) X X = (-4 : ℝ) • quad v b X := by
  let J := fderiv ℝ (tidal v)
  have an := (tidal_source v).analytic hx
  have d : HasFDerivAt J (fderiv ℝ J X) X := an.fderiv.differentiableAt.hasFDerivAt
  have radial := d.clm_apply (hasFDerivAt_id (𝕜 := ℝ) X)
  have simple := an.differentiableAt.hasFDerivAt.const_smul (-3 : ℝ)
  have eq : (fun Z => J Z Z) =ᶠ[𝓝 X] (fun Z => (-3 : ℝ) • tidal v Z) :=
    (eventually_ne_nhds hx).mono fun _ h => quad_radial h v
  have r : fderiv ℝ J X b X + J X b = (-3 : ℝ) • J X b := by
    rw [add_comm]
    exact DFunLike.congr_fun (radial.unique (simple.congr_of_eventuallyEq eq)) b
  have q : fderiv ℝ (quad v b) X X = fderiv ℝ J X X b :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ Space b).hasFDerivAt.comp X d).fderiv X
  rw [q,show fderiv ℝ J X X b = fderiv ℝ J X b X from
    an.contDiffAt.isSymmSndFDerivAt_of_omega.eq X b,eq_sub_of_add_eq r]
  change (-3 : ℝ) • J X b - J X b = (-4 : ℝ) • J X b
  module

private theorem quad_slope (hx : X ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0) (zero : quad v b X = 0) :
    fderiv ℝ (quad v b) X ≠ 0 := by
  obtain ⟨xv,bv⟩ := quad_ker hx hb zero
  have xb := (quad_ker hx hv ((quad_swap hx b v).trans zero)).1
  let Z (t : ℝ) := X + t • v
  have z0 : Z 0 = X := by simp [Z]
  have dz : HasDerivAt Z v 0 := line X v
  let c (t : ℝ) := -3 / ‖Z t‖^5 * ‖v‖^2 * ‖b‖^2
  have dr : DifferentiableAt ℝ (fun t => ‖Z t‖) 0 :=
    dz.differentiableAt.norm ℝ (z0.trans_ne hx)
  have nc : ‖Z 0‖^5 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (z0.trans_ne hx))
  have dc : DifferentiableAt ℝ c 0 :=
    (((differentiableAt_const (-3 : ℝ)).div (dr.pow 5) nc).mul_const _).mul_const _
  have eq : (fun t => ⟪quad v b (Z t),b⟫) =ᶠ[𝓝 (0 : ℝ)] (fun t => c t * t) := by
    filter_upwards [dz.continuousAt.eventually_ne (z0.trans_ne hx)] with t ht
    rw [quad_dot ht]
    simp only [Z,c,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm b v,xv,xb,bv]
    ring
  have d := slope (quad v b) ((quad_source v b).analytic hx).differentiableAt v
  have der := (d.inner ℝ (hasDerivAt_const 0 b)).unique
    ((dc.hasDerivAt.mul (hasDerivAt_id' 0)).congr_of_eventuallyEq eq)
  intro vanish
  simp only [vanish,zero_apply,inner_zero_left,inner_zero_right,add_zero,
    mul_one,mul_zero,zero_add,c,z0] at der
  exact (show -3 / ‖X‖^5 * ‖v‖^2 * ‖b‖^2 ≠ 0 by positivity) der.symm

theorem single_distinct (hx : X ≠ 0) (hv : v ≠ 0) (ne : a ≠ 0 ∨ b ≠ 0)
    (zero : tidal a X + quad v b X = 0) :
    fderiv ℝ (tidal a) X + fderiv ℝ (quad v b) X ≠ 0 := by
  intro vanish
  have e : quad a X X + fderiv ℝ (quad v b) X X = 0 := DFunLike.congr_fun vanish X
  rw [quad_radial hx,quad_euler hx] at e
  have q : quad v b X = 0 := by
    linear_combination (norm := module) (-3 : ℝ) • zero - e
  rw [q,add_zero] at zero
  have ha : a = 0 := by_contra fun h => action_ne hx h zero
  have hb := ne.resolve_left (not_not.mpr ha)
  have za : tidal a = 0 := by
    funext Z
    simp [tidal,action,dipole,ha]
  rw [za,fderiv_zero,Pi.zero_apply,zero_add] at vanish
  exact quad_slope hx hv hb q vanish

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
