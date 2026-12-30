import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixData

/-! # Exact values of the physical field along the normal

Antipodal pairs cancel the in-plane components for every height,
even when their radii are different. The rational sign tests therefore
hold on a single spatial line before any generic perturbation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixAxis

open Electrostatics BranchArcSystem BranchSixData BranchSixKernel BranchSixPattern
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

theorem distance {u : Space} {t : ℝ} (hp : -1<t) (hu : ‖u‖ = 1) (hz : ⟪Z,u⟫ = 0)
    (z : ℝ) : dist (z • Z) (Real.sqrt (1+t) • u) = r z t := by
  apply (sq_eq_sq₀ dist_nonneg (positive z hp).le).mp
  rw [square z hp,dist_eq_norm,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,hz,
    norm_smul,norm_smul,norm_Z,hu,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,
    sq_abs,Real.sq_sqrt (by linarith : 0 ≤ 1+t)]
  ring

def term (z c : ℝ) (u : Space) := (c/dist (z • Z) u^3) • (z • Z-u)

theorem pair {u : Space} {t : ℝ} (hp : -1<t) (hu : ‖u‖ = 1) (hz : ⟪Z,u⟫ = 0)
    (z c : ℝ) :
    term z c (Real.sqrt (1+t) • u) + term z c (-(Real.sqrt (1+t) • u)) =
      (2*z*(c*K z t)) • Z := by
  rw [term,term,distance hp hu hz,← smul_neg,distance hp (by rwa [norm_neg])
    (by rw [inner_neg_right,hz,neg_zero]),K]
  module

theorem actual {t : ℝ} (ok : |t|<1) (h z : ℝ) :
    field (p t) (q h t) (z • Z) = sample h t z • Z := by
  have f := pair (u := X) (abs_lt.mp ok).1 (by simp [X,BranchCircleData.u])
    (by norm_num [X,Z,BranchCircleData.e,BranchCircleData.u,
      EuclideanSpace.inner_single_left,PiLp.single_apply]; decide) z (1+A h*t)
  have g := pair (u := Y) (show -1< -t by linarith [(abs_lt.mp ok).2])
    (by simp [Y,BranchCircleSystem.axis])
    (by norm_num [Y,Z,BranchCircleData.e,BranchCircleSystem.axis,
      EuclideanSpace.inner_single_left,PiLp.single_apply]; decide) z (1-A h*t)
  rw [← sub_eq_add_neg] at g
  have k := pair (u := W) (by norm_num : (-1:ℝ)<0) norm_W
    (by norm_num [Z,BranchCircleData.e,W,EuclideanSpace.inner_single_left,Matrix.cons_val_two])
    z (-2+B h*t^2)
  rw [add_zero,Real.sqrt_one,one_smul] at k
  change (∑ i, term z (q h t i) (p t i)) = _
  simp [q,p,Fin.sum_univ_succ]
  rw [← add_assoc,← add_assoc (term z (1-A h*t) _),f,g,k]
  rw [sample,value]
  module

theorem reference (z : ℝ) : Equilibrium (p 0) (q 0 0) (z • Z) := by
  have eq := BranchArcTangent.equilibrium frame root balanced z
  simpa only [BranchArcFrame.point,BranchArcFrame.step,BranchArcFrame.H,norm_zero,
    zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,inv_one,smul_zero,one_smul,zero_add] using eq

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixAxis
