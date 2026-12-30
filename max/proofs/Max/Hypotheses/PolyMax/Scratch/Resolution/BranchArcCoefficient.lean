import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrder
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcPolynomial
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCone

/-! # The first variable coefficient in physical height

The axial height z has a regular local inverse t=z·m(z), with m(0)=1.
Consequently the leading variation measured in physical height agrees
with half the first nonzero coefficient in the rational parameter.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCoefficient

open Electrostatics BranchArcFrame BranchArcTerms BranchArcPolynomial BranchCircleInverse
open BranchCircleVariation BranchCircleCone BranchCircleOrder Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {v : Space} {a b : ℝ} {k : ℕ} {f g : ℝ → ℝ}

def factor (v : Space) (z : ℝ) := 2 / (1 + Real.sqrt (1-4*‖v‖^2*z^2))

theorem factor_zero (v : Space) : factor v 0 = 1 := by norm_num [factor]

theorem smooth (v : Space) : ContDiffAt ℝ ω (factor v) 0 := by
  have c : ContDiffAt ℝ ω (fun z : ℝ => 1-4*‖v‖^2*z^2) 0 := by fun_prop
  exact contDiffAt_const.div (contDiffAt_const.add (c.sqrt (by norm_num))) (by norm_num)

theorem inverse (v : Space) :
    ∀ᶠ z in 𝓝 (0:ℝ), axial v (z * factor v z) = z := by
  have c : Continuous (fun z : ℝ => 1-4*‖v‖^2*z^2) := by fun_prop
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) <
    1-4*‖v‖^2*0^2 by norm_num))] with z hz
  have eq : factor v z = H v (z * factor v z) := by
    unfold factor H
    have d : 0 < 1 + Real.sqrt (1-4*‖v‖^2*z^2) := by positivity
    field_simp
    linarith only [Real.sq_sqrt hz.le]
  rw [axial,div_eq_iff (Hpos ..).ne',← eq]

theorem den_zero (v : Space) (a b : ℝ) : den v a b 0 = 2 := by
  norm_num [den,BranchArcFrame.scale,N,H]

theorem smooth_den (v : Space) (a b : ℝ) : ContDiffAt ℝ ω (den v a b) 0 := by
  have ch : ContDiffAt ℝ ω (H v) 0 := by unfold H; fun_prop
  have cn : ContDiffAt ℝ ω (N v a b) 0 := by unfold N; fun_prop
  have cs : ContDiffAt ℝ ω (BranchArcFrame.scale v a b) 0 :=
    (cn.div ch (Hpos ..).ne').sqrt (by norm_num [N,H])
  unfold den
  fun_prop

theorem coefficient (eq : ∀ᶠ t in 𝓝 (0:ℝ), den v a b t * f (axial v t) = t^k*g t)
    (cg : ContDiffAt ℝ ω g 0) : Coeff f k (g 0 / 2) := by
  let i := fun z => z * factor v z
  have i0 : i 0 = 0 := by simp [i]
  have ci : ContDiffAt ℝ ω i 0 := contDiffAt_id.mul (smooth v)
  have cd : ∀ᶠ t in 𝓝 0, den v a b t ≠ 0 :=
    (smooth_den v a b).continuousAt.eventually_ne (by rw [den_zero]; norm_num)
  let u := fun z => factor v z ^ k * g (i z) / den v a b (i z)
  have cu : ContDiffAt ℝ ω u 0 :=
    (((smooth v).pow k).mul ((show ContDiffAt ℝ ω g (i 0) by rwa [i0]).comp 0 ci)).div
      ((show ContDiffAt ℝ ω (den v a b) (i 0) by rw [i0]; exact smooth_den ..).comp 0 ci)
      (by simp [i0,den_zero])
  have lim : Tendsto i (𝓝 0) (𝓝 0) := by
    simpa only [i0] using ci.continuousAt.tendsto
  have h : ∀ᶠ z in 𝓝 (0:ℝ), f z = z^k * u z := by
    filter_upwards [lim.eventually eq,lim.eventually cd,inverse v] with z he nd hi
    change axial v (i z) = z at hi
    rw [hi] at he
    apply mul_left_cancel₀ nd
    rw [he]
    unfold u
    field_simp
    unfold i
    ring
  simpa [u,i0,factor_zero,den_zero] using leading h cu

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCoefficient
