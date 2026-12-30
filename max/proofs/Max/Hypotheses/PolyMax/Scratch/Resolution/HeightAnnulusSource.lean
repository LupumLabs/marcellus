import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Max.Hypotheses.PolyMax.Conditioned.Barrier.Taylor

/-! # Displacement estimates for one source

A three-point comparison of first-order remainders bounds the change
of the derivative at the relative displacement scale. The constants
are absolute and work with both signs, including a zero strength.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSource

open Electrostatics Conditioned Conditioned.WeakSite

set_option autoImplicit false
noncomputable section

variable {x y : Space} {ε t : ℝ}

theorem upper (pos : 0 < ‖x‖) (q : ℝ) :
    ‖derivative q x‖ ≤ 4 * (|q| / ‖x‖^3) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have b := jacobian_bound (p := fun _ : Fin 1 => (0:Space)) (fun _ => q)
    (x := x) (fun _ => norm_pos_iff.mp pos) v
  simpa [jacobian,weight,Conditioned.slope,hv,derivative] using b

theorem remainder (pos : 0 < ‖x‖) (q : ℝ) (near : dist x y ≤ t)
    (small : 2*t ≤ ‖x‖) :
    ‖source q y - source q x - derivative q x (y-x)‖ ≤
      |q| / ‖x‖^3 * t * (512 * (t / ‖x‖)) := by
  have h := field_remainder (p := fun _ : Fin 1 => (0:Space)) (q := fun _ => q)
    (x := x) (y := y) pos (fun _ => by simp) (by linarith only [near,small])
  rw [fderiv_field (fun _ => norm_pos_iff.mp pos)] at h
  have a : ‖source q y - source q x - derivative q x (y-x)‖ ≤
      |q| / ‖x‖^3 * dist x y * (512 * (dist x y / ‖x‖)) := by
    simpa [jacobian,weight,field,Conditioned.slope,derivative,source] using h
  have tp := dist_nonneg.trans near
  exact a.trans (mul_le_mul (mul_le_mul_of_nonneg_left near (by positivity))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right near pos.le) (by norm_num))
    (by positivity) (by positivity))

theorem shift (pos : 0 < ‖x‖) (q : ℝ) (small : 8*ε ≤ 1)
    (near : dist x y ≤ ε * ‖x‖) :
    ‖source q y - source q x‖ ≤ 516 * (|q| / ‖x‖^3) * dist x y := by
  have le : dist x y ≤ ‖x‖/2 :=
    near.trans (by linarith only [mul_le_mul_of_nonneg_right small pos.le,pos])
  have lo : dist x y / ‖x‖ ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have h := remainder pos q (le_refl (dist x y)) (by linarith)
  have bd := (derivative q x).le_of_opNorm_le (upper pos q) (y-x)
  rw [← dist_eq_norm,dist_comm] at bd
  have tri := norm_sub_le (source q y - source q x - derivative q x (y-x))
    (-(derivative q x (y-x)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at tri
  linarith only [tri,h,bd,mul_le_mul_of_nonneg_left lo
    (show 0 ≤ |q| / ‖x‖^3 * dist x y by positivity)]

theorem change (pos : 0 < ‖x‖) (q : ℝ) (ep : 0 < ε) (small : 8*ε ≤ 1)
    (near : dist x y ≤ ε * ‖x‖) :
    ‖derivative q y - derivative q x‖ ≤ 16384 * ε * (|q| / ‖x‖^3) := by
  let t := ε*‖x‖
  let m := |q| / ‖x‖^3
  have tp : 0 < t := by unfold t; positivity
  have mp : 0 ≤ m := by unfold m; positivity
  have le : 8*t ≤ ‖x‖ := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right small pos.le]
  have b : ‖x‖ ≤ 2*‖y‖ := by
    have tri := dist_triangle x y 0
    rw [dist_zero_right,dist_zero_right] at tri
    change _ ≤ t at near
    linarith only [tri,near,le,tp]
  have yp : 0 < ‖y‖ := by linarith
  have bm : |q|/‖y‖^3 ≤ 8*m := by
    have cube := pow_le_pow_left₀ pos.le b 3
    unfold m
    field_simp
    linarith only [mul_le_mul_of_nonneg_left cube (abs_nonneg q)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := y + t • v
  have yz : dist y z = t := by
    rw [dist_comm,dist_eq_norm,show z-y = t • v by unfold z; abel,
      norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos tp]
  have xz : dist x z ≤ 2*t :=
    (dist_triangle ..).trans (by rw [yz]; change dist x y ≤ t at near; linarith)
  have a := remainder pos q xz (by linarith)
  have d := remainder pos q (show dist x y ≤ t from near) (by linarith)
  have e := remainder yp q yz.le (by linarith)
  have f : t/‖y‖ ≤ 2*ε := by
    rw [div_le_iff₀ yp]
    unfold t
    linarith only [mul_le_mul_of_nonneg_left b ep.le]
  have e' := e.trans (mul_le_mul (mul_le_mul_of_nonneg_right bm tp.le)
    (mul_le_mul_of_nonneg_left f (by norm_num)) (by positivity) (by positivity))
  rw [show 2*t/‖x‖ = 2*ε by unfold t; field_simp] at a
  rw [show t/‖x‖ = ε by unfold t; field_simp] at d
  have eq : t • ((derivative q y - derivative q x) v) =
      (source q z - source q x - derivative q x (z-x)) -
      (source q y - source q x - derivative q x (y-x)) -
      (source q z - source q y - derivative q y (z-y)) := by
    simp only [z,sub_apply,map_sub,map_add,map_smul,smul_sub]
    abel
  apply le_of_mul_le_mul_left _ tp
  rw [← abs_of_pos tp,← Real.norm_eq_abs,← norm_smul,eq,Real.norm_eq_abs,abs_of_pos tp]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add a d)) e').trans ?_)
  change _ ≤ t * (16384 * ε * m)
  unfold m at *
  linarith only [mul_nonneg (mul_nonneg mp tp.le) ep.le]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSource
