import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainAxis

/-! # Two transverse zeros for each nonaxial eigenvalue

The active transverse direction is v. The zero has a nonzero v
coordinate and zero w coordinate. The unused eigenvalue differs,
so the full three-dimensional determinant is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainPlane

open Electrostatics Scale Limit Frame GainOffset GainAxis
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space} {L : Space →L[ℝ] Space} {μ k l h : ℝ}

private theorem distance (H : Axes u w v) {x b R : ℝ} (rp : 0 < R)
    (sq : x^2 + b^2 = R^2) : ‖x • u + b • v‖ = R := by
  rw [← sq_eq_sq₀ (norm_nonneg _) rp.le,← real_inner_self_eq_norm_sq]
  have uv : ⟪u,v⟫ = 0 := (real_inner_comm _ _).trans H.vu
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    uv,H.vu,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    H.first,H.third,mul_one,sq_abs]
  linarith

theorem above (H : Axes u w v) (first : L u = μ • u)
    (second : L w = (-μ*l) • w) (third : L v = (-μ*k) • v)
    (nz : μ ≠ 0) (nekl : k ≠ l) (hp : 1 < h) (kp : 0 < k)
    (lt : k*offset h^3 < charge h*(1+k)^3) :
    ∃ z, Good L (offset h • u) (μ*charge h) z ∧ 0 < ⟪v,z⟫ ∧ ⟪w,z⟫ = 0 := by
  obtain ⟨x,b,R,rp,sq,bp,wt,eq⟩ := radius hp kp lt
  let z := offset h • u + (x • u + b • v)
  have sub : z - offset h • u = x • u + b • v := add_sub_cancel_left _ _
  have ds : dist z (offset h • u) = R := by rw [dist_eq_norm,sub,distance H rp sq]
  have ne := dist_pos.mp (ds.trans_gt rp)
  have w3 : μ*charge h / dist z (offset h • u)^3 = μ*k := by rw [ds,mul_div_assoc,wt]
  have uv : ⟪u,v⟫ = 0 := (real_inner_comm _ _).trans H.vu
  refine ⟨z,⟨ne,?_,?_⟩,?_,?_⟩
  · rw [model,force_apply,sub,w3]
    simp only [z,map_add,map_smul,first,third]
    linear_combination (norm := module) (μ * eq) • u
  · let Q := 3*(μ*charge h) / dist z (offset h • u)^5
    have qp : Q ≠ 0 := by
      unfold Q
      rw [ds]
      have := positive hp
      exact div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero nz this.ne')) (by positivity)
    have pu : ⟪z - offset h • u,u⟫ = x := by
      simp [sub,inner_add_left,real_inner_smul_left,H.vu,H.first]
    have pv : ⟪z - offset h • u,v⟫ = b := by
      simp [sub,inner_add_left,real_inner_smul_left,uv,H.third]
    have pw : ⟪z - offset h • u,w⟫ = 0 := by
      simp [sub,inner_add_left,real_inner_smul_left,H.uw,H.vw]
    let T := Limit.slope L (offset h • u) (μ*charge h) z
    have a : T u = (μ + μ*k - Q*x^2) • u + (-Q*x*b) • v := by
      unfold T
      rw [Limit.slope,add_apply,first,force_deriv _ ne,w3,pu,sub]
      unfold Q
      module
    have d : T v = (-Q*b*x) • u + (-Q*b^2) • v := by
      unfold T
      rw [Limit.slope,add_apply,third,force_deriv _ ne,w3,pv,sub]
      unfold Q
      module
    have f : T w = (μ*(k-l)) • w := by
      unfold T
      rw [Limit.slope,add_apply,second,force_deriv _ ne,w3,pw]
      module
    have det : T.det = -(μ*(1+k))*Q*b^2*(μ*(k-l)) := by
      rw [(H.swap.block a d f).1]
      ring
    change T.det ≠ 0
    rw [det]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (mul_ne_zero nz (by positivity))) qp) (by positivity))
      (mul_ne_zero nz (sub_ne_zero.mpr nekl))
  · simpa [z,inner_add_right,real_inner_smul_right,H.vu,H.third] using bp
  · rw [real_inner_comm]
    simp [z,inner_add_left,real_inner_smul_left,H.uw,H.vw]

theorem pair (H : Axes u w v) (first : L u = μ • u)
    (second : L w = (-μ*l) • w) (third : L v = (-μ*k) • v)
    (nz : μ ≠ 0) (nekl : k ≠ l) (hp : 1 < h) (kp : 0 < k)
    (lt : k*offset h^3 < charge h*(1+k)^3) :
    ∃ a b, Good L (offset h • u) (μ*charge h) a ∧ Good L (offset h • u) (μ*charge h) b ∧
      0 < ⟪v,a⟫ ∧ ⟪v,b⟫ < 0 ∧ ⟪w,a⟫ = 0 ∧ ⟪w,b⟫ = 0 := by
  obtain ⟨a,ha,pa,za⟩ := above H first second third nz nekl hp kp lt
  have flip : L (-v) = (-μ*k) • (-v) := by rw [map_neg,third,smul_neg]
  obtain ⟨b,hb,pb,zb⟩ := above H.flip first second flip nz nekl hp kp lt
  exact ⟨a,b,ha,hb,pa,by simpa using pb,za,zb⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainPlane
