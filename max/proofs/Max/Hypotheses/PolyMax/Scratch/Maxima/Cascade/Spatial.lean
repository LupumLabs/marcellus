import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Axial

/-! # The simultaneous spatial pair

Normal balance prescribes the new weight μ−τ. Write k = (μ−τ)/μ.
The displacement from the source has radius (charge/k)^(1/3) and
horizontal coordinate −offset/(1+k). The strict radius comparison
holds throughout k > 3/4. The determinant has a negative two-dimensional
factor and a positive transverse factor. Reversing the normal gives the
second root for exactly the same source.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Spatial

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Frame Eigen Axial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space} {L : Space →L[ℝ] Space} {W μ τ : ℝ}

private theorem compare (k : ℝ) (hk : 3/4 < k) : k*offset^3 < charge*(1+k)^3 := by
  let y := k - 3/4
  have hy : 0 < y := sub_pos.mpr hk
  rw [show k = 3/4 + y by unfold y; ring]
  norm_num [offset,charge]
  nlinarith [sq_nonneg y,pow_pos hy 3]

private theorem radius {k : ℝ} (hk : 3/4 < k) :
    ∃ x b R : ℝ, 0 < R ∧ x^2 + b^2 = R^2 ∧ 0 < b ∧
      charge / R^3 = k ∧ x + offset + k*x = 0 := by
  have kp : 0 < k := by linarith
  let R := (charge/k)^((3:ℝ)⁻¹)
  have cp := charge_pos
  have rp : 0 < R := by unfold R; positivity
  have cube : R^3 = charge/k :=
    Real.rpow_inv_natCast_pow (div_pos cp kp).le (by decide : (3:ℕ) ≠ 0)
  let d := offset / (1+k)
  have dp : 0 < d := div_pos (by norm_num [offset]) (by positivity)
  have cmp : d < R := by
    by_contra! bad
    have le := pow_le_pow_left₀ rp.le bad 3
    rw [cube,show d = offset/(1+k) from rfl,div_pow] at le
    have no := (div_le_div_iff₀ kp (by positivity)).mp le
    linarith only [no,compare k hk]
  have gap : 0 < R^2 - d^2 := sub_pos.mpr ((sq_lt_sq₀ dp.le rp.le).mpr cmp)
  refine ⟨-d,Real.sqrt (R^2-d^2),R,rp,?_,Real.sqrt_pos.mpr gap,?_,?_⟩
  · rw [Real.sq_sqrt gap.le]
    ring
  · rw [cube]
    field_simp
  · unfold d
    field_simp
    ring

private theorem distance (h : Axes u w v) {x b R : ℝ} (rp : 0 < R)
    (sq : x^2 + b^2 = R^2) : ‖x • u + b • v‖ = R := by
  rw [← sq_eq_sq₀ (norm_nonneg _) rp.le,← real_inner_self_eq_norm_sq]
  have uv : ⟪u,v⟫ = 0 := (real_inner_comm _ _).trans h.vu
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    uv,h.vu,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    h.first,h.third,mul_one,sq_abs]
  linarith

theorem above (h : Aligned L W u w v μ τ) :
    ∃ z, z ≠ offset • u ∧ model L (offset • u) (μ*charge) z = 0 ∧
      0 < ⟪v,z⟫ ∧ (slope L (offset • u) (μ*charge) z).det < 0 := by
  let k := (μ-τ)/μ
  have mp := h.major
  have large : 3/4 < k := (lt_div_iff₀ mp).mpr (by linarith [h.gap])
  have cancel : μ*k = μ-τ := mul_div_cancel₀ _ mp.ne'
  obtain ⟨x,b,R,rp,sq,bp,wt,eq⟩ := radius large
  let z := offset • u + (x • u + b • v)
  have sub : z - offset • u = x • u + b • v := add_sub_cancel_left _ _
  have ds : dist z (offset • u) = R := by
    rw [dist_eq_norm,sub,distance h.axes rp sq]
  have ne := dist_pos.mp (ds.trans_gt rp)
  have w3 : μ*charge / dist z (offset • u)^3 = μ*k := by rw [ds,mul_div_assoc,wt]
  have uv : ⟪u,v⟫ = 0 := (real_inner_comm _ _).trans h.axes.vu
  have normal : W + μ*k = 0 := by linarith [h.sum]
  refine ⟨z,ne,?_,?_,?_⟩
  · rw [model,force_apply,sub,w3]
    simp only [z,map_add,map_smul,h.first,h.last]
    linear_combination (norm := module) (μ * eq) • u + (b * normal) • v
  · simpa [z,inner_add_right,real_inner_smul_right,h.axes.vu,h.axes.third] using bp
  let Q := 3*(μ*charge) / dist z (offset • u)^5
  have qp : 0 < Q := by unfold Q; rw [ds]; have := charge_pos; positivity
  have pu : ⟪z - offset • u,u⟫ = x := by
    simp [sub,inner_add_left,real_inner_smul_left,h.axes.vu,h.axes.first]
  have pv : ⟪z - offset • u,v⟫ = b := by
    simp [sub,inner_add_left,real_inner_smul_left,uv,h.axes.third]
  have pw : ⟪z - offset • u,w⟫ = 0 := by
    simp [sub,inner_add_left,real_inner_smul_left,h.axes.uw,h.axes.vw]
  let T := Limit.slope L (offset • u) (μ*charge) z
  have a : T u = (μ + μ*k - Q*x^2) • u + (-Q*x*b) • v := by
    unfold T
    rw [Limit.slope,add_apply,h.first,force_deriv _ ne,w3,pu,sub]
    unfold Q
    module
  have d : T v = (-Q*b*x) • u + (-Q*b^2) • v := by
    unfold T
    rw [Limit.slope,add_apply,h.last,force_deriv _ ne,w3,pv,sub]
    unfold Q
    linear_combination (norm := module) normal • v
  have f : T w = (μ*k-τ) • w := by
    unfold T
    rw [Limit.slope,add_apply,h.second,force_deriv _ ne,w3,pw]
    module
  have det : T.det = -(μ+μ*k)*Q*b^2*(μ*k-τ) := by
    rw [(h.axes.swap.block a d f).1]
    ring
  change T.det < 0
  rw [det]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [h.gap]) qp)
      (by positivity)) (by linarith [h.gap,h.pos])

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Spatial
