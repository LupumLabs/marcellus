import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Eigen

/-! # Two planar roots of one insertion

Set h = 51/50 and put the source at distance 1+h+h², with strength
μ h²(1+h)² in the rescaled model. At axial coordinates 1 and h²
the respective weights are μ/(h(1+h)) and μ h²/(1+h).
The first root is a maximum and the second passes the saddle test
again. Both conclusions hold on the full interval 0 < τ < μ/4.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Axial

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Frame Eigen
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space} {L : Space →L[ℝ] Space} {W μ τ : ℝ}

def offset : ℝ := 7651/2500
def charge : ℝ := (5151/2500)^2

theorem charge_pos : 0 < charge := by norm_num [charge]

theorem axis (h : Aligned L W u w v μ τ) : ⟪v,offset • u⟫ = 0 := by
  rw [real_inner_smul_right,h.axes.vu,mul_zero]

theorem along (h : Aligned L W u w v μ τ) {x k : ℝ}
    (lt : x < offset) (root : x + k * (x-offset) = 0)
    (wt : charge / (offset-x)^3 = k) :
    x • u ≠ offset • u ∧ model L (offset • u) (μ*charge) (x • u) = 0 ∧
    weightSum W (offset • u) (μ*charge) (x • u) = τ-μ + μ*k ∧
    (slope L (offset • u) (μ*charge) (x • u)).det =
      (μ*(1-2*k)) * (μ*k-τ) * (τ-μ + μ*k) := by
  have pos := sub_pos.mpr lt
  have ds : dist (x • u) (offset • u) = offset - x := by
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,h.axes.first,mul_one,
      Real.norm_of_nonneg pos.le]
  have ne := dist_pos.mp (ds.trans_gt pos)
  have w3 : μ*charge / dist (x • u) (offset • u)^3 = μ*k := by
    rw [ds,mul_div_assoc,wt]
  refine ⟨ne,?_,by rw [weightSum,w3,h.sum],?_⟩
  · rw [model,map_smul,h.first,force_apply,w3]
    linear_combination (norm := module) (μ * root) • u
  have w5 : 3*(μ*charge) / dist (x • u) (offset • u)^5 * (x-offset) * (x-offset) =
      3*(μ*k) := by
    rw [ds,← wt]
    field_simp
    ring
  have wu : ⟪u,v⟫ = 0 := (real_inner_comm _ _).trans h.axes.vu
  refine (h.axes.diagonal ?_ ?_ ?_).1
  · rw [Limit.slope,add_apply,h.first,force_deriv _ ne,← sub_smul,
      real_inner_smul_left,real_inner_self_eq_norm_sq,h.axes.first,one_pow,mul_one,
      w3,smul_smul,w5]
    module
  · rw [Limit.slope,add_apply,h.second,force_deriv _ ne,← sub_smul,
      real_inner_smul_left,h.axes.uw,w3]
    module
  · rw [Limit.slope,add_apply,h.last,h.sum,force_deriv _ ne,← sub_smul,
      real_inner_smul_left,wu,w3]
    module

theorem peak (h : Aligned L W u w v μ τ) :
    u ≠ offset • u ∧ model L (offset • u) (μ*charge) u = 0 ∧
    weightSum W (offset • u) (μ*charge) u < 0 ∧
    (slope L (offset • u) (μ*charge) u).det < 0 := by
  obtain ⟨ne,hit,ws,det⟩ := along (x := 1) (k := 2500/5151) h
    (by norm_num [offset]) (by norm_num [offset]) (by norm_num [offset,charge])
  rw [one_smul] at ne hit ws det
  refine ⟨ne,hit,?_,?_⟩
  · rw [ws]
    linarith [h.gap,h.major]
  rw [det]
  exact mul_neg_of_pos_of_neg
    (mul_pos (by linarith [h.major]) (by linarith [h.major,h.gap]))
    (by linarith [h.gap,h.major])

theorem next (h : Aligned L W u w v μ τ) :
    ∃ z, z ≠ offset • u ∧ model L (offset • u) (μ*charge) z = 0 ∧
      Small (weightSum W (offset • u) (μ*charge) z) (slope L (offset • u) (μ*charge) z).det := by
  let k : ℝ := 2601/5050
  obtain ⟨ne,hit,ws,det⟩ := along (x := 2601/2500) (k := k) h
    (by norm_num [offset]) (by norm_num [offset,k]) (by norm_num [offset,charge,k])
  let m := μ*k-τ
  let r := μ*(2*k-1)
  have pos : 0 < r := mul_pos h.major (by norm_num [k])
  have gap : 4*r < m := by unfold m r k; linarith [h.gap,h.major]
  refine ⟨_,ne,hit,?_⟩
  have mass : τ-μ+μ*k = r-m := by unfold r m; ring
  have orient : μ*(1-2*k)*(μ*k-τ)*(r-m) = m*r*(m-r) := by unfold r m; ring
  rw [ws,det,mass,orient]
  exact (ratio pos (by linarith : r < m)).mpr gap

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Axial
