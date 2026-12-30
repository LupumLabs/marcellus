import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainOffset
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSpectrum

/-! # Two regular zeros on the insertion axis

The two weights lie strictly between the transverse ratios.
They straddle the axial critical weight one half, so neither
axial zero is singular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainAxis

open Electrostatics Scale Limit GainSpectrum GainOffset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space} {L : Space →L[ℝ] Space} {μ k l h : ℝ}

structure Good (L : Space →L[ℝ] Space) (a : Space) (c : ℝ) (z : Space) : Prop where
  off : z ≠ a
  hit : model L a c z = 0
  regular : (Limit.slope L a c z).det ≠ 0

theorem along (H : Shape L u w v μ k l) {x r : ℝ}
    (lt : x < offset h) (root : x + r * (x-offset h) = 0)
    (wt : charge h / (offset h-x)^3 = r) (lo : k < r) (hi : r < l) (mid : r ≠ 1/2) :
    Good L (offset h • u) (μ*charge h) (x • u) := by
  have pos := sub_pos.mpr lt
  have ds : dist (x • u) (offset h • u) = offset h - x := by
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,H.axes.first,mul_one,
      Real.norm_of_nonneg pos.le]
  have ne := dist_pos.mp (ds.trans_gt pos)
  have w3 : μ*charge h / dist (x • u) (offset h • u)^3 = μ*r := by
    rw [ds,mul_div_assoc,wt]
  refine ⟨ne,?_,?_⟩
  · rw [model,map_smul,H.first,force_apply,w3]
    linear_combination (norm := module) (μ * root) • u
  have w5 : 3*(μ*charge h) / dist (x • u) (offset h • u)^5 * (x-offset h) * (x-offset h) =
      3*(μ*r) := by
    rw [ds,← wt]
    field_simp
    ring
  have uv : ⟪u,v⟫ = 0 := (real_inner_comm _ _).trans H.axes.vu
  let T := Limit.slope L (offset h • u) (μ*charge h) (x • u)
  have a : T u = (μ*(1-2*r)) • u := by
    unfold T
    rw [Limit.slope,add_apply,H.first,force_deriv _ ne,← sub_smul,
      real_inner_smul_left,real_inner_self_eq_norm_sq,H.axes.first,one_pow,mul_one,
      w3,smul_smul,w5]
    module
  have b : T w = (μ*(r-k)) • w := by
    unfold T
    rw [Limit.slope,add_apply,H.second,force_deriv _ ne,← sub_smul,
      real_inner_smul_left,H.axes.uw,w3]
    module
  have c : T v = (μ*(r-l)) • v := by
    unfold T
    rw [Limit.slope,add_apply,H.third,force_deriv _ ne,← sub_smul,
      real_inner_smul_left,uv,w3]
    module
  change T.det ≠ 0
  rw [(H.axes.diagonal a b c).1]
  have nz : 1 - 2*r ≠ 0 := by intro e; apply mid; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero H.nz nz)
    (mul_ne_zero H.nz (sub_ne_zero.mpr lo.ne'))) (mul_ne_zero H.nz (sub_ne_zero.mpr hi.ne))

theorem pair (H : Shape L u w v μ k l) (W : Window k l h) :
    Good L (offset h • u) (μ*charge h) u ∧
    Good L (offset h • u) (μ*charge h) (h^2 • u) := by
  have hp : 0 < h := by linarith [W.right]
  have lb : 1/(h*(1+h)) < 1/2 :=
    (div_lt_iff₀ (by positivity : 0 < h*(1+h))).mpr (by nlinarith [W.right])
  have ub : 1/2 < h^2/(1+h) :=
    (lt_div_iff₀ (by positivity : 0 < 1+h)).mpr (by nlinarith [W.right])
  constructor
  · simpa using along (x := 1) H (by unfold offset; nlinarith)
      (by unfold offset; field_simp; ring)
      (by rw [show offset h - 1 = h*(1+h) by unfold offset; ring]
          unfold charge
          field_simp) W.lower (lb.trans H.large) lb.ne
  · exact along (x := h^2) H (by unfold offset; nlinarith)
      (by unfold offset; field_simp; ring)
      (by rw [show offset h - h^2 = 1+h by unfold offset; ring]
          unfold charge
          field_simp) (H.small.trans ub) W.upper ub.ne'

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainAxis
