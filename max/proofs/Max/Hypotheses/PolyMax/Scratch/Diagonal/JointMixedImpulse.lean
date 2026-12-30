import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLinear
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # Force changes with simultaneous spatial and charge motion -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedImpulse

open Electrostatics Conditioned JointMixedLinear Resolution.SplitScale

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q b : Fin n → ℝ} {x y : Space} {g ρ u : ℝ}

def linear (p : Fin n → Space) (q b : Fin n → ℝ) (x : Space) (u : ℝ) (v : Space) :=
  fderiv ℝ (field p q) x v + u • field p b x

theorem affine (p : Fin n → Space) (q b : Fin n → ℝ) (y : Space) (u : ℝ) :
    field p (q + u • b) y = field p q y + u • field p b y := by
  simp only [field,weight,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,mul_div_assoc,
    add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

theorem change (h : Step p q b x y g ρ u) :
    ‖field p b y - field p b x‖ ≤ 260 * slope p b x * dist x y := by
  have r := field_remainder (q := b) h.gap h.low h.close
  have le : dist x y / g ≤ 1/2 := (div_le_iff₀ h.gap).mpr (by linarith [h.close])
  have d : ‖fderiv ℝ (field p b) x (y-x)‖ ≤ 4 * (slope p b x * dist x y) := by
    rw [fderiv_field h.off,dist_comm x y,dist_eq_norm]
    exact WeakSite.jacobian_bound b h.off _
  linarith only [d,(norm_sub_norm_le ..).trans r,
    mul_le_mul_of_nonneg_left le (mul_nonneg (slope_nonneg p b x) (dist_nonneg (x := x) (y := y)))]

theorem quadratic (h : Step p q b x y g ρ u) :
    ‖field p (q + u • b) y - field p q x - linear p q b x u (y-x)‖ ≤
      1024 * (g * slope p q x) * ρ^2 := by
  rw [affine,linear,show field p q y + u • field p b y - field p q x -
        (fderiv ℝ (field p q) x (y-x) + u • field p b x) =
      (field p q y - field p q x - fderiv ℝ (field p q) x (y-x)) +
        u • (field p b y - field p b x) by rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have sp := slope_nonneg p q x
  have gp := h.gap
  have rp := h.nonneg
  have short : dist x y / g ≤ ρ := (div_le_iff₀ gp).mpr h.motion
  have drift : |u| * (260 * slope p b x * dist x y) ≤ 260 * (ρ * slope p q x) * (ρ*g) := by
    rw [show |u| * (260 * slope p b x * dist x y) = 260 * (|u| * slope p b x) * dist x y by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.transfer (by norm_num)) h.motion
      dist_nonneg (by positivity)
  have bend : slope p q x * dist x y * (512 * (dist x y / g)) ≤
      slope p q x * (ρ*g) * (512*ρ) := by gcongr; exact h.motion
  linarith only [(field_remainder h.gap h.low h.close).trans bend,
    (mul_le_mul_of_nonneg_left (change h) (abs_nonneg u)).trans drift,
    show 0 ≤ g*slope p q x*ρ^2 by positivity]

theorem neighbor [NeZero n] (h : Step p q b x y (gap p x) ρ u) :
    scale p (q + u • b) y ≤ 24 * (gap p x * slope p q x) := by
  have gp := h.gap
  have sp := slope_nonneg p q x
  have gap_y : gap p y ≤ 2 * gap p x := by
    obtain ⟨k,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => dist x (p k)
    have e : gap p x = dist x (p k) := eq
    exact (nearest p y k).trans (by linarith [h.close,dist_triangle y x (p k),dist_comm x y])
  rw [scale_eq]
  refine (mul_le_mul gap_y h.moving (slope_nonneg ..) (by positivity)).trans_eq ?_
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedImpulse
