import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusGeneric

/-! # A quadratic restricted distance at a chosen pivot

The observations other than the pivot invert into one plane. On
inverting a line in that plane and using its reciprocal parameter,
every squared distance has the same denominator. Its numerator,
normalized by the value at the pivot, is another squared distance
to the corresponding inverted site. The zero inverted site encodes
the constant profile.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPolar

open HeightApolloniusForm HeightApolloniusProfiles
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {A : Form} {x y u p q v : Space} {t : ℝ} {S : Set Space}

def axis (x u v : Space) (t : ℝ) := x + t • inv (v+t • u)

def Flat (A : Form) (x u : Space) := ⟪normal A x,u⟫ = -A.1

theorem restrict (hx : value A x = 0) (hu : Flat A x u) (orth : ⟪normal A x,v⟫ = 0)
    (ne : v+t • u ≠ 0) : value A (axis x u v t) = 0 := by
  have nz := norm_ne_zero_iff.mpr ne
  unfold Flat at hu
  rw [axis,shift,hx,inv_eq,smul_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,inner_add_right,orth,real_inner_smul_right,hu]
  field_simp
  ring

theorem formula (xp : x ≠ p) (ne : v ≠ 0) (t : ℝ) :
    ‖v‖^2 * dist (x+t • inv v) p^2 = dist x p^2 * ‖v-t • inv (p-x)‖^2 := by
  have np := norm_ne_zero_iff.mpr (sub_ne_zero.mpr xp.symm)
  have nv := norm_ne_zero_iff.mpr ne
  rw [dist_comm _ p,dist_eq_norm,← sub_sub,dist_comm,dist_eq_norm,
    inv_eq,inv_eq,smul_smul,smul_smul,norm_sub_sq_real (p-x),norm_sub_sq_real v,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm v (p-x)]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

theorem quadratic (xp : x ≠ p) (ne : v+t • u ≠ 0) :
    ‖v+t • u‖^2 * dist (axis x u v t) p^2 =
      dist x p^2 * ‖v+t • (u-inv (p-x))‖^2 := by
  rw [axis,formula xp ne,smul_sub,← add_sub_assoc]

theorem leading (xp : x ≠ p) (yx : y ≠ x) :
    ‖inv (y-x)-inv (p-x)‖^2 = ‖inv (y-x)‖^2 * (dist y p / dist x p)^2 := by
  have nz : inv (y-x) ≠ 0 := mt (inv_zero _).mp (sub_ne_zero.mpr yx)
  have pos := dist_ne_zero.mpr xp
  have h := formula xp nz 1
  rw [involutive,one_smul,add_sub_cancel,one_smul] at h
  rw [div_pow,← mul_div_assoc,h]
  field_simp

theorem image_ne (yp : y ≠ p) :
    inv (y-x) ≠ inv (p-x) := by
  intro e
  apply yp
  have h := congrArg inv e
  rwa [involutive,involutive,sub_left_inj] at h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPolar
