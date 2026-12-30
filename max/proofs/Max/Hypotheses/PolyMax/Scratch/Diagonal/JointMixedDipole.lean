import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLinear

/-! # Cancellation in the force of a dipole also controls its derivative

Write a unit-source field as r²u, where r is the reciprocal distance
and u is a unit vector. The Jacobian is r³(I−3uuᵀ). Compare two
such expressions before taking absolute values of the charges.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDipole

open Electrostatics SignSpread EventModel

set_option autoImplicit false
noncomputable section

variable {r s g : ℝ} {u v : Space}

def shape (u : Space) (i j : Axis) : ℝ := (if i = j then 1 else 0) - 3*u i*u j

theorem radial (rp : 0 < r) (sp : 0 < s) (a : g*r ≤ 1) (b : g*s ≤ 1) :
    g*|r^3-s^3| ≤ 2*|r^2-s^2| := by
  have part : g*(r^2+r*s+s^2) ≤ 2*(r+s) := by
    nlinarith only [mul_le_mul_of_nonneg_right a rp.le,mul_le_mul_of_nonneg_right a sp.le,
      mul_le_mul_of_nonneg_right b sp.le,rp]
  rw [show r^3-s^3 = (r-s)*(r^2+r*s+s^2) by ring,
    show r^2-s^2 = (r-s)*(r+s) by ring,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < r^2+r*s+s^2),abs_of_pos (by positivity : 0 < r+s)]
  linear_combination |r-s| * part

theorem coord (x : Space) (i : Axis) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem value (h : ‖u‖ = 1) (i j : Axis) : |shape u i j| ≤ 4 := by
  unfold shape
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have ind : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by split <;> norm_num
  have b := (coord u i).trans_eq h
  have c := (coord u j).trans_eq h
  nlinarith only [ind,mul_le_mul b c (abs_nonneg _) (by norm_num)]

theorem size (a : ‖u‖ = 1) (b : ‖v‖ = 1) (r s : ℝ) :
    |r^2-s^2| ≤ ‖r^2 • u - s^2 • v‖ := by
  have h := abs_norm_sub_norm_le (r^2 • u) (s^2 • v)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg r),abs_of_nonneg (sq_nonneg s),a,b,mul_one,mul_one] at h
  exact h

theorem turn (a : ‖u‖ = 1) (b : ‖v‖ = 1) (r s : ℝ) (i : Axis) :
    s^2 * |u i - v i| ≤ 2 * ‖r^2 • u - s^2 • v‖ := by
  conv_lhs => lhs; rw [← abs_of_nonneg (sq_nonneg s)]
  rw [← abs_mul]
  have id : s^2*(u i-v i) = (r^2 • u-s^2 • v) i - (r^2-s^2)*u i := by
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [id]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,two_mul]
  exact add_le_add (coord _ _) ((mul_le_of_le_one_right (abs_nonneg _) ((coord u i).trans_eq a)).trans
    (size a b r s))

theorem variation (a : ‖u‖ = 1) (b : ‖v‖ = 1) (r s : ℝ) (i j : Axis) :
    s^2 * |shape u i j - shape v i j| ≤ 12 * ‖r^2 • u - s^2 • v‖ := by
  have id : shape u i j - shape v i j =
      3*((v i-u i)*u j + v i*(v j-u j)) := by unfold shape; ring
  rw [id,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have le := abs_add_le ((v i-u i)*u j) (v i*(v j-u j))
  rw [abs_mul,abs_mul,abs_sub_comm (v i),abs_sub_comm (v j)] at le
  have bd := le.trans (add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) ((coord u j).trans_eq a))
    (mul_le_of_le_one_left (abs_nonneg _) ((coord v i).trans_eq b)))
  linear_combination 3*s^2*bd + 3*turn a b r s i + 3*turn a b r s j

theorem compare (a : ‖u‖ = 1) (b : ‖v‖ = 1) (gp : 0 < g) (rp : 0 < r) (sp : 0 < s)
    (hr : g*r ≤ 1) (hs : g*s ≤ 1) (i j : Axis) :
    g * |r^3*shape u i j - s^3*shape v i j| ≤ 20 * ‖r^2 • u - s^2 • v‖ := by
  have id : r^3*shape u i j - s^3*shape v i j =
      (r^3-s^3)*shape u i j + s^3*(shape u i j - shape v i j) := by ring
  rw [id]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) gp.le).trans
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos sp 3)]
  have diff := (radial rp sp hr hs).trans (mul_le_mul_of_nonneg_left (size a b r s) (by norm_num))
  have l := mul_le_mul diff (value a i j) (abs_nonneg _) (by positivity)
  have h := mul_le_mul hs (variation a b r s i j) (by positivity) (by norm_num)
  linear_combination l + h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDipole
