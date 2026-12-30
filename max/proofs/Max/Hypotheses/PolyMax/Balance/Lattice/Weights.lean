import Max.Hypotheses.PolyMax.Balance.Lattice.Sites

/-! # The actual distances and signed weights on the bisector -/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {s : ℝ}

theorem dist_near (s : ℝ) (z : ℝ × ℝ) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    dist (point s z) (background i) = √3 * near s z := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by positivity) (near_pos _ _).le)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),near,Real.sq_sqrt (by positivity)]
  rcases hi with rfl | rfl <;>
    norm_num [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,point,background] <;> ring

theorem dist_far (s : ℝ) (z : ℝ × ℝ) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    dist (point s z) (background i) = 2 * √3 * far s z := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by positivity) (far_pos _ _).le)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),far,Real.sq_sqrt (by positivity)]
  rcases hi with rfl | rfl <;>
    norm_num [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,point,background,mul_pow] <;>
    ring

theorem dist_row (hs : 0 < s) (z : ℝ × ℝ) (j : ℕ) :
    dist (point s z) (point s (j,0)) = s * radius z j := by
  apply (sq_eq_sq₀ dist_nonneg (by unfold radius; positivity)).mp
  rw [mul_pow,radius,Real.sq_sqrt (by positivity)]
  simp [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,point]
  ring

def a (s : ℝ) (u z : ℝ × ℝ) := u.1 / near s z ^ 3

def b (s : ℝ) (u z : ℝ × ℝ) := amplitude s u / (2 * far s z ^ 3)

theorem near_weight (m : ℕ) (s : ℝ) (u z : ℝ × ℝ) {i : Fin 4}
    (hi : i = 0 ∨ i = 1) :
    weight (sites m s) (charges m s u) (point s z) (.inl i) = -a s u z := by
  have val : charges m s u (.inl i) = -(3 * √3 * u.1) := by rcases hi with rfl|rfl <;> rfl
  rw [weight,val,show sites m s (.inl i) = background i from rfl,dist_near s z hi,
    a,mul_pow,show (√3)^3 = 3*√3 by rw [pow_succ,Real.sq_sqrt (by norm_num)]]
  have d := near_pos s z
  field_simp

theorem far_weight (m : ℕ) (s : ℝ) (u z : ℝ × ℝ) {i : Fin 4}
    (hi : i = 2 ∨ i = 3) :
    weight (sites m s) (charges m s u) (point s z) (.inl i) = b s u z := by
  have val : charges m s u (.inl i) = 12 * √3 * amplitude s u := by rcases hi with rfl|rfl <;> rfl
  rw [weight,val,show sites m s (.inl i) = background i from rfl,dist_far s z hi,
    b,mul_pow,mul_pow,show (√3)^3 = 3*√3 by rw [pow_succ,Real.sq_sqrt (by norm_num)]]
  have d := far_pos s z
  field_simp
  ring

theorem row_weight {m : ℕ} (hs : 0 < s) (u z : ℝ × ℝ) (i : Fin m) :
    weight (sites m s) (charges m s u) (point s z) (.inr i) = wt z i := by
  change (2/31)*s^3 / dist (point s z) (point s (i,0)) ^ 3 = _
  rw [dist_row hs,mul_pow,mul_comm (2/31 : ℝ),mul_div_mul_left _ _ (pow_ne_zero 3 hs.ne')]
  rfl

end
end Max.Hypotheses.PolyMax.Balance.Lattice
