import Max.Hypotheses.PolyMax.Balance.Control.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Two heights of the five-site configuration

Divide the site distances by the common radius to the two negative
sites. Their normalized squares are affine in the parameter
`scale z = 1 / (1 + z²)`. A strict tangent inequality for the inverse
power gives a test for simplicity and will also exclude any third height.
-/

namespace Max.Hypotheses.PolyMax.Balance.Control

open Electrostatics

set_option autoImplicit false
noncomputable section

def a (z : ℝ) := √(1 + z ^ 2)
def c (z : ℝ) := √(16 + z ^ 2)

theorem ap (z : ℝ) : 0 < a z := by unfold a; positivity
theorem cp (z : ℝ) : 0 < c z := by unfold c; positivity
theorem a_sq (z : ℝ) : a z ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
theorem c_sq (z : ℝ) : c z ^ 2 = 16 + z ^ 2 := Real.sq_sqrt (by positivity)

theorem vertical_radii (z : ℝ) :
    radius (axis z) 0 = a z ∧ radius (axis z) 1 = a z ∧
    radius (axis z) 2 = c z ∧ radius (axis z) 3 = c z ∧ radius (axis z) 4 = |z| := by
  have ha := ap z
  have hc := cp z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    apply (sq_eq_sq₀ (radius_nonneg _ _) (by positivity)).mp <;>
    simp only [radius_sq, a_sq, c_sq, site₄, sq_abs] <;>
    norm_num [sites, axis, Matrix.cons_val_two, Matrix.cons_val_three]

def u (z : ℝ) := a z / |z|
def v (z : ℝ) := a z / c z
def profile (z : ℝ) : ℝ := u z ^ 3 + 2 * v z ^ 3
def scale (z : ℝ) := 1 / (1 + z ^ 2)
def slope (z : ℝ) := u z ^ 5 - 30 * v z ^ 5

theorem up {z : ℝ} (hz : z ≠ 0) : 0 < u z := div_pos (ap _) (abs_pos.mpr hz)
theorem vp (z : ℝ) : 0 < v z := div_pos (ap _) (cp _)

theorem total_profile {z : ℝ} (hz : z ≠ 0) :
    total (axis z) = 1 / (a z) ^ 3 * (profile z - 2) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := vertical_radii z
  rw [total_eq, h₀, h₁, h₂, h₃, h₄, profile, u, v]
  have := ap z
  have := abs_pos.mpr hz
  have := cp z
  field_simp
  ring

theorem vertical_root {z : ℝ} (hz : z ≠ 0) (h : profile z = 2) :
    Exceptional sites charges (axis z) := by
  have total_z : total (axis z) = 0 := by rw [total_profile hz, h, sub_self, mul_zero]
  refine ⟨⟨?_, ?_⟩, total_z⟩
  · intro i hi
    have eq := congrArg (fun x : Space => x 2) hi
    have hs : sites i 2 = 0 := by fin_cases i <;> rfl
    exact hz (eq.trans hs)
  · obtain ⟨l, m, n⟩ := components (axis z)
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := vertical_radii z
    ext i
    fin_cases i <;> simp [l, m, n, total_z, h₀, h₁, h₂, h₃]

theorem profile_of_total {z : ℝ} (hz : z ≠ 0) (h : total (axis z) = 0) :
    profile z = 2 := by
  have := ap z
  rw [total_profile hz, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero] at h
  exact h

theorem profile_neg (z : ℝ) : profile (-z) = profile z := by
  simp [profile, u, v, a, c]

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ne : x ≠ y) :
    0 < 2 * (y ^ 3 - x ^ 3) + 3 * x ^ 5 * (1 / y ^ 2 - 1 / x ^ 2) := by
  apply pos_of_mul_pos_right _ (sq_nonneg y)
  have h : y ^ 2 * (2 * (y ^ 3 - x ^ 3) + 3 * x ^ 5 * (1 / y ^ 2 - 1 / x ^ 2)) =
      (x - y) ^ 2 * (3 * x ^ 3 + 6 * x ^ 2 * y + 4 * x * y ^ 2 + 2 * y ^ 3) := by
    field_simp
    ring
  rw [h]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by positivity)

private theorem su {z : ℝ} (h : z ≠ 0) : 1 / u z ^ 2 = 1 - scale z := by
  rw [u, div_pow, a_sq, sq_abs, scale]
  field_simp
  ring

private theorem sv (z : ℝ) : 1 / v z ^ 2 = 1 + 15 * scale z := by
  rw [v, div_pow, a_sq, c_sq, scale]
  field_simp
  ring

theorem scale_eq_iff (z w : ℝ) : scale z = scale w ↔ z = w ∨ z = -w := by
  rw [scale, scale, one_div, one_div, inv_inj, add_right_inj, sq_eq_sq_iff_eq_or_eq_neg]

theorem scale_lt {z w : ℝ} (hz : 0 < z) (lt : z < w) : scale w < scale z :=
  one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (pow_lt_pow_left₀ lt hz.le (by decide)) 1)

theorem support {z w : ℝ} (hz : z ≠ 0) (hw : w ≠ 0) (ne : scale z ≠ scale w) :
    3 * slope z * (scale w - scale z) < 2 * (profile w - profile z) := by
  have ux : u z ≠ u w := fun eq =>
    ne (by rw [← sub_right_inj (a := (1 : ℝ)), ← su hz, eq, su hw])
  have vx : v z ≠ v w := by
    intro eq
    have h := sv z
    rw [eq, sv w] at h
    exact ne (by linarith)
  have h₁ := tangent (up hz) (up hw) ux
  have h₂ := tangent (vp z) (vp w) vx
  rw [su hz, su hw] at h₁
  rw [sv z, sv w] at h₂
  unfold profile slope
  linarith

theorem profile_two : profile 2 < 2 := by
  have h₁ : u 2 ^ 2 = 5 / 4 := by rw [u, div_pow, a_sq, sq_abs]; norm_num
  have h₂ : v 2 = 1 / 2 := by
    rw [← sq_eq_sq₀ (vp _).le (by norm_num), v, div_pow, a_sq, c_sq]
    norm_num
  have small : u 2 < 6 / 5 := (sq_lt_sq₀ (up (by norm_num)).le (by norm_num)).mp
    (by rw [h₁]; norm_num)
  rw [profile, h₂, pow_succ, h₁]
  linarith

theorem slope_ne {z : ℝ} (hz : z ≠ 0) (root : profile z = 2) : slope z ≠ 0 := by
  have ne : scale z ≠ scale 2 := by
    rw [Ne, scale_eq_iff]
    rintro (rfl | rfl)
    · exact profile_two.ne root
    rw [profile_neg] at root
    exact profile_two.ne root
  intro e
  have h := support hz (by norm_num) ne
  rw [e, root] at h
  linarith [profile_two]

def fifth (x : Space) := ∑ i, charges i / radius x i ^ 5

theorem fifth_ne {z : ℝ} (hz : z ≠ 0) (h : total (axis z) = 0) : fifth (axis z) ≠ 0 := by
  have ha := ap z
  have hc := cp z
  have hn := abs_pos.mpr hz
  have eq : fifth (axis z) * a z ^ 5 = scale z * slope z := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := vertical_radii z
    have root := profile_of_total hz h
    have id : u z ^ 5 * (1 / u z ^ 2) + 2 * v z ^ 5 * (1 / v z ^ 2) = 2 := by
      have := up hz
      have := vp z
      refine Eq.trans ?_ root
      rw [profile]
      field_simp
    rw [su hz, sv] at id
    rw [fifth, Fin.sum_univ_five, h₀, h₁, h₂, h₃, h₄, charge₄]
    norm_num [charges, Matrix.cons_val_two, Matrix.cons_val_three]
    unfold slope
    have pairing : u z ^ 5 + 2 * v z ^ 5 - 2 = scale z * (u z ^ 5 - 30 * v z ^ 5) := by
      linarith
    rw [← pairing, u, v]
    field_simp
    ring
  intro bad
  rw [bad, zero_mul] at eq
  exact (mul_ne_zero (show scale z ≠ 0 by unfold scale; positivity)
    (slope_ne hz (profile_of_total hz h))) eq.symm

end
end Max.Hypotheses.PolyMax.Balance.Control
