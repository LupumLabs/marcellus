import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRay

/-! # Polynomial columns for physical sources and dipoles

Each derivative is taken in the original Cartesian site coordinates.
The bipolar polynomial expressions are obtained afterwards. All omitted
column factors are strictly positive and independent of the test weights.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeJet

open Jet Dipole ModeCanonical ModeRay

set_option autoImplicit false
noncomputable section

/-- The unscaled column at a single observation. -/
def piece (t : ℝ) (z : V) : Jet.One := (t • z,outer z)

/-- The unscaled derivative column at a single observation. -/
def slope (t D : ℝ) (z w : V) : Jet.One :=
  (t • (D • w - (3 * dot z w) • z),D • cross z w - (5 * dot z w) • outer z)

/-- Polynomial paired monopole of degree at most seven in the input coordinates. -/
def mono (u : Ray) : Two := (piece u.t u.left,u.t ^ 3 • piece 1 u.right)

/-- Polynomial paired dipole in direction w. -/
def dip (u : Ray) (w : V) : Two :=
  (slope u.t u.D u.left w,u.t ^ 4 • slope 1 u.D u.right w)

theorem scale_dot (c : ℝ) (z w : V) : dot (c • z) w = c * dot z w := by
  simp [dot]
  ring

theorem scale_cross (c : ℝ) (z w : V) : cross (c • z) w = c • cross z w := by
  ext <;> simp [cross] <;> ring

variable {t r : ℝ} {z : V} {u : Ray}

theorem point_atom (ht : 0 < t) (hr : 0 < r)
    (h : radius ((t / r ^ 2) • z) = t / r) :
    atom ((t / r ^ 2) • z) = (r / t ^ 3) • piece t z := by
  simp only [atom,piece,h,outer_smul,Prod.smul_mk,smul_smul]
  congr 2 <;> field_simp

theorem point_dip (ht : 0 < t) (hr : 0 < r)
    (h : radius ((t / r ^ 2) • z) = t / r) (w : V) :
    tangent ((t / r ^ 2) • z) w = (r / t ^ 4) • slope t (r ^ 2) z w := by
  simp only [tangent,slope,h,scale_dot,scale_cross,outer_smul,Prod.smul_mk,smul_sub,smul_smul]
  congr 3 <;> field_simp

theorem source_eq (h : u.Valid) :
    source 0 e u.point = (√u.D / u.t ^ 3) • mono u := by
  have hr := Real.sqrt_pos.mpr h.finite
  have a := point_atom (z := u.left) h.pos hr (by rw [Real.sq_sqrt h.finite.le]; exact h.radii.1)
  have b := point_atom (z := u.right) one_pos hr (by
    rw [Real.sq_sqrt h.finite.le, ← h.right_eq]; exact h.radii.2)
  rw [Real.sq_sqrt h.finite.le] at a b
  have ht := h.pos
  rw [source,sub_zero,h.right_eq,Ray.point,a,b]
  simp only [mono,Prod.smul_mk,smul_smul,one_pow,div_one,
    div_mul_cancel₀ _ (pow_pos ht 3).ne']

theorem dipole_eq (h : u.Valid) (w : V) :
    dipole 0 e u.point w = (√u.D / u.t ^ 4) • dip u w := by
  have hr := Real.sqrt_pos.mpr h.finite
  have a := point_dip (z := u.left) h.pos hr
    (by rw [Real.sq_sqrt h.finite.le]; exact h.radii.1) w
  have b := point_dip (z := u.right) one_pos hr
    (by rw [Real.sq_sqrt h.finite.le, ← h.right_eq]; exact h.radii.2) w
  rw [Real.sq_sqrt h.finite.le] at a b
  have ht := h.pos
  rw [dipole,sub_zero,h.right_eq,Ray.point,a,b]
  simp only [dip,Prod.smul_mk,smul_smul,one_pow,div_one,
    div_mul_cancel₀ _ (pow_pos ht 4).ne']

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeJet
