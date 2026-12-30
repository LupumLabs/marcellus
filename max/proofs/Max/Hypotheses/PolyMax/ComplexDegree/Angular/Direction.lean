import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Ptolemy

/-! # Three real coordinates for one edge -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

/-- The numerator of a direction after inversion at a. -/
def axis (x a b : Space) :=
  (dist a b)^2 • (x - a) - (dist x a)^2 • (b - a)

def length (x a b : Space) := dist a b * dist x a * dist x b

def direction (x a b : Space) := (length x a b)⁻¹ • axis x a b

variable {x y a b : Space}

theorem length_pos (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) : 0 < length x a b :=
  mul_pos (mul_pos (dist_pos.mpr ab) (dist_pos.mpr xa)) (dist_pos.mpr xb)

private theorem inner_distances (x y a : Space) :
    ⟪x-a,y-a⟫ = (dist x a^2 + dist y a^2 - dist x y^2)/2 := by
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have h := norm_sub_sq_real (x-a) (y-a)
  rw [sub_sub_sub_cancel_right] at h
  linarith

private theorem axis_inner (x y a b : Space) :
    ⟪axis x a b,axis y a b⟫ = dist a b^2 *
      ((dist x a * dist y b)^2 + (dist x b * dist y a)^2 - (dist x y * dist a b)^2)/2 := by
  rw [axis,axis,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [real_inner_smul_left,real_inner_smul_right,
    inner_distances,dist_comm b a,dist_comm b y,dist_self]
  ring

theorem direction_inner (ab : a ≠ b) (x y : Space) :
    ⟪direction x a b,direction y a b⟫ = cosine x y a b := by
  rw [direction,direction,real_inner_smul_left,real_inner_smul_right,axis_inner,cosine_eq]
  have ne := dist_ne_zero.mpr ab
  simp only [length,div_eq_mul_inv,mul_inv]
  field_simp

theorem unit (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    ‖direction x a b‖ = 1 := by
  have eq := direction_inner ab x x
  rw [real_inner_self_eq_norm_sq,cosine_self xa xb] at eq
  nlinarith [norm_nonneg (direction x a b)]

theorem spread (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    ∑ j, (direction x a b j - direction y a b j)^2 = 2 - 2 * cosine x y a b := by
  have eq := norm_sub_sq_real (direction x a b) (direction y a b)
  rw [unit ab xa xb,unit ab ya yb,direction_inner ab,
    EuclideanSpace.norm_sq_eq] at eq
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs] at eq
  linarith

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
