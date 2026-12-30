import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPower

/-! # A source on either side of a clear spherical annulus

The squared radius varies on a chord through a single linear form.
Using the larger of the sphere radius and the source offset gives
one weight D / max(R,D)^5 for both parts of the annulus.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRadii

open Metric RayPruneSectionPower
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {c p x y : Space} {R : ℝ}

def Split (c : Space) (R : ℝ) (p : Space) :=
  2 * dist c p ≤ R ∨ 2*R ≤ dist c p

def scale (c : Space) (R : ℝ) (p : Space) := max R (dist c p)

def rate (c : Space) (R : ℝ) (p : Space) := dist c p / scale c R p ^ 5

theorem positive (rp : 0 < R) (c p : Space) : 0 < scale c R p :=
  rp.trans_le (le_max_left ..)

theorem nn (rp : 0 < R) (c p : Space) : 0 ≤ rate c R p :=
  div_nonneg dist_nonneg (pow_nonneg (positive rp _ _).le _)

theorem near (h : 2 * dist c p ≤ R) : scale c R p = R :=
  max_eq_left (by linarith only [h,dist_nonneg (x := c) (y := p)])

theorem far (rp : 0 < R) (h : 2*R ≤ dist c p) : scale c R p = dist c p :=
  max_eq_right (by linarith only [rp,h])

theorem radii (rp : 0 < R) (split : Split c R p) (on : x ∈ sphere c R) :
    scale c R p / 2 ≤ dist x p ∧ dist x p ≤ 2 * scale c R p := by
  have eq := mem_sphere.mp on
  rcases split with close | wide
  · rw [near close]
    constructor <;> linarith only
      [rp,close,eq,dist_triangle x c p,dist_triangle x p c,dist_comm p c]
  rw [far rp wide]
  constructor <;> linarith only [rp,wide,eq,dist_triangle x c p,dist_triangle c x p,dist_comm c x]

theorem off (rp : 0 < R) (split : Split c R p) (on : x ∈ sphere c R) :
    x ≠ p := dist_pos.mp ((half_pos (positive rp _ _)).trans_le (radii rp split on).1)

theorem chord (hx : x ∈ sphere c R) (hy : y ∈ sphere c R) (p : Space) :
    dist x p ^ 2 - dist y p ^ 2 = 2 * ⟪p-c,y-x⟫ := by
  have e (z : Space) (h : z ∈ sphere c R) :
      dist z p ^ 2 = R^2 - 2*⟪p-c,z-c⟫ + ‖p-c‖^2 := by
    rw [dist_eq_norm,← sub_sub_sub_cancel_right z p c,norm_sub_sq_real,real_inner_comm,
      ← dist_eq_norm z c,mem_sphere.mp h]
  rw [e x hx,e y hy,inner_sub_right,inner_sub_right,inner_sub_right]
  ring

theorem variation (rp : 0 < R) (split : Split c R p)
    (hx : x ∈ sphere c R) (hy : y ∈ sphere c R) :
    |dist y p - dist x p| ≤ 2 * dist c p * ‖y-x‖ / scale c R p := by
  have low := root (half_pos (positive rp c p)) (radii rp split hx).1 (radii rp split hy).1
    (chord hx hy p)
  have inn := abs_real_inner_le_norm (p-c) (y-x)
  rw [← dist_eq_norm p c,dist_comm p c] at inn
  exact low.trans ((div_le_div_of_nonneg_right inn (half_pos (positive rp c p)).le).trans_eq
    (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRadii
