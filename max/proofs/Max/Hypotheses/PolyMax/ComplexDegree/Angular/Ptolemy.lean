import Max.Hypotheses.PolyMax.ComplexDegree.Physical
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! # The cosine from the three opposite-side products -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open EuclideanGeometry

private def law (A B C : ℝ) := (A^2 + B^2 - C^2) / (2*A*B)

/-- For fixed sites a and b this is the angular cosine after inversion
at a, based at the image of b. It is symmetric in both pairs. -/
def cosine (x y a b : Space) :=
  law (dist x a * dist y b) (dist x b * dist y a) (dist x y * dist a b)

theorem cosine_eq (x y a b : Space) :
    cosine x y a b = ((dist x a * dist y b)^2 + (dist x b * dist y a)^2 -
      (dist x y * dist a b)^2) / (2 * (dist x a * dist y b) * (dist x b * dist y a)) := rfl

private theorem law_bounds {A B C : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C)
    (i : A ≤ B+C) (j : B ≤ A+C) (k : C ≤ A+B) : |law A B C| ≤ 1 := by
  rcases a.eq_or_lt with h|ha
  · simp [law,← h]
  rcases b.eq_or_lt with h|hb
  · simp [law,← h]
  rw [law,abs_le,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · nlinarith [sq_le_sq₀ c (by positivity : 0 ≤ A+B) |>.mpr k]
  · have t : |A-B| ≤ C := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [sq_le_sq.mpr (t.trans (le_abs_self _))]

theorem cosine_bounds (x y a b : Space) : |cosine x y a b| ≤ 1 := by
  unfold cosine
  apply law_bounds (by positivity) (by positivity) (by positivity)
  · simpa only [dist_comm b a,dist_comm b y,dist_comm a y,mul_comm,add_comm]
      using mul_dist_le_mul_dist_add_mul_dist x b a y
  · simpa only [dist_comm a y,dist_comm b y,mul_comm,add_comm]
      using mul_dist_le_mul_dist_add_mul_dist x a b y
  · simpa only [dist_comm a y,mul_comm,add_comm]
      using mul_dist_le_mul_dist_add_mul_dist x a y b

theorem cosine_self {x a b : Space} (ha : x ≠ a) (hb : x ≠ b) :
    cosine x x a b = 1 := by
  have pa := dist_pos.mpr ha
  have pb := dist_pos.mpr hb
  rw [cosine,law,dist_self,zero_mul]
  field_simp
  ring

/-- The discarded square is the change in the ratio of the two distances. -/
theorem loss_le {x y a b : Space} (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    {δ : ℝ} (small : (dist x y * dist a b)^2 ≤
      δ * (4 * (dist x a * dist y b) * (dist x b * dist y a))) :
    1 - δ ≤ (1 + cosine x y a b) / 2 := by
  have pa := dist_pos.mpr xa
  have pb := dist_pos.mpr xb
  have qa := dist_pos.mpr ya
  have qb := dist_pos.mpr yb
  rw [cosine,law,le_div_iff₀ (by norm_num),← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (dist x a * dist y b - dist x b * dist y a)]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
