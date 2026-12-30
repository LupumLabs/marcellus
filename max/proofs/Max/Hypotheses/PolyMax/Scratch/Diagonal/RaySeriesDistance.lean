import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeries

/-! # A distance-difference estimate at two nearby sources

In the variation of dist(anchor,source) minus dist(point,source),
one gains both the observation radius and the source separation.
This endpoint inequality requires no clearance on the segment joining
the two sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDistance

set_option autoImplicit false
noncomputable section

theorem compare (a p q : Space) : |dist a p - dist a q| ≤ dist p q := by
  rw [dist_comm a p,dist_comm a q]
  exact abs_dist_sub_le ..

theorem square (a x p q : Space) :
    |(dist a p^2 - dist x p^2) - (dist a q^2 - dist x q^2)| ≤
      2 * dist x a * dist p q := by
  have eq : (dist a p^2 - dist x p^2) - (dist a q^2 - dist x q^2) =
      2 * inner ℝ (x-a) (p-q) := by
    simp only [dist_eq_norm,norm_sub_sq_real,inner_sub_left,inner_sub_right]
    ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),dist_eq_norm,dist_eq_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num)

theorem offset (a x p q : Space) :
    |(dist a p - dist x p) - (dist a q - dist x q)| * dist x p ≤
      4 * dist x a * dist p q := by
  have sum : |(dist a q + dist x q) - (dist a p + dist x p)| ≤ 2 * dist p q := by
    rw [add_sub_add_comm]
    apply (abs_add_le ..).trans
    rw [abs_sub_comm (dist a q),abs_sub_comm (dist x q)]
    exact (add_le_add (compare a p q) (compare x p q)).trans_eq (two_mul _).symm
  have eq : ((dist a p - dist x p) - (dist a q - dist x q)) * (dist a p + dist x p) =
      (dist a p^2 - dist x p^2) - (dist a q^2 - dist x q^2) +
      (dist a q - dist x q) * ((dist a q + dist x q) - (dist a p + dist x p)) := by ring
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (show 0 ≤ dist a p from dist_nonneg)) (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ dist a p + dist x p by positivity),← abs_mul,eq]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have small : |dist a q - dist x q| ≤ dist x a := by
    rw [abs_sub_comm]
    exact abs_dist_sub_le ..
  exact (add_le_add (square a x p q)
    (mul_le_mul small sum (abs_nonneg _) dist_nonneg)).trans_eq (by ring)

theorem divide {u v a b r : ℝ} (ap : 0 < a) (bp : 0 < b) (lo : r ≤ a) :
    |u/a - v/b| * r ≤ |u-v| + |v/b| * |a-b| := by
  refine (mul_le_mul_of_nonneg_left lo (abs_nonneg _)).trans ?_
  have eq : (u/a-v/b)*a = (u-v) - (v/b)*(a-b) := by field_simp; ring
  rw [← abs_of_pos ap,← abs_mul]
  simpa only [abs_of_pos ap,eq,abs_mul] using (abs_sub (u-v) ((v/b)*(a-b)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesDistance
