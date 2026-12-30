import Max.Hypotheses.PolyMax.Annulus.Distance.Quadric

/-! # Comparison of affine and projective scales

One relatively small bilinear squared distance bounds the last
graph coordinate at the scale of the affine coordinates. -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

/-- A positive affine scale, also controlling the graph lift at contact. -/
def scale (x : Fin 3 → ℂ) := max 1 ‖x‖

theorem scale_one (x : Fin 3 → ℂ) : 1 ≤ scale x := le_max_left ..

theorem scale_pos (x : Fin 3 → ℂ) : 0 < scale x := lt_of_lt_of_le zero_lt_one (scale_one x)

theorem scale_norm (x : Fin 3 → ℂ) : ‖x‖ ≤ scale x := le_max_right ..

theorem quad_difference (u v : Fin 3 → ℂ) :
    ‖(∑ k, u k ^ 2) - ∑ k, v k ^ 2‖ ≤ 3 * ((‖u‖ + ‖v‖) * ‖u - v‖) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le univ (n := fun _ => (‖u‖ + ‖v‖) * ‖u - v‖) ?_).trans_eq ?_
  · intro k _
    rw [sq_sub_sq, norm_mul]
    exact mul_le_mul ((norm_add_le _ _).trans
      (add_le_add (norm_le_pi_norm u k) (norm_le_pi_norm v k)))
      (norm_le_pi_norm (u-v) k) (norm_nonneg _) (by positivity)
  simp

theorem square_change (x : Fin 3 → ℂ) (a : Space) (hM : 2 ≤ M) (ha : ‖a‖ ≤ M) :
    ‖square x a - (lift x).2.2‖ ≤ 6 * M ^ 2 * scale x := by
  have mp : 0 < M := by linarith
  have hc := (coords_le a).trans ha
  have hu := scale_one x
  calc
    _ ≤ 3 * ((‖x - coords a‖ + ‖x‖) * ‖x - coords a - x‖) := quad_difference _ _
    _ ≤ 3 * ((scale x + M + scale x) * M) := by
      rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (add_le_add ((norm_sub_le _ _).trans (add_le_add (scale_norm x) hc))
          (scale_norm x)) hc (norm_nonneg _) (by linarith)) (by norm_num)
    _ ≤ 3 * ((2 * M * scale x) * M) := by
      gcongr
      nlinarith
    _ = _ := by ring

/-- Under one relative near-contact, every squared distance and the
entire lifted point are bounded at the affine scale. -/
theorem contact_scale {x : Fin 3 → ℂ} {a b : Space} (hM : 2 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (small : 2 * ‖square x a‖ ≤ ‖square x b‖) :
    ‖lift x‖ ≤ M ^ 10 * scale x ∧
    ∀ d : Space, ‖d‖ ≤ M → ‖square x d‖ ≤ M ^ 10 * scale x := by
  have mp : 0 < M := by linarith
  have step (d : Space) (hd : ‖d‖ ≤ M) :
      |‖square x d‖ - ‖(lift x).2.2‖| ≤ 6 * M^2 * scale x :=
    (abs_norm_sub_norm_le ..).trans (square_change x d hM hd)
  have q : ‖(lift x).2.2‖ ≤ 18 * M ^ 2 * scale x := by
    linarith [(abs_le.mp (step a ha)).1, (abs_le.mp (step b hb)).2]
  have u := scale_one x
  have budget : 24 * M^2 * scale x ≤ M^10 * scale x := by
    rw [show (10:ℕ) = 8 + 2 by decide, pow_add]
    have pow : (2:ℝ)^8 ≤ M^8 := by gcongr
    gcongr
    linarith
  refine ⟨?_, fun d hd => ?_⟩
  · rw [Prod.norm_def, Prod.norm_def]
    change max ‖(1:ℂ)‖ (max ‖x‖ ‖(lift x).2.2‖) ≤ _
    rw [norm_one]
    have su : scale x ≤ 24 * M^2 * scale x := le_mul_of_one_le_left (by linarith) (by nlinarith)
    exact (max_le (u.trans su) (max_le ((scale_norm x).trans su)
      (q.trans (by nlinarith [mul_nonneg (sq_nonneg M) (scale_pos x).le])))).trans budget
  linarith [(abs_le.mp (step d hd)).2, mul_nonneg (sq_nonneg M) (scale_pos x).le]

end
end Max.Hypotheses.PolyMax.Annulus.Distance
