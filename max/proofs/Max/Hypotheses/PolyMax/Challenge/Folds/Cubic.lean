import Max.Hypotheses.PolyMax.Challenge.Folds.Dipole

/-! # A ratio cubic for coincident dipoles -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {X Y X' Y' e v w : Space}

private theorem project_sq (he : X - Y = e) :
    ⟪e,X⟫^2 - ⟪e,Y⟫^2 = ‖e‖^2 * (‖X‖^2 - ‖Y‖^2) := by
  rw [sq_sub_sq, ← inner_sub_right, he, real_inner_self_eq_norm_sq]
  subst e
  rw [inner_sub_left, inner_sub_left, real_inner_comm X Y, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

private theorem eliminate {R S K D G H a b : ℝ}
    (hs : S = K * R) (proj : a^2 - b^2 = D * (R^2 - S^2)) :
    (K^2)^2 * (3*D*(R^6*G^2-3*R^4*H^2)*K^2 - (3*R*H*a)^2) =
      3*D*(S^6*G^2-3*S^4*H^2) - (3*S*H*b)^2*K^2 := by
  subst S
  linear_combination -9 * R^2 * H^2 * K^4 * proj

private def cubic (e v w : Space) (u : ℝ) : Prop :=
  u^2 * (3 * ‖e‖^2 * ‖v‖^2 * u - ⟪e,v⟫^2) =
    3 * ‖e‖^2 * ‖w‖^2 - ⟪e,w⟫^2 * u

private theorem cubic_at (h : Match X Y v w) (he : X - Y = e) :
    cubic e v w ((‖Y‖ / ‖X‖)^2) := by
  unfold cubic
  rw [h.project_left he, h.project_right he, action_norm h.left v, action_norm h.right w,
    ← h.vector, ← h.scalar]
  exact eliminate (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h.left)).symm (project_sq he)

private theorem cs (e v : Space) : ⟪e,v⟫^2 ≤ ‖e‖^2 * ‖v‖^2 := by
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm e v) 2

private theorem ordered {s t : ℝ} (he : e ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : 0 < s) (a : cubic e v w s) (b : cubic e v w t) : t ≤ s := by
  by_contra! lt
  unfold cubic at a b
  have pos : 0 < 3 * ‖e‖^2 * ‖v‖^2 * s - ⟪e,v⟫^2 := by
    rcases le_total s 1 with le|le
    · have i : ⟪e,w⟫^2 * s ≤ ‖e‖^2 * ‖w‖^2 :=
        (mul_le_of_le_one_right (sq_nonneg _) le).trans (cs e w)
      have r : 0 < 3 * ‖e‖^2 * ‖w‖^2 - ⟪e,w⟫^2 * s := by
        linarith only [i, show 0 < ‖e‖^2 * ‖w‖^2 by positivity]
      rw [← a] at r
      exact pos_of_mul_pos_right r (sq_nonneg _)
    have i := mul_le_mul_of_nonneg_left le (show 0 ≤ ‖e‖^2 * ‖v‖^2 by positivity)
    linarith only [i,cs e v,show 0 < ‖e‖^2 * ‖v‖^2 by positivity]
  have inc : 3 * ‖e‖^2 * ‖v‖^2 * s - ⟪e,v⟫^2 < 3 * ‖e‖^2 * ‖v‖^2 * t - ⟪e,v⟫^2 :=
    by gcongr
  have strict := mul_lt_mul_of_pos_left inc (show 0 < s^2 by positivity)
  have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le lt.le 2) (pos.trans inc).le
  have neg := mul_le_mul_of_nonneg_left lt.le (sq_nonneg ⟪e,w⟫)
  exact (strict.trans_le hle).not_ge (by rw [a,b]; exact sub_le_sub_left neg _)

/-- The dipole centers are fixed, as are the two dipole vectors.
At every matching pole the ratio of distances to the centers is the same. -/
theorem Match.ratio (h : Match X Y v w) (h' : Match X' Y' v w)
    (he : X - Y = e) (he' : X' - Y' = e) (hne : e ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ‖Y‖ / ‖X‖ = ‖Y'‖ / ‖X'‖ := by
  have pos := div_pos (norm_pos_iff.mpr h.right) (norm_pos_iff.mpr h.left)
  have pos' := div_pos (norm_pos_iff.mpr h'.right) (norm_pos_iff.mpr h'.left)
  have a := cubic_at h he
  have b := cubic_at h' he'
  have eq := le_antisymm (ordered hne hv hw (sq_pos_of_pos pos') b a)
    (ordered hne hv hw (sq_pos_of_pos pos) a b)
  exact (sq_eq_sq₀ pos.le pos'.le).mp eq

end
end Max.Hypotheses.PolyMax.Challenge.Folds
