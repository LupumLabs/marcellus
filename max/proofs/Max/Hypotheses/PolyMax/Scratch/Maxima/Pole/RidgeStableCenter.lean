import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableUpper
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxis

/-! # Weak points in a bisected configuration

For equal strictly negative marks, horizontal balance has strictly positive
slack off their perpendicular bisector. This excludes even a semidefinite
planar Hessian there. The argument also covers the marked line, where the
tilted direction used on the two open sides is unavailable.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableCenter

open Electrostatics Challenge RidgeStableUpper RidgeAxis RidgeAxisFrame RidgeAxisBalance
  RidgeAxisCenter Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e X : Space} {b : ℝ} {L Q r s x M : ℝ}

private theorem slack_pos (hr : 0 < r) (hs : 0 < s) (ne : s ≠ r) : 0 < slack r s := by
  unfold slack
  rw [sub_pos, show 4 * s ^ 3 * r ^ 3 = 2 * s * r * (2 * s ^ 2 * r ^ 2) by ring]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)])
    (by nlinarith [sq_nonneg (s ^ 2 - r ^ 2)]) (by positivity) (by positivity)

private theorem strict (hL : 0 < L) (hr : 0 < r) (hs : 0 < s) (hQ : Q < 0)
    (hx : x ≠ 0) (dist : 4 * L * x = s ^ 2 - r ^ 2)
    (field : x * M = Q * L * (1 / r ^ 3 - 1 / s ^ 3)) :
    M < 12 * Q * L ^ 2 / (r ^ 5 + s ^ 5) := by
  have diff : s ^ 2 - r ^ 2 ≠ 0 := by
    rw [← dist]
    exact mul_ne_zero (by positivity) hx
  have slack := slack_pos hr hs fun he => diff (by rw [he, sub_self])
  rw [← sub_pos]
  apply pos_of_mul_pos_left _ (sq_nonneg x)
  rw [identity hr hs dist field]
  exact div_pos (mul_pos (mul_pos (neg_pos.mpr hQ) (sq_pos_of_ne_zero diff)) slack)
    (by positivity)

variable (A : Axes p i l v e b)

include A in
private theorem lower (same : q l = q i) (pos : ∀ j ∈ rest i l, 0 ≤ q j)
    (h : Weak p q v b X) (u : Space) (tangent : ⟪v, u⟫ = 0) (large : 1 ≤ ‖u‖ ^ 2) :
    3 * (q i / dist X (p i) ^ 5 * ⟪X - p i, u⟫ ^ 2 +
      q i / dist X (p l) ^ 5 * ⟪X - p l, u⟫ ^ 2) ≤ ∑ j, weight p q X j := by
  have down := h.down u tangent
  rw [Offplane.hessian_self (mem_iff.mp h.eq).1] at down
  have mass := mul_le_mul_of_nonpos_left large h.mass
  rw [mul_one] at mass
  have le := (sub_nonpos.mp down).trans mass
  rw [RidgeAxisFrame.split A.f, same] at le
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by norm_num)) le
  exact sum_nonneg fun j hj => mul_nonneg
    (div_nonneg (pos j hj) (pow_nonneg dist_nonneg _)) (sq_nonneg _)

private theorem tilt (ne : ⟪e, X - p i⟫ ≠ 0) (t : ℝ) :
    ∃ u : Space, ⟪v, u⟫ = 0 ∧ 1 ≤ ‖u‖ ^ 2 ∧
      ⟪X - p i, u⟫ = t - A.L ∧ ⟪X - p l, u⟫ = t + A.L := by
  rcases lt_or_gt_of_ne ne with dn | up
  · let B : Axes p i l v (-e) b :=
      { A with
        f := ⟨A.f.unit, A.f.level, A.f.distinct, by rw [inner_neg_right, A.f.tangent, neg_zero],
          by rw [inner_neg_left, A.f.perp, neg_zero], neg_ne_zero.mpr A.f.nonzero⟩
        u := -A.u
        up := by rw [norm_neg, A.up]
        vertical := by rw [inner_neg_right, A.vertical, neg_zero]
        orth := by rw [inner_neg_left, A.orth, neg_zero]
        align := by rw [norm_neg, smul_neg, A.align] }
    exact direction B (X := X) (by
      change 0 < ⟪-e, X - p i⟫
      rwa [inner_neg_left, neg_pos]) t
  exact direction A up t

/-- Any weak point is on the bisector, including every possible limit of
maxima of nearby configurations. -/
theorem center (same : q l = q i) (neg : q i < 0) (pos : ∀ j ∈ rest i l, 0 ≤ q j)
    (sites : Bisected p i l) (h : Weak p q v b X) : A.axis (A.height X) = X := by
  apply A.on_axis h.plane
  by_contra ne
  have away := (mem_iff.mp h.eq).1
  have hr := dist_pos.mpr (away i)
  have hs := dist_pos.mpr (away l)
  have hi := strict A.pos hr hs neg ne (A.dist_diff X)
    (balance A same (fun _ => sites.rest) h.eq)
  by_cases on : ⟪e, X - p i⟫ = 0
  · have dot (Z : Space) (hz : ⟪e, X - Z⟫ = 0) : ⟪X - Z, A.u⟫ = 0 := by
      rw [← A.align, real_inner_smul_left] at hz
      exact (real_inner_comm _ _).trans
        ((mul_eq_zero.mp hz).resolve_left (norm_ne_zero_iff.mpr A.f.nonzero))
    have right : ⟪e, X - p l⟫ = 0 := by
      rw [← sub_sub_sub_cancel_right X (p l) (p i), inner_sub_right, on, A.f.perp, sub_zero]
    have lo := lower A same pos h A.u A.vertical (by simp [A.up])
    rw [dot _ on, dot _ right] at lo
    have nonneg : 0 ≤ ∑ j, weight p q X j := by simpa using lo
    exact hi.not_ge ((div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) neg.le)
        (sq_nonneg _)) (by positivity)).trans nonneg)
  obtain ⟨u,tangent,large,left,right⟩ := tilt A on (best A.L (dist X (p i)) (dist X (p l)))
  have lo := lower A same pos h u tangent large
  rw [left,right,minimum A.L (q i) hr hs] at lo
  exact hi.not_ge lo

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableCenter
