import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge

/-! # A two-point scalar certificate along the perpendicular bisector

Fix positive heights x,y and observe the field at x and −y. The two common
marked distances are R,S. Split x+y into r,s in the ratio R:S. The weights
K = coeff r s and M = coeff s r make the test for an intervening positive
source tangent at the split r,s. A square factor proves its sign everywhere.
The marked terms have the opposite sign, as required for negative strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisOppositeScalar

set_option autoImplicit false
noncomputable section

variable {r s t w x y R S a : ℝ}

/-- Weight at one observation. Swapping the split lengths gives the other. -/
def coeff (r s : ℝ) := r + (r ^ 3 - s ^ 3) * r / (3 * s ^ 2 * (r + s))

theorem coeff_lower (hr : 0 < r) (hs : 0 < s) : 2 * r ≤ 3 * coeff r s := by
  rw [coeff, ← sub_nonneg,
    show 3 * (r + (r ^ 3 - s ^ 3) * r / (3 * s ^ 2 * (r + s))) - 2 * r =
      r ^ 2 * (r ^ 2 + s ^ 2) / (s ^ 2 * (r + s)) by field_simp; ring]
  positivity

theorem coeff_pos (hr : 0 < r) (hs : 0 < s) : 0 < coeff r s := by
  linarith [coeff_lower hr hs]

private def poly (r s t w : ℝ) :=
  s * (2 * r ^ 3 + 3 * s * r ^ 2 + s ^ 3) * t ^ 2 +
    (r ^ 4 + 2 * r ^ 3 * s + 2 * r * s ^ 3 + s ^ 4) * t * w +
    r * (2 * s ^ 3 + 3 * r * s ^ 2 + r ^ 3) * w ^ 2

private theorem factor (hr : 0 < r) (hs : 0 < s) (sum : t + w = r + s) :
    3 * r ^ 2 * s ^ 2 * (r + s) ^ 2 *
      ((coeff r s - t) * w ^ 3 + (coeff s r - w) * t ^ 3) =
      (s * t - r * w) ^ 2 * poly r s t w := by
  have eq : (r + s) * ((coeff r s - t) * w ^ 3 + (coeff s r - w) * t ^ 3) =
      (t + w) * (coeff r s * w ^ 3 + coeff s r * t ^ 3) -
        (r + s) * (t * w ^ 3 + w * t ^ 3) := by
    rw [sum]
    ring
  rw [sq (r + s), ← mul_assoc, mul_assoc _ (r + s), eq]
  unfold coeff poly
  rw [add_comm s r]
  field_simp
  ring

private theorem outside {K M : ℝ} (hK : 0 < K) (hM : 0 < M)
    (ht : t < 0) (hw : 0 < t + w) :
    0 ≤ (K - t) / |t| ^ 3 + (M - w) / |w| ^ 3 := by
  have pw : 0 < w := by linarith
  rw [abs_of_neg ht, abs_of_pos pw]
  have small : 1 / w ^ 2 ≤ 1 / (-t) ^ 2 := by
    have ht' : 0 < -t := neg_pos.mpr ht
    have lt : -t ≤ w := by linarith
    gcongr
  have eq : (K - t) / (-t) ^ 3 + (M - w) / w ^ 3 =
      K / (-t) ^ 3 + M / w ^ 3 + (1 / (-t) ^ 2 - 1 / w ^ 2) := by
    have hn := ht.ne
    field_simp
    ring
  rw [eq]
  exact add_nonneg (add_nonneg (div_nonneg hK.le (pow_nonneg (neg_pos.mpr ht).le 3))
    (by positivity)) (sub_nonneg.mpr small)

/-- Test for any unmarked site, including those outside the segment. -/
theorem source (hr : 0 < r) (hs : 0 < s) (sum : t + w = r + s) (ht : t ≠ 0) (hw : w ≠ 0) :
    0 ≤ (coeff r s - t) / |t| ^ 3 + (coeff s r - w) / |w| ^ 3 := by
  have pos := sum.trans_gt (add_pos hr hs)
  rcases lt_or_gt_of_ne ht with lt | pt
  · exact outside (coeff_pos hr hs) (coeff_pos hs hr) lt pos
  rcases lt_or_gt_of_ne hw with lt | pw
  · rw [add_comm] at pos ⊢
    exact outside (coeff_pos hs hr) (coeff_pos hr hs) lt pos
  rw [abs_of_pos pt, abs_of_pos pw, div_add_div _ _ (pow_ne_zero 3 pt.ne') (pow_ne_zero 3 pw.ne')]
  apply div_nonneg _ (by positivity)
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 3 * r ^ 2 * s ^ 2 * (r + s) ^ 2)
  rw [show (coeff r s - t) * w ^ 3 + t ^ 3 * (coeff s r - w) =
    (coeff r s - t) * w ^ 3 + (coeff s r - w) * t ^ 3 by ring, factor hr hs sum]
  unfold poly
  positivity

private theorem correction (hr : 0 < r) (hs : 0 < s) (hR : 0 < R) (hS : 0 < S)
    (ratio : r * S = s * R) :
    (coeff r s - r) / R ^ 3 + (coeff s r - s) / S ^ 3 = 0 := by
  unfold coeff
  rw [add_sub_cancel_left, add_sub_cancel_left, add_comm s r]
  field_simp
  linear_combination (r ^ 3 - s ^ 3) * ((r * S) ^ 2 + r * S * (s * R) + (s * R) ^ 2) * ratio

private theorem mark_one (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (hR : 0 < R)
    (ha : 0 ≤ a) (eq : R ^ 2 = a + x ^ 2) (le : r ≤ R) :
    coeff r s * (2 * x ^ 2 - a) / R ^ 5 - 2 * x / R ^ 3 ≤
      2 * ((coeff r s - r) / R ^ 3) := by
  have lt : x ≤ R := by nlinarith
  have small := mul_le_mul le lt hx.le hR.le
  have bound := mul_le_mul_of_nonneg_right (coeff_lower hr hs) ha
  have rem := mul_le_mul_of_nonneg_left small hx.le
  field_simp
  nlinarith only [bound, rem, congrArg (fun d => (2 * coeff r s - 2 * r) * d) eq,
    congrArg (fun d => 2 * x * d) eq]

/-- Simultaneous certificate for every source height and both marked sites.
The parameter a is the squared half-distance between the marks. -/
theorem weights (hx : 0 < x) (hy : 0 < y) (hR : 0 < R) (hS : 0 < S)
    (ha : 0 ≤ a) (eqR : R ^ 2 = a + x ^ 2) (eqS : S ^ 2 = a + y ^ 2) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧
      (∀ t w : ℝ, t + w = x + y → t ≠ 0 → w ≠ 0 →
        0 ≤ (K - t) / |t| ^ 3 + (M - w) / |w| ^ 3) ∧
      K * (2 * x ^ 2 - a) / R ^ 5 - 2 * x / R ^ 3 +
        (M * (2 * y ^ 2 - a) / S ^ 5 - 2 * y / S ^ 3) ≤ 0 := by
  let d := (x + y) / (R + S)
  have hd : 0 < d := by unfold d; positivity
  have le : d ≤ 1 := (div_le_one (add_pos hR hS)).mpr (add_le_add
    (show x ≤ R by nlinarith) (show y ≤ S by nlinarith))
  let r := d * R
  let s := d * S
  have hr : 0 < r := mul_pos hd hR
  have hs : 0 < s := mul_pos hd hS
  have split : r + s = x + y := by
    unfold r s d
    rw [← mul_add, div_mul_cancel₀ _ (add_pos hR hS).ne']
  refine ⟨coeff r s, coeff s r, coeff_pos hr hs, coeff_pos hs hr,
    fun t w sum => source hr hs (sum.trans split.symm), ?_⟩
  have h := correction hr hs hR hS (by unfold r s; ring)
  refine (add_le_add (mark_one hr hs hx hR ha eqR (mul_le_of_le_one_left hR.le le))
    (mark_one hs hr hy hS ha eqS (mul_le_of_le_one_left hS.le le))).trans_eq ?_
  rw [← mul_add, h, mul_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisOppositeScalar
