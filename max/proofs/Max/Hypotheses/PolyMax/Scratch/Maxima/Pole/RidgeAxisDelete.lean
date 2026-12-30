import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisGap

/-! # Deleting intervening poles on the perpendicular bisector

An upward crossing of a nonnegative level requires 2y² > a. Hence every
positive-height source contributes a nonpositive amount to the scaled slope T
at such a crossing. Given two crossings, delete the terms whose source heights
are between them. The remaining mixture has positive endpoint slopes and is
strictly increasing throughout the cleared interval. Yet deletion raises its
left endpoint value and lowers its right endpoint value from the same level.
This contradiction sharpens the gap count to one crossing on the entire ray.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisDelete

open RidgeAxisScalar RidgeAxisGap Finset Set

set_option autoImplicit false
noncomputable section

variable {a x y z : ℝ} {ι : Type*} {s : Finset ι} {q h : ι → ℝ}

private theorem sign_gap (hz : y ≠ z) : 0 ≤ sign z y / (y - z) ^ 3 := by
  rcases lt_or_gt_of_ne hz with lt | gt
  · rw [sign, if_neg lt.not_gt]
    exact (div_pos_of_neg_of_neg (by norm_num)
      (Odd.pow_neg (by decide : Odd 3) (sub_neg.mpr lt))).le
  rw [sign, if_pos gt]
  exact div_nonneg zero_le_one (pow_nonneg (sub_pos.mpr gt).le 3)

private theorem slope_bound (ha : 0 < a) (hy : 0 < y) (hz : y ≠ z) :
    (a + y ^ 2) * T a z y ≤ (2 * y ^ 2 - a) * y * W a z y := by
  have hn := sub_ne_zero.mpr hz
  have eq : (2 * y ^ 2 - a) * y * W a z y - (a + y ^ 2) * T a z y =
      2 * y * (a + y ^ 2) * cube a y * (sign z y / (y - z) ^ 3) := by
    unfold W T cube
    field_simp
    ring
  rw [← sub_nonneg, eq]
  exact mul_nonneg (mul_nonneg (by positivity) (cube_pos ha y).le) (sign_gap hz)

/-- Any upward crossing at nonnegative level is above the inflection height
of the marked contribution. -/
theorem high (ha : 0 < a) (hy : 0 < y) (hq : ∀ j ∈ s, 0 ≤ q j)
    (away : ∀ j ∈ s, y ≠ h j) (level : 0 ≤ blend s q h a W y)
    (up : 0 < blend s q h a T y) : a < 2 * y ^ 2 := by
  have le : (a + y ^ 2) * blend s q h a T y ≤ (2 * y ^ 2 - a) * y * blend s q h a W y := by
    unfold blend
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_left_comm, mul_left_comm _ (q j)]
    exact mul_le_mul_of_nonneg_left (slope_bound ha hy (away j hj)) (hq j hj)
  have hp := (mul_pos (by positivity : 0 < a + y ^ 2) up).trans_le le
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left hp level) hy.le)

private theorem slope_nonpos (ha : 0 < a) (hy : 0 < y) (tz : 0 < z) (hz : y ≠ z)
    (hi : a < 2 * y ^ 2) : T a z y ≤ 0 := by
  have hn : a * z - 3 * a * y - 2 * z * y ^ 2 ≤ 0 := by
    nlinarith [mul_lt_mul_of_pos_right hi tz, mul_pos ha hy]
  rw [T, mul_div_right_comm, mul_div_right_comm]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sign_gap hz) (Real.sqrt_nonneg _)) hn

private theorem left (ha : 0 < a) (hy : 0 < y) (hz : y < z) : W a z y ≤ 0 := by
  rw [W, sign, if_neg hz.not_gt]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (cube_pos ha y).le) (by positivity)

private theorem right (ha : 0 < a) (hy : 0 < y) (hz : z < y) : 0 ≤ W a z y := by
  rw [W, sign, if_pos hz]
  exact div_nonneg (mul_nonneg zero_le_one (cube_pos ha y).le) (by positivity)

/-- There cannot be two upward crossings of the same nonnegative level,
regardless of the number or strengths of positive sources between them. -/
theorem unique (ha : 0 < a) (hq : ∀ j ∈ s, 0 ≤ q j) (hx : 0 < x) (xy : x < y)
    (ax : ∀ j ∈ s, x ≠ h j) (ay : ∀ j ∈ s, y ≠ h j)
    (level : 0 ≤ blend s q h a W x) (eq : blend s q h a W x = blend s q h a W y)
    (ux : 0 < blend s q h a T x) (uy : 0 < blend s q h a T y) : False := by
  classical
  let I := s.filter (fun j => x < h j ∧ h j < y)
  let O := s \ I
  have inner (j) (hj : j ∈ I) := (mem_filter.mp hj).2
  have sub : I ⊆ s := filter_subset _ _
  have same (F) (t) :
      blend O q h a F t + blend I q h a F t = blend s q h a F t := sum_sdiff sub
  have gap (t : ℝ) (ht : t ∈ Icc x y) (j) (hj : j ∈ O) : t ≠ h j := by
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hj
    rintro rfl
    exact hn (mem_filter.mpr ⟨hs, ht.1.lt_of_ne (ax j hs), ht.2.lt_of_ne (ay j hs).symm⟩)
  have slope (t : ℝ) (ht : 0 < t) (away : ∀ j ∈ s, t ≠ h j)
      (lev : 0 ≤ blend s q h a W t) (up : 0 < blend s q h a T t) :
      0 < blend O q h a T t := by
    have hi := high ha ht hq away lev up
    have neg : blend I q h a T t ≤ 0 := sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (hq j (sub hj))
        (slope_nonpos ha ht (hx.trans (inner j hj).1) (away j (sub hj)) hi)
    linarith only [neg, up, same T t]
  have hy := hx.trans xy
  have inc := increasing ha (fun j hj => hq j (mem_sdiff.mp hj).1) gap hx
    (slope x hx ax level ux) (slope y hy ay (level.trans_eq eq) uy)
  have lo : blend I q h a W x ≤ 0 := sum_nonpos fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (hq j (sub hj)) (left ha hx (inner j hj).1)
  have hi : 0 ≤ blend I q h a W y := sum_nonneg fun j hj =>
    mul_nonneg (hq j (sub hj)) (right ha hy (inner j hj).2)
  have strict := inc (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le) xy
  linarith only [lo, hi, same W x, same W y, strict, eq]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisDelete
