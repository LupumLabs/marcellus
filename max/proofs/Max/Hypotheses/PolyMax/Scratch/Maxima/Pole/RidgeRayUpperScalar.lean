import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayScalar

/-! # A curvature test above displaced near sites

A site has height z and squared horizontal offset B. At observation height
x, all sites of nonpositive height qualify. A near site qualifies when it is
below the observation and its offset satisfies the explicit bound in
`Covered`. This condition persists at larger heights.

The lower bound for the slope of J is proportional to the negative signed
height moment. It permits some near contributions to have negative curvature.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUpperScalar

open RidgeRayScalar

set_option autoImplicit false
noncomputable section

variable {a B z x y : ℝ}

/-- The closed far side, or a near site strictly below the observation
with controlled squared horizontal offset. -/
def Covered (B z x : ℝ) : Prop :=
  z ≤ 0 ∨ (0 < z ∧ z < x ∧ (5 * x - 2 * z) * B ≤ 2 * z * (x - z) ^ 2)

theorem below (hx : 0 < x) (h : Covered B z x) : z < x :=
  h.elim (fun hz => hz.trans_lt hx) fun h => h.2.1

private theorem small (hz : 0 < z) (zx : z < x)
    (h : (5 * x - 2 * z) * B ≤ 2 * z * (x - z) ^ 2) : B ≤ z * (x - z) := by
  apply le_of_mul_le_mul_left _ (show 0 < 5 * x - 2 * z by linarith)
  refine le_trans h ?_
  have pos := mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr zx.le)) (hz.trans zx).le
  linarith

theorem upward (h : Covered B z x) (xy : x ≤ y) : Covered B z y := by
  rcases h with far | ⟨hz,zx,ineq⟩
  · exact .inl far
  refine .inr ⟨hz,zx.trans_le xy,?_⟩
  have dh : 0 ≤ y - x := sub_nonneg.mpr xy
  have lhs := mul_le_mul_of_nonneg_left ineq (show 0 ≤ 5 * y - 2 * z by linarith)
  have dif := mul_nonneg (mul_nonneg (mul_nonneg hz.le dh) (sub_nonneg.mpr zx.le))
    (show 0 ≤ 5 * x + z by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 5 * x - 2 * z by linarith)
  have dif' := mul_nonneg (mul_nonneg (mul_nonneg hz.le dh) dh)
    (show 0 ≤ 5 * x - 2 * z by linarith)
  linear_combination lhs + 2 * dif + 2 * dif'

/-- Normalized squared distances move in opposite directions for the two
types of site. The signed form is useful when the site lies on the axis. -/
theorem radial (hB : 0 ≤ B) (hx : 0 < x) (xy : x ≤ y) (h : Covered B z x) :
    z * ((B + (x - z) ^ 2) * y ^ 2) ≤ z * ((B + (y - z) ^ 2) * x ^ 2) := by
  have hy := hx.trans_le xy
  rw [← sub_nonneg]
  have id : z * ((B + (y - z) ^ 2) * x ^ 2) - z * ((B + (x - z) ^ 2) * y ^ 2) =
      z * (y - x) * (2 * z * x * y - (B + z ^ 2) * (x + y)) := by ring
  rw [id]
  rcases h with hz | ⟨hz,zx,ineq⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hz
      (sub_nonneg.mpr xy)) (sub_nonpos.mpr (le_trans
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * z ≤ 0) hx.le) hy.le)
        (by positivity)))
  apply mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr xy))
  have bound : B + z ^ 2 ≤ z * x := by linarith [small hz zx ineq]
  have first := mul_le_mul_of_nonneg_right bound (add_pos hx hy).le
  have last := mul_nonneg (mul_nonneg hz.le hx.le) (sub_nonneg.mpr xy)
  linarith

private theorem sos {r u d P : ℝ} (hr : r < 1) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hd : 0 ≤ d) (eq : (1 - r) * (P + u * d) + (1 + u) * r * d = (1 + u) * B)
    (h : r ≤ 0 ∨ 5 * B ≤ 2 * r * d) :
    0 ≤ 5 * (1 - r) * P ^ 2 + r * (1 + u) * d * (3 * P - u * d) := by
  have hp : 0 < 1 - r := sub_pos.mpr hr
  have ht : 0 < 1 + u := by positivity
  rcases h with far | near
  · by_cases dir : 3 * P - u * d ≤ 0
    · exact add_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg far ht.le) hd) dir)
    have pos := add_nonneg
      (mul_nonneg hp.le (add_nonneg (sq_nonneg P) (sq_nonneg (P - u * d))))
      (mul_nonneg (mul_nonneg ht.le hB) (le_of_not_ge dir))
    linear_combination pos - (3 * P - u * d) * eq
  have rd : 0 ≤ r * d := by linarith
  have high : 3 * (1 + u) * r * d ≤ 5 * (1 - r) * (-P - u * d) := by
    linear_combination (1 + u) * near + 5 * eq
  have rp : 0 ≤ (1 + u) * r * d := by rw [mul_assoc]; positivity
  have hn : 0 ≤ -P - u * d :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 5 * (1 - r) * (-P - u * d)) (by positivity)
  have nonneg : 0 ≤ -P := by linarith [mul_nonneg hu hd]
  have bigger : (1 + u) * r * d ≤ 5 * (1 - r) * -P := by
    linarith [mul_nonneg hp.le (mul_nonneg hu hd)]
  linear_combination (-P) * high + (u * d) * bigger

/-- Add the scaled signed height to the curvature numerator. The resulting
quantity is nonnegative at every covered source. -/
theorem curvature (ha : 0 < a) (hB : 0 ≤ B) (hy : 0 < y) (h : Covered B z y) :
    0 ≤ curve a B z y + 2 * ((a + y ^ 2) / y ^ 2) * (z / y) * (B + (y - z) ^ 2) ^ 2 := by
  let d := B + (y - z) ^ 2
  let u := a / y ^ 2
  let r := z / y
  have hr : r < 1 := (div_lt_one hy).mpr (below hy h)
  have eq : (1 - r) * (P a B z y + u * d) + (1 + u) * r * d = (1 + u) * B := by
    unfold P L u d r
    field_simp
    ring
  have covered : r ≤ 0 ∨ 5 * B ≤ 2 * r * d := by
    rcases h with hz | ⟨_,_,le⟩
    · exact .inl (div_nonpos_of_nonpos_of_nonneg hz hy.le)
    right
    unfold r d
    field_simp
    linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  refine le_trans (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sos hr hu hB hd eq covered)) ?_
  apply le_of_eq
  have hr' : 0 < a + y ^ 2 := by positivity
  unfold curve form U D u d r
  field_simp
  ring

/-- The slope of the normalized field derivative J. -/
def slope (a B z y : ℝ) :=
  y * curve a B z y / ((a + y ^ 2) ^ 2 * D a B z y ^ 3 * Real.sqrt (D a B z y))

/-- The positive scale multiplying the signed height moment. -/
def rate (a y : ℝ) := 2 * (a + y ^ 2) * RidgeAxisScalar.cube a y / y ^ 2

theorem corrected {d : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hy : 0 < y) (h : Covered B z y)
    (hd : 0 < d) (dist : d ^ 2 = B + (y - z) ^ 2) :
    0 ≤ slope a B z y + rate a y * (1 / d ^ 3 * z) := by
  have hr : 0 < a + y ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hr
  have dp : 0 < D a B z y := by rw [D, ← dist]; positivity
  have pos := mul_nonneg
    (div_nonneg hy.le (show 0 ≤ (a + y ^ 2) ^ 2 * D a B z y ^ 3 *
      Real.sqrt (D a B z y) by positivity)) (curvature ha hB hy h)
  refine pos.trans_eq ?_
  rw [slope, rate, RidgeAxisScalar.cube, D, ← dist, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hd.le]
  field_simp

/-- The normalized signed height moment of one unit charge is nonincreasing. -/
theorem decreasing {d f : ℝ} (hB : 0 ≤ B) (hx : 0 < x) (xy : x ≤ y) (h : Covered B z x)
    (hd : 0 < d) (hf : 0 < f) (dx : d ^ 2 = B + (x - z) ^ 2)
    (fy : f ^ 2 = B + (y - z) ^ 2) :
    y ^ 3 * (1 / f ^ 3 * z) ≤ x ^ 3 * (1 / d ^ 3 * z) := by
  have hs := radial hB hx xy h
  rw [← dx, ← fy, ← mul_pow, ← mul_pow] at hs
  have hy := hx.trans_le xy
  have dp := mul_pos hd hy
  have fp := mul_pos hf hx
  field_simp
  rcases le_or_gt z 0 with hz | hz
  · rcases hz.eq_or_lt with rfl | neg
    · simp
    have le : f * x ≤ d * y := by
      apply (sq_le_sq₀ fp.le dp.le).mp
      apply le_of_mul_le_mul_left _ (neg_pos.mpr neg)
      simpa only [neg_mul] using neg_le_neg hs
    have up := pow_le_pow_left₀ fp.le le 3
    simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonpos_left up neg.le
  have le := (sq_le_sq₀ dp.le fp.le).mp (le_of_mul_le_mul_left hs hz)
  have up := pow_le_pow_left₀ dp.le le 3
  simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left up hz.le

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUpperScalar
