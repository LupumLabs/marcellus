import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Diagonal floors of the weak projection on an orthogonal core and tail pair. The mixed
pairing is charged to the complementary projection, so both floors pass to the sum. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A product bound on a square controls twice the pairing by the sum of the factors. -/
theorem two_mul_abs_le_of_sq_le_mul {s A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : s ^ 2 ≤ A * B) : 2 * |s| ≤ A + B := by
  have h2 : (2 * |s|) ^ 2 ≤ (A + B) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (A - B)]
  exact (abs_le_of_sq_le_sq' h2 (add_nonneg hA hB)).2

theorem inner_sq_le_norm_sq_mul (a b : E) : inner ℝ a b ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact real_inner_mul_inner_self_le a b

theorem norm_sq_add_of_inner_eq_zero {x y : E} (horth : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

theorem inner_projection_projection (X : Submodule ℝ E) [X.HasOrthogonalProjection] (x y : E) :
    inner ℝ (X.starProjection x) (X.starProjection y) = inner ℝ (X.starProjection x) y := by
  rw [← X.inner_starProjection_left_eq_right,
    X.starProjection_eq_self_iff.mpr (X.starProjection_apply_mem x)]

theorem norm_sq_projection_le (X : Submodule ℝ E) [X.HasOrthogonalProjection] (x : E) :
    ‖X.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := X.norm_sq_eq_add_norm_sq_starProjection x
  nlinarith [sq_nonneg ‖Xᗮ.starProjection x‖]

/-- The weak energy of a sum has the projected pairing as its only mixed term. -/
theorem norm_sq_projection_add (X : Submodule ℝ E) [X.HasOrthogonalProjection] (x y : E) :
    ‖X.starProjection (x + y)‖ ^ 2 = ‖X.starProjection x‖ ^ 2 +
      2 * inner ℝ (X.starProjection x) y + ‖X.starProjection y‖ ^ 2 := by
  rw [map_add, norm_add_sq_real, inner_projection_projection]

/-- For orthogonal fields the projected pairing is a pairing of complementary projections,
so the two missed energies bound it. -/
theorem projection_cross_sq_le (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) :
    inner ℝ (X.starProjection x) y ^ 2 ≤
      (‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2) * (‖y‖ ^ 2 - ‖X.starProjection y‖ ^ 2) := by
  have hx := X.norm_sq_eq_add_norm_sq_starProjection x
  have hy := X.norm_sq_eq_add_norm_sq_starProjection y
  have hpair : inner ℝ (X.starProjection x) y =
      -inner ℝ (Xᗮ.starProjection x) (Xᗮ.starProjection y) := by
    rw [inner_projection_projection, Submodule.starProjection_orthogonal_val, inner_sub_left,
      horth]
    ring
  rw [hpair, neg_sq]
  calc inner ℝ (Xᗮ.starProjection x) (Xᗮ.starProjection y) ^ 2
      ≤ ‖Xᗮ.starProjection x‖ ^ 2 * ‖Xᗮ.starProjection y‖ ^ 2 := inner_sq_le_norm_sq_mul _ _
    _ = _ := by rw [show ‖Xᗮ.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2 by
        linarith, show ‖Xᗮ.starProjection y‖ ^ 2 = ‖y‖ ^ 2 - ‖X.starProjection y‖ ^ 2 by linarith]

/-- Floors `a` on the core field and `b` on the tail field give the floor
`a + b - 1` on their sum. -/
theorem diagonal_floor_transfer (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hx : a * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2)
    (hy : b * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2) :
    (a + b - 1) * ‖x + y‖ ^ 2 ≤ ‖X.starProjection (x + y)‖ ^ 2 := by
  have hcx := norm_sq_projection_le X x
  have hcy := norm_sq_projection_le X y
  have hprod : inner ℝ (X.starProjection x) y ^ 2 ≤
      ((1 - b) * ‖x‖ ^ 2) * ((1 - a) * ‖y‖ ^ 2) := by
    refine (projection_cross_sq_le X horth).trans ?_
    have h := mul_le_mul (show ‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2 ≤ (1 - a) * ‖x‖ ^ 2 by linarith)
      (show ‖y‖ ^ 2 - ‖X.starProjection y‖ ^ 2 ≤ (1 - b) * ‖y‖ ^ 2 by linarith)
      (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
  have h2 := two_mul_abs_le_of_sq_le_mul (mul_nonneg (by linarith) (sq_nonneg ‖x‖))
    (mul_nonneg (by linarith) (sq_nonneg ‖y‖)) hprod
  rw [norm_sq_projection_add, norm_sq_add_of_inner_eq_zero horth]
  nlinarith [neg_abs_le (inner ℝ (X.starProjection x) y)]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
