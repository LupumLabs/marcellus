import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Angular
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectPoly

/-! # The rectangle matrix certificate

After compactifying the positive ray by k = (t−1)/(t+1), the anchor is at k = 0
and the two intended contacts are at k = r and k = −r. Both r and k are signed.
The multiplier below is different from the quadratic numerator used in Angular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectBlock

open Angular Schur RectPoly
set_option autoImplicit false
noncomputable section

variable {r k : ℝ}

/-- Functional coefficients. Central symmetry gives identical matrix slots. -/
def weights (r : ℝ) : Weights :=
  let h := r ^ 2
  let m := -3 * (1 - h) ^ 3 * (1 + h)
  let n := 6 * r * (1 - h) ^ 2 * (1 + h)
  let a := 3 + 24 * h + 70 * h ^ 2 + (32 - h) * h ^ 3
  let b := 2 * r * (1 - h) * (3 * h + 1) * (h + 3)
  let c := (1 - h) ^ 2 * (3 + (6 - h) * h)
  ⟨m, n, a, b, c, a, b, c⟩

theorem leading (hr : r ^ 2 < 1) : 0 < (weights r).a := by
  change 0 < 3 + 24 * r ^ 2 + 70 * (r ^ 2) ^ 2 + (32 - r ^ 2) * (r ^ 2) ^ 3
  have h : 0 < 32 - r ^ 2 := by linarith
  positivity

/-- The compactified coefficients of the two fifth powers. -/
def even (k : ℝ) : ℝ := 1 + 10 * k ^ 2 + 5 * k ^ 4
def odd (k : ℝ) : ℝ := k * (5 + 10 * k ^ 2 + k ^ 4)

/-- The compactified coefficients of the two first angular harmonics. -/
def along (k : ℝ) : ℝ := (1 + 3 * k ^ 2) * (1 - k ^ 2)
def across (k : ℝ) : ℝ := k * (3 + k ^ 2) * (1 - k ^ 2)

/-- The multiplier of the angular circle equation. -/
def correction (r k : ℝ) : ℝ :=
  -(1 - r ^ 2) ^ 3 * (1 + r ^ 2) * (3 + 2 * r ^ 2 * k ^ 2 + 3 * k ^ 4)

/-- A polynomial block evaluated on the homogeneous vector (u,v,1). -/
def matrix (r k : ℝ) : Block :=
  let W := weights r
  let M := correction r k
  ⟨even k * W.a + M, even k * W.c + M, odd k * W.b,
    -(W.m + W.a) * along k, -(W.n + W.b) * across k,
    (2 * W.m + W.a) * (1 - k ^ 2) ^ 2 - M⟩

set_option maxHeartbeats 3500000 in
/-- The determinant has the three double roots and a strictly positive remainder
on the open parameter square. -/
theorem factor (r k : ℝ) : det (matrix r k) =
    8 * k ^ 2 * (k ^ 2 - r ^ 2) ^ 2 * (1 - r ^ 2) ^ 3 * (1 + r ^ 2) ^ 2 *
      residual (r ^ 2) (k ^ 2) := by
  simp only [det, matrix, correction, even, odd, along, across, weights, RectPoly.residual]
  ring

theorem determinant (hr : r ^ 2 < 1) (hk : k ^ 2 < 1) : 0 ≤ det (matrix r k) := by
  rw [factor]
  have h := residual_pos (sq_nonneg _) hr (sq_nonneg _) hk
  have := sub_pos.mpr hr
  positivity

theorem roots (hr : r ^ 2 < 1) (hk : k ^ 2 < 1) (e : det (matrix r k) = 0) :
    k = 0 ∨ k = r ∨ k = -r := by
  have h := residual_pos (sq_nonneg _) hr (sq_nonneg _) hk
  have := sub_pos.mpr hr
  by_contra! ne
  have he : k ^ 2 - r ^ 2 ≠ 0 := sub_ne_zero.mpr (fun e =>
    (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim ne.2.1 ne.2.2)
  rw [factor] at e
  have hn := ne.1
  exact (by positivity : 0 < 8 * k ^ 2 * (k ^ 2 - r ^ 2) ^ 2 * (1 - r ^ 2) ^ 3 *
    (1 + r ^ 2) ^ 2 * residual (r ^ 2) (k ^ 2)).ne' e

theorem good_anchor (hr : r ^ 2 < 1) (hn : r ≠ 0) : Good (matrix r 0) := by
  have := sub_pos.mpr hr
  constructor
  · rw [show (matrix r 0).c =
      2 * r ^ 2 * (r ^ 2 + 3) * (r ^ 4 + 10 * r ^ 2 + 5) by
      simp only [matrix, weights, correction]; ring]
    positivity
  rw [show pivot (matrix r 0) = 4 * r ^ 4 * (1 - r ^ 2) ^ 2 * (r ^ 2 + 3) ^ 2 *
      (r ^ 4 + 10 * r ^ 2 + 5) by
    simp only [pivot, matrix, weights, correction, even, along, across]; ring]
  positivity

theorem good_contact (hr : r ^ 2 < 1) (hn : r ≠ 0) :
    Good (matrix r r) ∧ Good (matrix r (-r)) := by
  have := sub_pos.mpr hr
  constructor <;> constructor
  · rw [show (matrix r r).c =
      4 * r ^ 2 * (1 - r ^ 2) ^ 2 * (r ^ 2 + 3) * (5 * r ^ 2 + 3) by
      simp only [matrix, weights, correction]; ring]
    positivity
  · rw [show pivot (matrix r r) = 4 * r ^ 4 * (1 - r ^ 2) ^ 3 * (r ^ 2 + 3) ^ 2 *
      (9 * r ^ 10 + 195 * r ^ 8 + 606 * r ^ 6 + 506 * r ^ 4 + 185 * r ^ 2 + 35) by
      simp only [pivot, matrix, weights, correction, even, along, across]; ring]
    positivity
  · rw [show (matrix r (-r)).c =
      4 * r ^ 2 * (1 - r ^ 2) ^ 2 * (r ^ 2 + 3) * (5 * r ^ 2 + 3) by
      simp only [matrix, weights, correction]; ring]
    positivity
  rw [show pivot (matrix r (-r)) = 4 * r ^ 4 * (1 - r ^ 2) ^ 3 * (r ^ 2 + 3) ^ 2 *
      (9 * r ^ 10 + 195 * r ^ 8 + 606 * r ^ 6 + 506 * r ^ 4 + 185 * r ^ 2 + 35) by
    simp only [pivot, matrix, weights, correction, even, along, across]; ring]
  positivity

/-- Both marked contacts are exact zeros, without inequalities on r. -/
theorem contacts (r : ℝ) : form (matrix r r) 0 1 1 = 0 ∧ form (matrix r (-r)) 0 (-1) 1 = 0 := by
  constructor <;> simp only [form, matrix, weights, correction, even, odd, along, across] <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectBlock
