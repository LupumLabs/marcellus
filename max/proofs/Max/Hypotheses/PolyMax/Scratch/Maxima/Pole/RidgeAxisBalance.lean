import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge

/-! # Horizontal balance for a bisector configuration

Place the two equal negative marks at horizontal coordinates ±L. For distances
r and s to the two marks, let M be the sum of the Coulomb weights. If x ≠ 0,
horizontal balance gives an upper bound on M. The optimal tilt of a tangent
vector with unit horizontal component gives a strictly larger lower bound on M
at a maximum. This contradiction uses no comparison between source strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisBalance

set_option autoImplicit false
noncomputable section

variable {L Q r s x M : ℝ}

/-- A symmetric polynomial measuring the slack in the balance estimate. -/
def slack (r s : ℝ) := (s ^ 2 + r ^ 2) * (s ^ 4 + r ^ 4) - 4 * s ^ 3 * r ^ 3

theorem slack_nonneg (hr : 0 < r) (hs : 0 < s) : 0 ≤ slack r s := by
  unfold slack
  rw [sub_nonneg, show 4 * s ^ 3 * r ^ 3 = 2 * s * r * (2 * s ^ 2 * r ^ 2) by ring]
  exact mul_le_mul (by nlinarith [sq_nonneg (s - r)])
    (by nlinarith [sq_nonneg (s ^ 2 - r ^ 2)]) (by positivity) (by positivity)

/-- Clearing the horizontal displacement gives a square times the slack.
The identity treats the two signs of the horizontal displacement together. -/
theorem identity (hr : 0 < r) (hs : 0 < s) (dist : 4 * L * x = s ^ 2 - r ^ 2)
    (field : x * M = Q * L * (1 / r ^ 3 - 1 / s ^ 3)) :
    (12 * Q * L ^ 2 / (r ^ 5 + s ^ 5) - M) * x ^ 2 =
      -Q * (s ^ 2 - r ^ 2) ^ 2 * slack r s / (4 * r ^ 3 * s ^ 3 * (r ^ 5 + s ^ 5)) := by
  calc
    _ = Q / 4 * (3 * (4 * L * x) ^ 2 / (r ^ 5 + s ^ 5) -
          (4 * L * x) * (1 / r ^ 3 - 1 / s ^ 3)) := by
        linear_combination -x * field
    _ = _ := by
      rw [dist, slack]
      field_simp
      ring

/-- The upper bound on the weight sum, off the bisector. -/
theorem upper (hr : 0 < r) (hs : 0 < s) (hQ : Q ≤ 0) (hx : x ≠ 0)
    (dist : 4 * L * x = s ^ 2 - r ^ 2)
    (field : x * M = Q * L * (1 / r ^ 3 - 1 / s ^ 3)) :
    M ≤ 12 * Q * L ^ 2 / (r ^ 5 + s ^ 5) := by
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hx)
  rw [identity hr hs dist field]
  have := slack_nonneg hr hs
  exact div_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hQ) (sq_nonneg _)) this) (by positivity)

/-- The minimizing projection on the two marked displacements. -/
def best (L r s : ℝ) := L * (s ^ 5 - r ^ 5) / (r ^ 5 + s ^ 5)

theorem minimum (L Q : ℝ) (hr : 0 < r) (hs : 0 < s) :
    3 * (Q / r ^ 5 * (best L r s - L) ^ 2 + Q / s ^ 5 * (best L r s + L) ^ 2) =
      12 * Q * L ^ 2 / (r ^ 5 + s ^ 5) := by
  unfold best
  field_simp
  ring

/-- Strict negativity of the tilted Hessian is incompatible with off-axis balance. -/
theorem centered (hr : 0 < r) (hs : 0 < s) (hQ : Q ≤ 0)
    (dist : 4 * L * x = s ^ 2 - r ^ 2)
    (field : x * M = Q * L * (1 / r ^ 3 - 1 / s ^ 3))
    (down : ∀ t : ℝ, 3 * (Q / r ^ 5 * (t - L) ^ 2 + Q / s ^ 5 * (t + L) ^ 2) < M) :
    x = 0 := by
  by_contra hx
  have lo := down (best L r s)
  rw [minimum L Q hr hs] at lo
  exact lo.not_ge (upper hr hs hQ hx dist field)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisBalance
