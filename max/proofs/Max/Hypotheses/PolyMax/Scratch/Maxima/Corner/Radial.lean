import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # The two-point inequality for a negative unit pole

Let t ≥ 1 be the ratio of the radii, u the inner product of unit directions
and p and -n their vertical components. The core sign calculation uses a
two-variable polynomial with one negative coefficient removed by a square.
The antipodal case is treated before dividing by the squared sine.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Radial

set_option autoImplicit false
noncomputable section

/-- Coefficient of the farther unit direction after clearing the radial factors. -/
def left (t u : ℝ) : ℝ := 4 * t - t ^ 4 - 3 * u

/-- Coefficient of the nearer unit direction after clearing the radial factors. -/
def right (t u : ℝ) : ℝ := 1 - 4 * t ^ 3 + 3 * t ^ 4 * u

/-- Squared length of the resulting vector. -/
def mag (t u : ℝ) : ℝ :=
  left t u ^ 2 + right t u ^ 2 + 2 * left t u * right t u * u

/-- Inner product of the resulting vector with the displacement between the points. -/
def work (t u : ℝ) : ℝ :=
  (u - t) * left t u + (1 - t * u) * right t u

private def A (t u : ℝ) : ℝ :=
  mag t u + (1 - u ^ 2) * (left t u ^ 2 + 3 * work t u)

private def B (t u : ℝ) : ℝ :=
  mag t u + (1 - u ^ 2) * (right t u ^ 2 + 3 * t ^ 3 * work t u)

private def E (t u : ℝ) : ℝ :=
  mag t u * u - (1 - u ^ 2) * left t u * right t u

/-! ## Polynomial identities for the three coefficients

Use x = t - 1, r = 1 + u, s = 1 - u. Homogenizing in r and s to degree four
keeps the identities polynomial even at u = -1. The extracted square uses the
coefficients 144, -144 and 36 from the rows s⁴, rs³ and r²s² of the first
polynomial. Every remaining coefficient is nonnegative.
-/

private def lower (x r s : ℝ) : ℝ :=
  r ^ 4 * (16 * x ^ 6 + 16 * x ^ 7 + 4 * x ^ 8) +
  r ^ 3 * s * (48 * x ^ 4 + 72 * x ^ 5 + 64 * x ^ 6 + 32 * x ^ 7 + 8 * x ^ 8) +
  r ^ 2 * s ^ 2 * (540 * x ^ 2 + 1536 * x ^ 3 + 1680 * x ^ 4 + 960 * x ^ 5 + 320 * x ^ 6 +
    64 * x ^ 7 + 8 * x ^ 8) +
  r * s ^ 3 * (288 * x ^ 2 + 1536 * x ^ 3 + 2112 * x ^ 4 + 1416 * x ^ 5 + 512 * x ^ 6 +
    96 * x ^ 7 + 8 * x ^ 8) +
  s ^ 4 * (576 * x + 1152 * x ^ 2 + 1440 * x ^ 3 + 1200 * x ^ 4 + 672 * x ^ 5 + 240 * x ^ 6 +
    48 * x ^ 7 + 4 * x ^ 8) +
  144 * s ^ 2 * (s - x * r / 2) ^ 2

private theorem lower_eq (t u : ℝ) :
    16 * A t u = lower (t - 1) (1 + u) (1 - u) := by
  simp only [lower, A, mag, work, left, right]
  ring

private theorem lower_nonneg {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ lower x r s := by
  unfold lower
  positivity

private def gap (x r s : ℝ) : ℝ :=
  r ^ 3 * s * (48 * x ^ 5 + 72 * x ^ 6 + 40 * x ^ 7 + 8 * x ^ 8) +
  r ^ 2 * s ^ 2 * (384 * x ^ 3 + 960 * x ^ 4 + 960 * x ^ 5 + 480 * x ^ 6 + 128 * x ^ 7 +
    16 * x ^ 8) +
  r * s ^ 3 * (288 * x + 1008 * x ^ 2 + 1680 * x ^ 3 + 1680 * x ^ 4 + 1056 * x ^ 5 +
    408 * x ^ 6 + 88 * x ^ 7 + 8 * x ^ 8)

private theorem gap_eq (t u : ℝ) :
    16 * (B t u - A t u) = gap (t - 1) (1 + u) (1 - u) := by
  simp only [gap, B, A, mag, work, left, right]
  ring

private theorem gap_nonneg {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ gap x r s := by
  unfold gap
  positivity

private def sum (x r s : ℝ) : ℝ :=
  r ^ 4 * (32 * x ^ 6 + 32 * x ^ 7 + 8 * x ^ 8) +
  r ^ 3 * s * (144 * x ^ 4 + 264 * x ^ 5 + 208 * x ^ 6 + 80 * x ^ 7 + 16 * x ^ 8) +
  r ^ 2 * s ^ 2 * (576 * x ^ 2 + 1536 * x ^ 3 + 1680 * x ^ 4 + 960 * x ^ 5 + 320 * x ^ 6 +
    64 * x ^ 7 + 8 * x ^ 8) +
  r * s ^ 3 * (288 + 1008 * x + 1728 * x ^ 2 + 1824 * x ^ 3 + 1248 * x ^ 4 + 552 * x ^ 5 +
    144 * x ^ 6 + 16 * x ^ 7)

private theorem sum_eq (t u : ℝ) :
    16 * (A t u + E t u) = sum (t - 1) (1 + u) (1 - u) := by
  simp only [sum, A, E, mag, work, left, right]
  ring

private theorem sum_nonneg {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ sum x r s := by
  unfold sum
  positivity

private theorem coefficients {t u : ℝ} (ht : 1 ≤ t) (lo : -1 ≤ u) (hi : u ≤ 1) :
    0 ≤ A t u ∧ 0 ≤ B t u - A t u ∧ 0 ≤ A t u + E t u := by
  have hx := sub_nonneg.mpr ht
  have hr : 0 ≤ 1 + u := by linarith
  have hs := sub_nonneg.mpr hi
  have h₁ := lower_nonneg hx hr hs
  have h₂ := gap_nonneg hx hr hs
  have h₃ := sum_nonneg hx hr hs
  rw [← lower_eq] at h₁
  rw [← gap_eq] at h₂
  rw [← sum_eq] at h₃
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩

private theorem antipodal {t p : ℝ} (ht : 1 ≤ t) (hp : p ^ 2 ≤ 1) :
    0 ≤ mag t (-1) + (left t (-1) * p - right t (-1) * p) ^ 2 +
      3 * (p ^ 2 + t ^ 3 * p ^ 2) * work t (-1) := by
  let d := 2 * t ^ 4 + 4 * t ^ 3 + 4 * t + 2
  let m := (1 + t) * (1 + t ^ 3)
  have tp : 0 < t := by linarith
  have md : 2 * m ≤ d := by
    unfold d m
    linarith only [tp, pow_pos tp 3]
  have mn : 0 ≤ m := by unfold m; positivity
  have sign : 0 ≤ d * (1 + p ^ 2) - 3 * m * p ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right md (by positivity : 0 ≤ 1 + p ^ 2),
      mul_le_mul_of_nonneg_left hp mn, mn]
  have h := mul_nonneg (show 0 ≤ d by linarith) sign
  unfold d m at h
  unfold mag work left right
  linarith only [h]

/-- The scalar inequality in directional coordinates. The condition p n ≥ 0
allows a point on the axis, in addition to the strictly opposite case. -/
theorem angular {t u p n : ℝ} (ht : 1 ≤ t) (lo : -1 ≤ u) (hi : u ≤ 1)
    (hp : p ^ 2 ≤ 1) (op : 0 ≤ p * n)
    (geom : p ^ 2 + n ^ 2 + 2 * u * p * n = 1 - u ^ 2) :
    0 ≤ mag t u + (left t u * p - right t u * n) ^ 2 +
      3 * (p ^ 2 + t ^ 3 * n ^ 2) * work t u := by
  rcases lo.eq_or_lt with h | hlo
  · subst u
    have eq : (p - n) ^ 2 = 0 := by linarith only [geom]
    have pn := sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
    rw [← pn]
    exact antipodal ht hp
  rcases hi.eq_or_lt with h | hhi
  · subst u
    have ep : p ^ 2 = 0 := by linarith only [geom, op, sq_nonneg p, sq_nonneg n]
    have en : n ^ 2 = 0 := by linarith only [geom, op, sq_nonneg p, sq_nonneg n]
    rw [sq_eq_zero_iff.mp ep, sq_eq_zero_iff.mp en]
    unfold mag
    linarith only [sq_nonneg (left t 1 + right t 1)]
  obtain ⟨ha, hb, he⟩ := coefficients ht lo hi
  have h : 0 < 1 - u ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlo)]
  apply nonneg_of_mul_nonneg_right _ h
  have nonneg := add_nonneg (add_nonneg (mul_nonneg ha (sq_nonneg (p - n)))
    (mul_nonneg hb (sq_nonneg n))) (mul_nonneg (mul_nonneg zero_le_two he) op)
  unfold A B E at nonneg
  refine nonneg.trans_eq ?_
  linear_combination mag t u * geom

/-! ## Euclidean coordinates and scaling -/

/-- The expression to compare with the weighted trace of the summed Hessian.
Its inputs are a trace allowance, the displacement and the image of the displacement. -/
def value (U vx vy rx ry : ℝ) : ℝ :=
  rx ^ 2 + 2 * ry ^ 2 + U * (vx * rx + vy * ry)

/-- One component of the radial remainder for radii r,s and inner product m. -/
def component (r s m x X : ℝ) : ℝ :=
  (4 / r ^ 3 - 1 / s ^ 3 - 3 * m / r ^ 5) * x +
    (1 / r ^ 3 - 4 / s ^ 3 + 3 * m / s ^ 5) * X

/-- The scalar sign test on two points with the specified radii. -/
def test (r s x y X Y : ℝ) : ℝ :=
  value (3 * y ^ 2 / r ^ 5 + 3 * Y ^ 2 / s ^ 5) (X - x) (Y - y)
    (component r s (x * X + y * Y) x X) (component r s (x * X + y * Y) y Y)

private theorem unit_test {t x y X Y : ℝ} (ht : 1 ≤ t) (hr : x ^ 2 + y ^ 2 = 1)
    (hs : X ^ 2 + Y ^ 2 = 1) (hop : y * Y ≤ 0) :
    0 ≤ value (3 * (y ^ 2 + t ^ 3 * Y ^ 2)) (X - t * x) (Y - t * y)
      (left t (x * X + y * Y) * x + right t (x * X + y * Y) * X)
      (left t (x * X + y * Y) * y + right t (x * X + y * Y) * Y) := by
  let u := x * X + y * Y
  have hlo : -1 ≤ u := by
    unfold u
    linarith only [hr, hs, sq_nonneg (x + X), sq_nonneg (y + Y)]
  have hhi : u ≤ 1 := by
    unfold u
    linarith only [hr, hs, sq_nonneg (x - X), sq_nonneg (y - Y)]
  have geom : y ^ 2 + (-Y) ^ 2 + 2 * u * y * -Y = 1 - u ^ 2 := by
    unfold u
    linear_combination x ^ 2 * hs + (1 - Y ^ 2) * hr
  have bound := angular ht hlo hhi (by linarith only [hr, sq_nonneg x] : y ^ 2 ≤ 1)
    (by linarith only [hop]) geom
  let a := left t u
  let b := right t u
  have hm : mag t u = (a * x + b * X) ^ 2 + (a * y + b * Y) ^ 2 := by
    change a ^ 2 + b ^ 2 + 2 * a * b * (x * X + y * Y) = _
    linear_combination -a ^ 2 * hr - b ^ 2 * hs
  have hw : work t u =
      (X - t * x) * (a * x + b * X) + (Y - t * y) * (a * y + b * Y) := by
    change (x * X + y * Y - t) * a + (1 - t * (x * X + y * Y)) * b = _
    linear_combination t * a * hr - b * hs
  rw [hm, hw, mul_neg, sub_neg_eq_add, neg_sq] at bound
  change 0 ≤ value _ _ _ (a * x + b * X) (a * y + b * Y)
  unfold value
  change 0 ≤ _ + (a * y + b * Y) ^ 2 + _ at bound
  linarith only [bound]

private theorem component_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u x X : ℝ) :
    component (s * t) s (s ^ 2 * t * u) (s * t * x) (s * X) =
      (left t u * x + right t u * X) / (s ^ 2 * t ^ 3) := by
  unfold component left right
  field_simp

private theorem scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y X Y : ℝ) :
    test (s * t) s (s * t * x) (s * t * y) (s * X) (s * Y) =
      value (3 * (y ^ 2 + t ^ 3 * Y ^ 2)) (X - t * x) (Y - t * y)
        (left t (x * X + y * Y) * x + right t (x * X + y * Y) * X)
        (left t (x * X + y * Y) * y + right t (x * X + y * Y) * Y) /
          (s ^ 4 * t ^ 6) := by
  rw [test, show s * t * x * (s * X) + s * t * y * (s * Y) =
    s ^ 2 * t * (x * X + y * Y) by ring, component_scale hs ht, component_scale hs ht]
  unfold value
  field_simp

private theorem ordered {r s x y X Y : ℝ} (hs : 0 < s) (le : s ≤ r)
    (hr : r ^ 2 = x ^ 2 + y ^ 2) (hs' : s ^ 2 = X ^ 2 + Y ^ 2) (hop : y * Y ≤ 0) :
    0 ≤ test r s x y X Y := by
  have rp := hs.trans_le le
  have ht := div_pos rp hs
  have h := unit_test ((one_le_div hs).mpr le)
    (x := x / r) (y := y / r) (X := X / s) (Y := Y / s)
    (by field_simp; exact hr.symm) (by field_simp; exact hs'.symm)
    (by rw [div_mul_div_comm]; exact div_nonpos_of_nonpos_of_nonneg hop (by positivity))
  have bound := div_nonneg h (by positivity : 0 ≤ s ^ 4 * (r / s) ^ 6)
  rw [← scale hs ht, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ rp.ne',
    mul_div_cancel₀ _ rp.ne', mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne'] at bound
  exact bound

/-- Relabeling the two points leaves the expression unchanged. -/
theorem swap (r s x y X Y : ℝ) : test r s x y X Y = test s r X Y x y := by
  have h (v w : ℝ) : component s r (X * x + Y * y) w v =
      -component r s (x * X + y * Y) v w := by
    unfold component
    ring
  rw [test, test, h, h]
  unfold value
  ring

/-- The radial test is nonnegative for two nonzero points on weakly opposite sides. -/
theorem nonnegative {r s x y X Y : ℝ} (rp : 0 < r) (sp : 0 < s)
    (hr : r ^ 2 = x ^ 2 + y ^ 2) (hs : s ^ 2 = X ^ 2 + Y ^ 2) (hop : y * Y ≤ 0) :
    0 ≤ test r s x y X Y := by
  rcases le_total s r with h | h
  · exact ordered sp h hr hs hop
  rw [swap]
  exact ordered rp h hs hr (by rwa [mul_comm])

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Radial
