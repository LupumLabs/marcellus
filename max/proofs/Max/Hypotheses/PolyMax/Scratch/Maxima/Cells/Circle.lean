import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # Circle functions: the squared distance to a source on either side, in three atoms

Negative sites `a = (-1, 0)`, `b = (1, 0)`, the wall is the line through them, a source of positive
charge sits at `p = (ξ, η)` with `η` of any sign. The squared distance `|x - p|²` is not a
combination of `r_a²`, `r_b²`, `1` (its term `-2 η y` is not), so a source off the wall is not an
atom function of the chart `u = (1/r_a, 1/r_b)`. For a circle function
`Q = A |x|² + B x + C - y` (`circ`) the corrected radicand `|x - p|² - 2 η Q(x)` (`rad`) is one,
for every `η`: this is `rad_atoms`, the algebra behind claims C1 to C3 of `reports/Cells.txt`.
`TwoSided.lean` uses the certificate in `Offplane.Side.Source` from the library.

* `rad_atoms`, `rad_on_circle`: the three coefficients, and `rad = |x - p|²` on `{Q = 0}`.
* `section_atoms`: the same coefficients express `|X - p|²` by `|X - a|²`, `|X - b|²`, `1` on the
  sphere (or plane) `A |X|² + B X₁ + C - X₂ = 0` of space, which is orthogonal to the plane of
  the charges: the function `Φ_Q` is the potential of space on that sphere, read in the chart `u`.
* `lift_circ`, `lift_paraboloid`: the lifted form. With `ell p (x, s, w) = w - 2 ξ x - 2 η s
  + |p|²`, the radicand is `ell p` at the point `(x, y + Q, |x|²)` of the plane `s = A w + B x
  + C`, and `|x - p|²` is `ell p` on the paraboloid `(x, y, |x|²)`.
* `circ_osc`, `rad_osc`: the osculating function at `x₀ = (x0, s0)`, `Q₀ = |x - x₀|² / (2 s0)`,
  radicand `|x - p|² - (η / s0) |x - x₀|²`; `rad_osc_le_near`, `rad_osc_ge_far`: the envelope
  inequalities (claim C2).
* `rad_osc_near`, `rad_osc_far`, `rad_osc_pos_iff`, `rad_osc_far_pos`: the hyperbolic form. With
  `chd = cosh d_H` in the upper half plane, the radicand of a near source is
  `2 y η (cosh d(x, p) - cosh d(x, x₀))` and that of a far source `(ξ, -e)` is
  `2 y e (cosh d(x, p̂) + cosh d(x, x₀))`, `p̂ = (ξ, e)`: the domain of the osculating function is
  the cell of `x₀` among the near sources, and far sources do not bound it.
* `tangent_bound`, `source_ge_tangent`: `(r² - 2 η t)^(-1/2) ≥ 1/r + η t / r³`, the tangent line
  of a convex function of `t`; summed over the sources it is `Φ_Q - P ≥ Y Q` (claim C4).

Axioms of every theorem: `propext`, `Classical.choice`, `Quot.sound`. -/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Circle

/-- a circle function with `y`-coefficient `-1`: `Q = A |x|² + B x + C - y` -/
def circ (A B C x y : ℝ) : ℝ := A * (x ^ 2 + y ^ 2) + B * x + C - y

/-- the radicand of the source `(ξ, η)` in `Φ_Q`: `|x - p|² - 2 η Q(x)` -/
def rad (A B C ξ η x y : ℝ) : ℝ := (x - ξ) ^ 2 + (y - η) ^ 2 - 2 * η * circ A B C x y

/-- the coefficient of `r_a²` -/
noncomputable def lamA (A B ξ η : ℝ) : ℝ := (1 - 2 * η * A - ξ - η * B) / 2

/-- the coefficient of `r_b²` -/
noncomputable def lamB (A B ξ η : ℝ) : ℝ := (1 - 2 * η * A + ξ + η * B) / 2

/-- the constant coefficient -/
def lamC (A C ξ η : ℝ) : ℝ := ξ ^ 2 + η ^ 2 - 2 * η * C - 1 + 2 * η * A

/-- **The radicand in three atoms**: `|x - p|² - 2 η Q = λ_a r_a² + λ_b r_b² + λ_c`, for a source
on either side of the wall. -/
theorem rad_atoms (A B C ξ η x y : ℝ) :
    rad A B C ξ η x y = lamA A B ξ η * ((x + 1) ^ 2 + y ^ 2)
      + lamB A B ξ η * ((x - 1) ^ 2 + y ^ 2) + lamC A C ξ η := by
  unfold rad circ lamA lamB lamC
  ring

/-- on the circle `{Q = 0}` the radicand is the squared distance: `Φ_Q = P` there -/
theorem rad_on_circle {A B C x y : ℝ} (ξ η : ℝ) (h : circ A B C x y = 0) :
    rad A B C ξ η x y = (x - ξ) ^ 2 + (y - η) ^ 2 := by
  unfold rad
  rw [h]
  ring

/-- **The sections of space.** On the sphere or plane `A |X|² + B X₁ + C - X₂ = 0`, orthogonal to
the plane `X₃ = 0` of the charges, the squared distance to a source of that plane is the same
combination of the squared distances to `a` and `b`. -/
theorem section_atoms (A B C ξ η X1 X2 X3 : ℝ)
    (hS : A * (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) + B * X1 + C - X2 = 0) :
    (X1 - ξ) ^ 2 + (X2 - η) ^ 2 + X3 ^ 2
      = lamA A B ξ η * ((X1 + 1) ^ 2 + X2 ^ 2 + X3 ^ 2)
        + lamB A B ξ η * ((X1 - 1) ^ 2 + X2 ^ 2 + X3 ^ 2) + lamC A C ξ η := by
  unfold lamA lamB lamC
  linear_combination (2 * η) * hS

/-- the affine function of the lifted space `(x, s, w)` that is `|x - p|²` on the paraboloid -/
def ell (ξ η x s w : ℝ) : ℝ := w - 2 * ξ * x - 2 * η * s + ξ ^ 2 + η ^ 2

theorem lift_paraboloid (ξ η x y : ℝ) :
    ell ξ η x y (x ^ 2 + y ^ 2) = (x - ξ) ^ 2 + (y - η) ^ 2 := by
  unfold ell
  ring

/-- the radicand is `ell p` on the plane `s = A w + B x + C`, at the point with the same
`(x, w)` as the point `(x, y, |x|²)` of the paraboloid -/
theorem lift_circ (A B C ξ η x y : ℝ) :
    rad A B C ξ η x y = ell ξ η x (y + circ A B C x y) (x ^ 2 + y ^ 2) := by
  unfold rad ell
  ring

theorem lift_plane (A B C x y : ℝ) :
    y + circ A B C x y = A * (x ^ 2 + y ^ 2) + B * x + C := by
  unfold circ
  ring

/-! ## The osculating function at a point `x₀ = (x0, s0)` -/

/-- coefficients of the point circle at `x₀`, normalised: `Q₀ = |x - x₀|² / (2 s0)` -/
noncomputable def oscA (s0 : ℝ) : ℝ := 1 / (2 * s0)

noncomputable def oscB (x0 s0 : ℝ) : ℝ := -x0 / s0

noncomputable def oscC (x0 s0 : ℝ) : ℝ := (x0 ^ 2 + s0 ^ 2) / (2 * s0)

theorem circ_osc (x0 x y : ℝ) {s0 : ℝ} (hs : s0 ≠ 0) :
    circ (oscA s0) (oscB x0 s0) (oscC x0 s0) x y
      = ((x - x0) ^ 2 + (y - s0) ^ 2) / (2 * s0) := by
  have h : s0 * s0⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold circ oscA oscB oscC
  linear_combination y * h

/-- the radicand of the osculating function: `|x - p|² - (η / s0) |x - x₀|²` -/
theorem rad_osc (x0 ξ η x y : ℝ) {s0 : ℝ} (hs : s0 ≠ 0) :
    rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ η x y
      = (x - ξ) ^ 2 + (y - η) ^ 2 - η / s0 * ((x - x0) ^ 2 + (y - s0) ^ 2) := by
  unfold rad
  rw [circ_osc x0 x y hs]
  ring

/-- at the base point the radicand is the squared distance -/
theorem rad_osc_base (x0 ξ η : ℝ) {s0 : ℝ} (hs : s0 ≠ 0) :
    rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ η x0 s0 = (x0 - ξ) ^ 2 + (s0 - η) ^ 2 := by
  rw [rad_osc x0 ξ η x0 s0 hs]
  ring

/-- **Near sources**: the osculating radicand is at most the squared distance, so the near part
of `Φ_{x₀}` is at least the near part of `P` -/
theorem rad_osc_le_near (x0 ξ x y : ℝ) {η s0 : ℝ} (hη : 0 < η) (hs : 0 < s0) :
    rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ η x y ≤ (x - ξ) ^ 2 + (y - η) ^ 2 := by
  rw [rad_osc x0 ξ η x y hs.ne']
  have h : 0 ≤ η / s0 * ((x - x0) ^ 2 + (y - s0) ^ 2) := by positivity
  linarith

/-- **Far sources**: the osculating radicand of the source `(ξ, -e)`, `e > 0`, is at least the
squared distance, so the far part of `Φ_{x₀}` is at most the far part of `P` -/
theorem rad_osc_ge_far (x0 ξ x y : ℝ) {e s0 : ℝ} (he : 0 < e) (hs : 0 < s0) :
    (x - ξ) ^ 2 + (y - -e) ^ 2 ≤ rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ (-e) x y := by
  rw [rad_osc x0 ξ (-e) x y hs.ne']
  have h : 0 ≤ e / s0 * ((x - x0) ^ 2 + (y - s0) ^ 2) := by positivity
  have e' : -e / s0 * ((x - x0) ^ 2 + (y - s0) ^ 2)
      = -(e / s0 * ((x - x0) ^ 2 + (y - s0) ^ 2)) := by ring
  linarith

/-- `cosh` of the hyperbolic distance of two points of the upper half plane -/
noncomputable def chd (x y x' y' : ℝ) : ℝ := 1 + ((x - x') ^ 2 + (y - y') ^ 2) / (2 * y * y')

/-- `Q₀ = y (cosh d(x, x₀) - 1)` -/
theorem circ_osc_hyp (x0 x : ℝ) {y s0 : ℝ} (hy : y ≠ 0) (hs : s0 ≠ 0) :
    circ (oscA s0) (oscB x0 s0) (oscC x0 s0) x y = y * (chd x y x0 s0 - 1) := by
  rw [circ_osc x0 x y hs]
  unfold chd
  field_simp
  ring

/-- **The hyperbolic form, near source**: the radicand is
`2 y η (cosh d(x, p) - cosh d(x, x₀))` -/
theorem rad_osc_near (x0 ξ x : ℝ) {η y s0 : ℝ} (hη : η ≠ 0) (hy : y ≠ 0) (hs : s0 ≠ 0) :
    rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ η x y
      = 2 * y * η * (chd x y ξ η - chd x y x0 s0) := by
  rw [rad_osc x0 ξ η x y hs]
  unfold chd
  field_simp
  ring

/-- **The hyperbolic form, far source** `(ξ, -e)`, with its mirror image `p̂ = (ξ, e)`: the
radicand is `2 y e (cosh d(x, p̂) + cosh d(x, x₀))` -/
theorem rad_osc_far (x0 ξ x : ℝ) {e y s0 : ℝ} (he : e ≠ 0) (hy : y ≠ 0) (hs : s0 ≠ 0) :
    rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ (-e) x y
      = 2 * y * e * (chd x y ξ e + chd x y x0 s0) := by
  rw [rad_osc x0 ξ (-e) x y hs]
  unfold chd
  field_simp
  ring

/-- **The cell**: the osculating radicand of a near source is positive exactly where `x` is
closer to `x₀` than to the source, in the hyperbolic metric of the half plane -/
theorem rad_osc_pos_iff (x0 ξ x : ℝ) {η y s0 : ℝ} (hη : 0 < η) (hy : 0 < y) (hs : 0 < s0) :
    0 < rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ η x y ↔ chd x y x0 s0 < chd x y ξ η := by
  rw [rad_osc_near x0 ξ x hη.ne' hy.ne' hs.ne', mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- far sources do not bound the cell -/
theorem rad_osc_far_pos (x0 ξ x : ℝ) {e y s0 : ℝ} (he : 0 < e) (hy : 0 < y) (hs : 0 < s0) :
    0 < rad (oscA s0) (oscB x0 s0) (oscC x0 s0) ξ (-e) x y := by
  rw [rad_osc_far x0 ξ x he.ne' hy.ne' hs.ne']
  unfold chd
  positivity

/-! ## The tangent line in `t`: `Φ_Q - P ≥ Y Q` -/

theorem tangent_bound {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    1 / s + (s ^ 2 - v ^ 2) / (2 * s ^ 3) ≤ 1 / v := by
  have key : 1 / v - (1 / s + (s ^ 2 - v ^ 2) / (2 * s ^ 3))
      = (s - v) ^ 2 * (2 * s + v) / (2 * s ^ 3 * v) := by
    field_simp
    ring
  have h : 0 ≤ (s - v) ^ 2 * (2 * s + v) / (2 * s ^ 3 * v) := by positivity
  linarith

/-- **One source of `Φ_Q` against its tangent line at `t = 0`**: with `r² = |x - p|²` and
`t = Q(x)`, `(r² - 2 η t)^(-1/2) ≥ 1/r + η t / r³`. Multiplied by the charge and summed over the
sources: `Φ_Q(x) - P(x) ≥ Y(x) Q(x)`, `Y = ∑ q η / r³`. -/
theorem source_ge_tangent {r2 η t : ℝ} (h0 : 0 < r2) (h1 : 0 < r2 - 2 * η * t) :
    1 / Real.sqrt r2 + η * t / Real.sqrt r2 ^ 3 ≤ 1 / Real.sqrt (r2 - 2 * η * t) := by
  have hs := Real.sqrt_pos.mpr h0
  have hv := Real.sqrt_pos.mpr h1
  have h := tangent_bound hs hv
  rw [Real.sq_sqrt h0.le, Real.sq_sqrt h1.le] at h
  have e : (r2 - (r2 - 2 * η * t)) / (2 * Real.sqrt r2 ^ 3) = η * t / Real.sqrt r2 ^ 3 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e] at h
  exact h

end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Circle
