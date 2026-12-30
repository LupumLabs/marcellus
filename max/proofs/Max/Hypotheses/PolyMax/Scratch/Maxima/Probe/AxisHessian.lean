import Mathlib

/-! # The planar Hessian on the line ab (claim A of `reports/Probe.txt`)

Sites `p_j = (ξ_j, η_j)` in the plane `z = 0` of space with charges `c_j`, and a point `(x, 0)` of
the line `ab` (the `x`-axis) that is not a site, at distances `r_j > 0`. The Hessian of
`1 / |X - p_j|` at `(x, 0, 0)` is `(3 d dᵀ - r_j² I) / r_j⁵` with `d = (x - ξ_j, -η_j, 0)`, so the
entries of the Hessian of `f = Σ c_j / |X - p_j|` there are

* `f_xx = Σ c_j (3 (x - ξ_j)² - r_j²) / r_j⁵`,
* `f_yy = Σ c_j (3 η_j² - r_j²) / r_j⁵`,

with `r_j² = (x - ξ_j)² + η_j²`. This file checks the algebra that follows (the derivatives
themselves are the standard formula, on paper in the report):

* `axis_identity`: `f_xx + 2 f_yy = 3 S`, `S = Σ c_j η_j² / r_j⁵`. For collinear sites this is
  `f_xx = -2 f_yy`, i.e. the Hessian `diag(2W, -W)` on the axis.
* `axis_nonneg`: if every site off the line has a positive charge (the negative charges sit on
  the line, as `a` and `b` do), then `S ≥ 0`, so `f_xx + 2 f_yy ≥ 0` on the line.
* `no_max_on_line`: hence `f_xx < 0` and `f_yy < 0` cannot both hold on the line: `f` has no
  point of the line ab with negative definite planar Hessian, in particular no nondegenerate
  local maximum there, and the counts `M₊` and `M₋` add up to `M`.
* `umbilic_collinear`: if the planar Hessian vanishes at a point of the line
  (`f_xx = f_yy = 0`), every site off the line has charge zero: a planar umbilic on the line ab
  forces a collinear configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.AxisHessian

open Finset

variable {n : ℕ} (ξ η c : Fin n → ℝ) (x : ℝ)

/-- Distance from `(x, 0)` to the site `j`. -/
noncomputable def dist (j : Fin n) : ℝ := Real.sqrt ((x - ξ j) ^ 2 + η j ^ 2)

/-- `f_xx` at `(x, 0)`. -/
noncomputable def fxx : ℝ :=
  ∑ j, c j * (3 * (x - ξ j) ^ 2 - dist ξ η x j ^ 2) / dist ξ η x j ^ 5

/-- `f_yy` at `(x, 0)`. -/
noncomputable def fyy : ℝ :=
  ∑ j, c j * (3 * η j ^ 2 - dist ξ η x j ^ 2) / dist ξ η x j ^ 5

/-- `S = Σ c_j η_j² / r_j⁵`. -/
noncomputable def sumS : ℝ := ∑ j, c j * η j ^ 2 / dist ξ η x j ^ 5

theorem axis_identity (h : ∀ j, 0 < dist ξ η x j) :
    fxx ξ η c x + 2 * fyy ξ η c x = 3 * sumS ξ η c x := by
  unfold fxx fyy sumS
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hd := h j
  have h2 : dist ξ η x j ^ 2 = (x - ξ j) ^ 2 + η j ^ 2 := by
    unfold dist
    rw [Real.sq_sqrt (by positivity)]
  have h5 : dist ξ η x j ^ 5 ≠ 0 := by positivity
  field_simp
  rw [h2]
  ring

theorem axis_nonneg (hpos : ∀ j, η j ≠ 0 → 0 ≤ c j) (h : ∀ j, 0 < dist ξ η x j) :
    0 ≤ sumS ξ η c x := by
  unfold sumS
  refine sum_nonneg fun j _ => ?_
  have hd := h j
  by_cases hη : η j = 0
  · simp [hη]
  · have := hpos j hη
    positivity

theorem no_max_on_line (hpos : ∀ j, η j ≠ 0 → 0 ≤ c j) (h : ∀ j, 0 < dist ξ η x j) :
    ¬ (fxx ξ η c x < 0 ∧ fyy ξ η c x < 0) := by
  rintro ⟨h1, h2⟩
  have e := axis_identity ξ η c x h
  have s := axis_nonneg ξ η c x hpos h
  linarith

theorem umbilic_collinear (hpos : ∀ j, η j ≠ 0 → 0 < c j) (h : ∀ j, 0 < dist ξ η x j)
    (h1 : fxx ξ η c x = 0) (h2 : fyy ξ η c x = 0) : ∀ j, η j = 0 := by
  have e := axis_identity ξ η c x h
  have hS : sumS ξ η c x = 0 := by linarith
  have hterm : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ c j * η j ^ 2 / dist ξ η x j ^ 5 := by
    intro j _
    have hd := h j
    by_cases hη : η j = 0
    · simp [hη]
    · have := hpos j hη
      positivity
  have hz := (sum_eq_zero_iff_of_nonneg hterm).1 hS
  intro j
  by_contra hη
  have hc := hpos j hη
  have hd := h j
  have := hz j (mem_univ j)
  have hpos' : 0 < c j * η j ^ 2 / dist ξ η x j ^ 5 := by
    have : 0 < η j ^ 2 := by positivity
    positivity
  linarith

end Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.AxisHessian
