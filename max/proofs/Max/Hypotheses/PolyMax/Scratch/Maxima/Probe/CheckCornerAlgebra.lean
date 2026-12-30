import Mathlib
import Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.AxisHessian
import Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.Umbilic

/-! # The corner model: a maximum, the side identity, and instances (verifier)

Written by the verifier of `reports/Probe.txt` (claims VC1, VC4, VU, VA of
`reports/ProbeCheck.txt`). The corner model of the report (section 3.3) is

  `g = c₁ (x³ - (3/2) x y²) + a₄ (x⁴/24 - x² y²/8 + y⁴/64)`
  `    + (h₁ x² + 2 h₂ x y + h₃ y²) / 2 + l₁ x + l₂ y - 1 / r`,  `r = √(x² + y²)`,

with `s₀ = h₁ + 2 h₃ ≥ 0`. Its gradient and planar Hessian are written out below (the
derivatives of the polynomial part and the standard formulas `∇(-1/r) = ξ / r³`,
`Hess(-1/r) = (I - 3 ξ ξᵀ / r²) / r³` are on paper); this file checks the algebra:

* `side_identity`: `g_y = -y (g_xx + g_yy) + (h₂ x + s₀ y + l₂)`, the model form of the side
  identity `f_y = Y - W y` (the planar trace is `-G_zz` of the harmonic extension).
* `axis_trace`: on `y = 0`, `g_xx + 2 g_yy = s₀`.
* `no_max_of_even`: with `h₂ = l₂ = 0` (no odd terms) and `s₀ ≥ 0` the model has no point with
  `g_y = 0`, `g_xx < 0`, `g_yy < 0`: no maximum.
* `corner_max`: with `c₁ = 1`, `a₄ = 0`, `h = (-2, 3, 1)` (so `s₀ = 0`), `l = (-3/2, -2)` the
  point `(0, 1)` has zero gradient and Hessian `-I`: a nondegenerate local maximum. This refutes
  the conjecture C1 of the report as stated (odd terms `h₂`, `l₂` free).
* `quartic_profile`, `quartic_profile_min`: the profile of claim U'.
* instances of the hypotheses of `AxisHessian.umbilic_collinear` and `Umbilic.Alternating6`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckCornerAlgebra

/-- Parameters of the corner model. -/
structure Corner where
  c1 : ℝ
  a4 : ℝ
  h1 : ℝ
  h2 : ℝ
  h3 : ℝ
  l1 : ℝ
  l2 : ℝ

variable (P : Corner) (x y : ℝ)

/-- `r = √(x² + y²)`. -/
noncomputable def rad : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

/-- `g_x`. -/
noncomputable def gx : ℝ :=
  P.c1 * (3 * x ^ 2 - 3 / 2 * y ^ 2) + P.a4 * (x ^ 3 / 6 - x * y ^ 2 / 4) + P.h1 * x + P.h2 * y
    + P.l1 + x / rad x y ^ 3

/-- `g_y`. -/
noncomputable def gy : ℝ :=
  -3 * P.c1 * x * y + P.a4 * (-x ^ 2 * y / 4 + y ^ 3 / 16) + P.h2 * x + P.h3 * y + P.l2
    + y / rad x y ^ 3

/-- `g_xx`. -/
noncomputable def gxx : ℝ :=
  6 * P.c1 * x + P.a4 * (x ^ 2 / 2 - y ^ 2 / 4) + P.h1
    + (1 / rad x y ^ 3 - 3 * x ^ 2 / rad x y ^ 5)

/-- `g_xy`. -/
noncomputable def gxy : ℝ :=
  -3 * P.c1 * y - P.a4 * x * y / 2 + P.h2 - 3 * x * y / rad x y ^ 5

/-- `g_yy`. -/
noncomputable def gyy : ℝ :=
  -3 * P.c1 * x + P.a4 * (-x ^ 2 / 4 + 3 * y ^ 2 / 16) + P.h3
    + (1 / rad x y ^ 3 - 3 * y ^ 2 / rad x y ^ 5)

theorem rad_sq : rad x y ^ 2 = x ^ 2 + y ^ 2 := by
  unfold rad; rw [Real.sq_sqrt (by positivity)]

theorem side_identity (hr : 0 < rad x y) :
    gy P x y = -y * (gxx P x y + gyy P x y) + (P.h2 * x + (P.h1 + 2 * P.h3) * y + P.l2) := by
  have h2 := rad_sq x y
  have h5 : rad x y ^ 5 = rad x y ^ 3 * (x ^ 2 + y ^ 2) := by rw [← h2]; ring
  unfold gy gxx gyy
  rw [h5]
  have h3 : rad x y ^ 3 ≠ 0 := by positivity
  have hs : x ^ 2 + y ^ 2 ≠ 0 := by rw [← h2]; positivity
  field_simp
  ring

theorem axis_trace (hr : 0 < rad x 0) :
    gxx P x 0 + 2 * gyy P x 0 = P.h1 + 2 * P.h3 := by
  have h2 := rad_sq x 0
  have h5 : rad x 0 ^ 5 = rad x 0 ^ 3 * x ^ 2 := by
    have e : rad x 0 ^ 5 = rad x 0 ^ 3 * rad x 0 ^ 2 := by ring
    rw [e, h2]; ring
  unfold gxx gyy
  rw [h5]
  have h3 : rad x 0 ^ 3 ≠ 0 := by positivity
  have hx : x ^ 2 ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + 0 ^ 2 := by rw [← h2]; positivity
    simpa using this.ne'
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; ring)
  field_simp
  ring

theorem no_max_of_even (hr : 0 < rad x y) (h2 : P.h2 = 0) (hl : P.l2 = 0)
    (hs : 0 ≤ P.h1 + 2 * P.h3) :
    ¬ (gy P x y = 0 ∧ gxx P x y < 0 ∧ gyy P x y < 0) := by
  rintro ⟨hg, hxx, hyy⟩
  by_cases hy : y = 0
  · subst hy
    have := axis_trace P x hr
    linarith
  · have e := side_identity P x y hr
    rw [h2, hl, hg] at e
    have ht : gxx P x y + gyy P x y = P.h1 + 2 * P.h3 := by
      have : y * (gxx P x y + gyy P x y - (P.h1 + 2 * P.h3)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hy
      · linarith
    linarith

/-- The explicit corner model of `corner_max`. -/
noncomputable def ex : Corner := { c1 := 1, a4 := 0, h1 := -2, h2 := 3, h3 := 1, l1 := -3 / 2, l2 := -2 }

theorem corner_max :
    ex.h1 + 2 * ex.h3 = 0 ∧ gx ex 0 1 = 0 ∧ gy ex 0 1 = 0 ∧ gxx ex 0 1 = -1 ∧
      gxy ex 0 1 = 0 ∧ gyy ex 0 1 = -1 := by
  have hr : rad 0 1 = 1 := by unfold rad; norm_num
  refine ⟨by norm_num [ex], ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [gx, gy, gxx, gxy, gyy, hr, ex] <;> norm_num

/-- The quartic profile of claim U': with `u = cos² θ`, `sin² θ = 1 - u`. -/
theorem quartic_profile (u : ℝ) :
    u ^ 2 / 24 - u * (1 - u) / 8 + (1 - u) ^ 2 / 64 = 35 / 192 * u ^ 2 - 5 / 32 * u + 1 / 64 := by
  ring

theorem quartic_profile_min (u : ℝ) :
    -1 / 56 ≤ 35 / 192 * u ^ 2 - 5 / 32 * u + 1 / 64 ∧
      35 / 192 * (3 / 7 : ℝ) ^ 2 - 5 / 32 * (3 / 7) + 1 / 64 = -1 / 56 := by
  constructor
  · nlinarith [sq_nonneg (u - 3 / 7)]
  · norm_num

open AxisHessian in
/-- An instance of every hypothesis of `AxisHessian.umbilic_collinear` (and of
`axis_identity`, `no_max_on_line`): sites `(-1, 0)` with charge `1` and `(2, 0)` with charge
`-8`, the point `x = 0`, where `f_xx = f_yy = 0`. -/
theorem umbilic_instance :
    let ξ : Fin 2 → ℝ := ![-1, 2]
    let η : Fin 2 → ℝ := ![0, 0]
    let c : Fin 2 → ℝ := ![1, -8]
    (∀ j, η j ≠ 0 → 0 < c j) ∧ (∀ j, 0 < AxisHessian.dist ξ η 0 j) ∧
      fxx ξ η c 0 = 0 ∧ fyy ξ η c 0 = 0 := by
  intro ξ η c
  have d0 : AxisHessian.dist ξ η 0 0 = 1 := by
    simp [AxisHessian.dist, ξ, η]
  have d1 : AxisHessian.dist ξ η 0 1 = 2 := by
    simp only [AxisHessian.dist, ξ, η]
    rw [show ((0 : ℝ) - ![-1, 2] 1) ^ 2 + ![(0 : ℝ), 0] 1 ^ 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨fun j hj => by fin_cases j <;> simp [η] at hj, fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta]; rw [d0]; norm_num
    · simp only [Fin.mk_one]; rw [d1]; norm_num
  · simp only [fxx, Fin.sum_univ_two, d0, d1]
    simp [ξ, c]; norm_num
  · simp only [fyy, Fin.sum_univ_two, d0, d1]
    simp [η, c]; norm_num

/-- `cos 3θ` (values `1, -1, 1, -1, 1, -1` at `θ = kπ/3`) satisfies `Umbilic.Alternating6`. -/
theorem alternating_instance : Umbilic.Alternating6 1 (-1) 1 := by
  unfold Umbilic.Alternating6; norm_num

/-- An instance of the hypotheses of `Umbilic.radial_kernel`: `c = -1`, `β = 3`, `r = 1`. -/
theorem radial_instance : (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ 3 * (-1) * (1 : ℝ) ^ 2 + 3 / 1 ^ 2 = 0 := by
  norm_num

end Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckCornerAlgebra
