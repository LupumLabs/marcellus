import Mathlib

/-! # The umbilic blow-up has at most one maximum (kernels)

Claim U of `reports/Probe.txt`. Near a point `b` where the background `f_b` (the potential
without the charge `-β` at `b`) has an umbilic critical point (gradient and planar Hessian
zero), the blow-up `ξ = β^{1/4} η` turns `f_b - β / |ξ - b|` into `g = r³ c(θ) - 1 / r` to leading
order, where `r³ c(θ)` is the cubic term of `f_b` at `b`, so `c(θ + π) = -c(θ)`. The critical points
of `g` lie on the rays of the critical angles of `c` with `c < 0`, at `3 |c| r⁴ = 1`; in polar
coordinates the Hessian there is `diag(12 r c, r c'')`, so a nondegenerate maximum is a local
maximum of `c` with a negative value. Two kernels are checked here:

- `radial_kernel`: the radial part, for `G(r) = r³ c - β / r`.
- `at_most_one_negative_max`: the combinatorics. A trigonometric polynomial with odd harmonics
  only (degree 3) has `2k ≤ 6` critical points, alternating maxima and minima; the antipodal
  map `θ ↦ θ + π` shifts the cyclic order by `k` places and changes the sign of the value, and it
  sends maxima to minima, so `k` is odd (`k = 1` or `3`). For `k = 3`, with values `v₀, …, v₅` in
  cyclic order, maxima at even places and `v_{i+3} = -v_i`, at most one maximum is negative. For
  `k = 1` there is one maximum.

The analytic steps (the polar form of the Hessian and the count of critical points of `c`) are
on paper in the report.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.Umbilic

/-- The radial profile `G(r) = r³ c - β / r` with `c < 0`, `β > 0`: at a critical point
(`3 c r² + β / r² = 0`) the second derivative `6 r c - 2 β / r³` equals `12 r c < 0`. -/
theorem radial_kernel (c β r : ℝ) (hc : c < 0) (hr : 0 < r)
    (hcrit : 3 * c * r ^ 2 + β / r ^ 2 = 0) :
    6 * r * c - 2 * β / r ^ 3 = 12 * r * c ∧ 6 * r * c - 2 * β / r ^ 3 < 0 := by
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hβ : β = -3 * c * r ^ 4 := by
    field_simp at hcrit
    nlinarith [hcrit]
  have h1 : 6 * r * c - 2 * β / r ^ 3 = 12 * r * c := by
    rw [hβ]
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  nlinarith

/-- Six critical values `v₀, …, v₅` in cyclic order with `v₃ = -v₀`, `v₄ = -v₁`, `v₅ = -v₂`
(antipodal values opposite), maxima at the even places, each above its two neighbours. -/
def Alternating6 (v0 v1 v2 : ℝ) : Prop :=
  v1 < v0 ∧ -v2 < v0 ∧ v1 < v2 ∧ -v0 < v2 ∧ -v0 < -v1 ∧ -v2 < -v1

/-- At most one of the three maxima `v₀`, `v₂`, `v₄ = -v₁` is negative. -/
theorem at_most_one_negative_max (v0 v1 v2 : ℝ) (h : Alternating6 v0 v1 v2) :
    ¬ (v0 < 0 ∧ v2 < 0) ∧ ¬ (v0 < 0 ∧ -v1 < 0) ∧ ¬ (v2 < 0 ∧ -v1 < 0) := by
  obtain ⟨h01, h05, h21, h23, h43, h45⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h0, h2⟩; linarith
  · rintro ⟨h0, h4⟩; linarith
  · rintro ⟨h2, h4⟩; linarith

/-- With four critical points (`k = 2`) the antipodal shift by two places would send the
maximum at place 0 to the maximum at place 2 with the opposite value; but a maximum lies above
both neighbouring minima, and the antipodal map sends minima to minima as well, so the values
`v₀ > v₁`, `v₂ > v₁`, `v₂ = -v₀`, `v₃ = -v₁`, `v₀ > v₃`, `v₂ > v₃` force `v₀ > |v₁|` and
`-v₀ > |v₁|`: impossible. So `k` is odd. -/
theorem no_four_alternating (v0 v1 : ℝ)
    (h : v1 < v0 ∧ v1 < -v0 ∧ -v1 < v0 ∧ -v1 < -v0) : False := by
  obtain ⟨h01, h21, h03, h23⟩ := h
  linarith

end Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.Umbilic
