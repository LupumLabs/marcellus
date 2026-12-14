import Max.Frontiers.PositivityCover
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Controls for the maximum-norm charts and the division by the radius

Closed charts. With `|u| < 1` in place of `|u| ≤ 1`, no chart reaches the corner pair
`(s, s + (1, 1))`, for every `s` (`corner_needs_closed`), so the closed chart domains are needed for
the ties. Without `|u| ≤ 1` the displacement leaves the sector: the east chart with `r = 1` and
`u = 2` gives `(1, 2)`, outside the east sector and of radius `2` (`mem_dir_needs_bound`). Without
`0 ≤ r` the east chart with `r = -1` reaches the displacement `(-1, 0)`, outside the east sector
(`chart_needs_nonneg`). On the fiber `r = 0` the chart does not determine `u`
(`chart_zero_not_injective`), so `chart_injective` needs `r ≠ 0` for `u`.

Eight boxes. The pair `s = (1/4, 1/2)`, `t = (3/4, 1/2)` is the image of `(1, 0, a₁, 1/2)` in the
box `(false, false, false)` for every real `a₁` (`degenerate_pair`): the interval of `s.1` has
length zero, so a version that recovers `a₁` by dividing by that length, or that asserts the box map
is injective, fails there, while `boxMap_surj` still covers the pair. Without the sign split of the
free coordinate, the positive slot with `w = R u / 2`, `R = 1`, `u = -1` and `a = 0` gives
`t = -1/4`, outside `[1/4, 3/4]` (`unsplit_leaves`).

A degenerate normal part. `quartic` lists the homogeneous components of `d.1^2 + d.2^4` in the
displacement: `d.1^2` of degree `2`, zero of degree `3`, `d.2^4` of degree `4` (`quartic_sum`,
`quartic_homogeneous`), so `K = 2`. On the north chart the quotient after division by `r^2` is
`u^2 + r^2` at every base point (`quartic_north`), so `d.1^2 + d.2^4 = r^2 (u^2 + r^2)` there
(`quartic_radial`). It vanishes at `(r, u) = (0, 0)`, the vertical direction, so for every base
point and every `m > 0` the quotient is not at least `m` on the closed north chart
(`quartic_no_margin`). The power `2` is the largest: along the corner direction the value
`r^2 + r^4` is not bounded by `C r^3` on `0 < r ≤ 1` for any real `C` (`quartic_not_cubic`).

A vanishing denominator. `denEx r u = r u^2 / (u^2 + r^2)` satisfies `|denEx r u| ≤ r` for `r ≥ 0`
(`denEx_le`), yet its quotient by `r`, `u^2 / (u^2 + r^2)` for `r > 0` (`denEx_div`), has no limit
at `(r, u) = (0, 0)` from `r > 0` (`denEx_no_limit`): a bound `O(r)` alone does not give a regular
quotient when the denominator vanishes on `r = 0`.
-/

namespace Max.PositivityCoverControls

open Max.PositivityCover Max.PositivityCover.Sector

set_option autoImplicit false

/-! ## Closed charts -/

/-- With `|u| < 1` no chart reaches `(s, s + (1, 1))`. -/
theorem corner_needs_closed (s : ℝ × ℝ) (σ : Sector) {r u : ℝ} (hr : 0 ≤ r) (hu : |u| < 1) :
    σ.chart s r u ≠ (s, s + (1, 1)) := by
  intro h
  simp only [chart, Prod.mk.injEq, true_and] at h
  have hd : r • σ.dir u = (1, 1) := add_left_cancel h
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  cases σ <;> simp only [dir, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hd <;>
    obtain ⟨h1, h2⟩ := hd <;> nlinarith

/-- Without `|u| ≤ 1`: `(1, 2)` is outside the east sector and has radius `2`. -/
theorem mem_dir_needs_bound :
    ¬ east.Mem ((1 : ℝ) • east.dir 2) ∧ rad ((1 : ℝ) • east.dir 2) = 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [Mem, lead, free, dir, Prod.smul_mk, smul_eq_mul] at h
    linarith [h.1]
  · simp [rad, dir]

/-- Without `0 ≤ r`: the east chart with `r = -1` reaches the displacement `(-1, 0)`, outside the
east sector. -/
theorem chart_needs_nonneg (s : ℝ × ℝ) :
    east.chart s (-1) 0 = (s, s + (-1, 0)) ∧ ¬ east.Mem (-1, 0) := by
  refine ⟨by simp [chart, dir], fun h => ?_⟩
  simp only [Mem, lead, free] at h
  linarith [h.1]

/-- On the fiber `r = 0` the chart does not determine `u`. -/
theorem chart_zero_not_injective (σ : Sector) (s : ℝ × ℝ) : σ.chart s 0 0 = σ.chart s 0 1 := by
  rw [chart_zero, chart_zero]

/-! ## Eight boxes -/

/-- The pair `s = (1/4, 1/2)`, `t = (3/4, 1/2)` is the image of `(R, v, a₁, a₂) = (1, 0, a₁, 1/2)`
in the box `(false, false, false)` for every real `a₁`: the interval of `s.1` has length zero, so
the box map is not injective there and `a₁` cannot be recovered by dividing by that length. -/
theorem degenerate_pair (a₁ : ℝ) :
    boxMap false false false 1 0 a₁ (1 / 2) = ((1 / 4, 1 / 2), (3 / 4, 1 / 2)) := by
  simp only [boxMap, slot, Bool.false_eq_true, if_false, Prod.mk.injEq]
  norm_num

/-- Without the sign split of the free coordinate, `slot false (R * u / 2)` with `R = 1`,
`u = -1` and `a = 0` gives `t = -1/4`, outside `[1/4, 3/4]`. -/
theorem unsplit_leaves :
    slot false (1 * (-1) / 2) 0 = (1 / 4, -1 / 4) ∧ ¬ InK (-1 / 4) := by
  refine ⟨by norm_num [slot], fun h => ?_⟩
  norm_num [InK] at h

/-! ## A degenerate normal part -/

/-- The homogeneous components of `d.1^2 + d.2^4`: `d.1^2`, `0`, `d.2^4`, then `0`. -/
def quartic : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ
  | 0, _, d => d.1 ^ 2
  | 2, _, d => d.2 ^ 4
  | _, _, _ => 0

theorem quartic_sum (s d : ℝ × ℝ) :
    ∑ k ∈ Finset.range 3, quartic k s d = d.1 ^ 2 + d.2 ^ 4 := by
  simp [Finset.sum_range_succ, quartic]

theorem quartic_homogeneous (s : ℝ × ℝ) : ∀ k ≤ 2, Homogeneous (2 + k) (quartic k s) := by
  intro k hk c d
  interval_cases k <;> simp [quartic, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem quartic_north (s : ℝ × ℝ) (r u : ℝ) :
    quotient 2 quartic s r (north.dir u) = u ^ 2 + r ^ 2 := by
  simp [quotient, Finset.sum_range_succ, quartic, dir]

theorem quartic_radial (s : ℝ × ℝ) (r u : ℝ) :
    (r * u) ^ 2 + r ^ 4 = r ^ 2 * (u ^ 2 + r ^ 2) := by
  have := radial_division (quartic_homogeneous s) north r u
  rw [quartic_sum, quartic_north] at this
  simpa [dir] using this

theorem quartic_no_margin (s : ℝ × ℝ) {m : ℝ} (hm : 0 < m) :
    ¬ ∀ r u, 0 ≤ r → |u| ≤ 1 → m ≤ quotient 2 quartic s r (north.dir u) := by
  intro h
  have := h 0 0 le_rfl (by simp)
  rw [quartic_north] at this
  norm_num at this
  linarith

theorem quartic_not_cubic (s : ℝ × ℝ) :
    ¬ ∃ C : ℝ, ∀ r, 0 < r → r ≤ 1 →
      ∑ k ∈ Finset.range 3, quartic k s (r • north.dir 1) ≤ C * r ^ 3 := by
  rintro ⟨C, hC⟩
  set r : ℝ := 1 / (2 * (|C| + 1)) with hrdef
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hrdef, div_le_one (by positivity)]
    linarith
  have hCr : |C| * r ≤ 1 / 2 := by
    rw [hrdef, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h := hC r hr hr1
  rw [quartic_sum] at h
  simp only [dir, Prod.smul_mk, smul_eq_mul, mul_one] at h
  have hle : C * r ^ 3 ≤ |C| * r * r ^ 2 := by
    have := le_abs_self C
    have : 0 ≤ r ^ 3 := by positivity
    nlinarith
  have : r ^ 2 + r ^ 4 ≤ r ^ 2 / 2 := by
    have : |C| * r * r ^ 2 ≤ 1 / 2 * r ^ 2 := by
      apply mul_le_mul_of_nonneg_right hCr (by positivity)
    linarith
  have : 0 < r ^ 2 := by positivity
  nlinarith

/-! ## A vanishing denominator -/

/-- `r u^2 / (u^2 + r^2)`, with the value `0` at `(0, 0)`. -/
noncomputable def denEx (r u : ℝ) : ℝ := r * u ^ 2 / (u ^ 2 + r ^ 2)

theorem denEx_le {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : |denEx r u| ≤ r := by
  unfold denEx
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg r)) with h | h
  · rw [← h, div_zero, abs_zero]
    exact hr
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ h]
    nlinarith [sq_nonneg r, sq_nonneg u]

theorem denEx_div {r : ℝ} (hr : 0 < r) (u : ℝ) : denEx r u / r = u ^ 2 / (u ^ 2 + r ^ 2) := by
  unfold denEx
  field_simp

theorem denEx_no_limit :
    ¬ ∃ c : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ r u, 0 < r → r < δ → |u| < δ → |denEx r u / r - c| < ε := by
  rintro ⟨c, hc⟩
  obtain ⟨δ, hδ, h⟩ := hc (1 / 4) (by norm_num)
  have h1 := h (δ / 2) 0 (by positivity) (by linarith) (by simpa using hδ)
  have h2 := h (δ / 2) (δ / 2) (by positivity) (by linarith)
    (by rw [abs_of_pos (by positivity)]; linarith)
  rw [denEx_div (by positivity)] at h1 h2
  have e2 : (δ / 2) ^ 2 / ((δ / 2) ^ 2 + (δ / 2) ^ 2) = 1 / 2 := by
    field_simp
    ring
  rw [e2] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
    zero_sub, abs_neg] at h1
  have := abs_lt.1 h1
  have := abs_lt.1 h2
  linarith

end Max.PositivityCoverControls

/-- info: 'Max.PositivityCoverControls.corner_needs_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCoverControls.corner_needs_closed

/-- info: 'Max.PositivityCoverControls.degenerate_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCoverControls.degenerate_pair

/-- info: 'Max.PositivityCoverControls.quartic_no_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCoverControls.quartic_no_margin

/-- info: 'Max.PositivityCoverControls.quartic_not_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCoverControls.quartic_not_cubic

/-- info: 'Max.PositivityCoverControls.denEx_no_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCoverControls.denEx_no_limit
