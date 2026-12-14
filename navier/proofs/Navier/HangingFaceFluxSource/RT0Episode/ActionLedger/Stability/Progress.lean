import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Family

/-! # Progress coordinates: inverse stability and short chords

The progress of a forward path is `s = x₁ + x₂`, its slope `w = v₂/(v₁ + v₂)`. Norms on `Coord`
are the max norm; a Euclidean bound implies the same bound in the max norm.
* The slope map is `(1/m₀)`-Lipschitz on `{v ≥ 0, v₁ + v₂ ≥ m₀}`.
* If `s' ≥ m₀`, preimages of two progress functions move by at most the sup distance of the
  functions plus the target shift, over `m₀` (the report's 9.1).
* If moreover `v` is `D`-Lipschitz in time, `w` is `D/m₀²`-Lipschitz in progress (9.4).
* A `W`-Lipschitz function on an interval of length `ℓ` is within `Wℓ/2` of its mean. For a graph
  with `W`-Lipschitz slope that meets a curve `g` at both ends, the slope stays within `Wℓ/2`
  of the chord slope of `g` (9.5).
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

open PotentialLower (Coord)

noncomputable section

/-- The slope `v₂/(v₁ + v₂)` of a forward velocity. -/
def slopeOf (v : Coord) : ℝ := v.2 / (v.1 + v.2)

/-- S11. The slope map is `(1/m₀)`-Lipschitz on forward velocities with progress at least
`m₀`, in the max norm (hence also in the Euclidean norm). -/
theorem slope_lipschitz {m₀ : ℝ} (hm : 0 < m₀) {v w : Coord} (hv₁ : 0 ≤ v.1) (hv₂ : 0 ≤ v.2)
    (hv : m₀ ≤ v.1 + v.2) (hw : m₀ ≤ w.1 + w.2) :
    |slopeOf v - slopeOf w| ≤ ‖v - w‖ / m₀ := by
  have sv : 0 < v.1 + v.2 := hm.trans_le hv
  have sw : 0 < w.1 + w.2 := hm.trans_le hw
  have n₁ : |v.1 - w.1| ≤ ‖v - w‖ := by simp [Prod.norm_def]
  have n₂ : |v.2 - w.2| ≤ ‖v - w‖ := by simp [Prod.norm_def]
  have e : slopeOf v - slopeOf w =
      (v.2 * (w.1 - v.1) - v.1 * (w.2 - v.2)) / ((v.1 + v.2) * (w.1 + w.2)) := by
    unfold slopeOf
    field_simp
    ring
  have num : |v.2 * (w.1 - v.1) - v.1 * (w.2 - v.2)| ≤ (v.1 + v.2) * ‖v - w‖ := by
    have a₁ : |v.2 * (w.1 - v.1)| ≤ v.2 * ‖v - w‖ := by
      rw [abs_mul, abs_of_nonneg hv₂, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left n₁ hv₂
    have a₂ : |v.1 * (w.2 - v.2)| ≤ v.1 * ‖v - w‖ := by
      rw [abs_mul, abs_of_nonneg hv₁, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left n₂ hv₁
    calc _ ≤ |v.2 * (w.1 - v.1)| + |v.1 * (w.2 - v.2)| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [e, abs_div, abs_of_pos (mul_pos sv sw), div_le_div_iff₀ (mul_pos sv sw) hm]
  calc _ ≤ (v.1 + v.2) * ‖v - w‖ * m₀ := mul_le_mul_of_nonneg_right num hm.le
    _ ≤ (v.1 + v.2) * ‖v - w‖ * (w.1 + w.2) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg sv.le (norm_nonneg _))
    _ = _ := by ring

/-- A lower derivative bound gives a lower slope on an interval. -/
theorem grow_of_deriv {s s' : ℝ → ℝ} {a b m₀ : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt s (s' t) t) (hm : ∀ t ∈ Icc a b, m₀ ≤ s' t) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → m₀ * (y - x) ≤ s y - s x := by
  intro x hx y hy hxy
  have mono : MonotoneOn (fun t => s t - m₀ * t) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => ((hd t ht).sub ((hasDerivAt_id' t).const_mul m₀)).continuousAt
        |>.continuousWithinAt
    · exact fun t ht => ((hd t (interior_subset ht)).sub
        ((hasDerivAt_id' t).const_mul m₀)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [show (fun t => s t - m₀ * t) = s - fun y => m₀ * y from rfl,
        ((hd t (interior_subset ht)).sub ((hasDerivAt_id' t).const_mul m₀)).deriv]
      linarith [hm t (interior_subset ht)]
  have := mono hx hy hxy
  simp only at this
  linarith

/-- S11 (eq. 9.1). If `s` grows at rate at least `m₀ > 0` on `[a, b]`, then for any `σ` and
times `t₁, t₂ ∈ [a, b]`, `m₀ |t₁ - t₂| ≤ |s t₁ - σ t₂| + |σ t₂ - s t₂|`. With `s t₁ = u₁` and
`σ t₂ = u₂` this bounds the motion of the inverse by the target shift plus `‖s - σ‖∞`. -/
theorem inverse_stability {s σ : ℝ → ℝ} {a b m₀ : ℝ}
    (grow : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → m₀ * (y - x) ≤ s y - s x)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) :
    m₀ * |t₁ - t₂| ≤ |s t₁ - σ t₂| + |σ t₂ - s t₂| := by
  have tri : |s t₁ - s t₂| ≤ |s t₁ - σ t₂| + |σ t₂ - s t₂| := by
    calc |s t₁ - s t₂| = |(s t₁ - σ t₂) + (σ t₂ - s t₂)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have key : m₀ * |t₁ - t₂| ≤ |s t₁ - s t₂| := by
    rcases le_total t₁ t₂ with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      calc m₀ * -(t₁ - t₂) = m₀ * (t₂ - t₁) := by ring
        _ ≤ s t₂ - s t₁ := grow t₁ h₁ t₂ h₂ h
        _ ≤ |s t₂ - s t₁| := le_abs_self _
        _ = |s t₁ - s t₂| := abs_sub_comm _ _
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (grow t₂ h₂ t₁ h₁ h).trans (le_abs_self _)
  exact key.trans tri

/-- S11 (eq. 9.2). If `v t₁`, `u t₁`, `u t₂` have nonnegative rates with sum at least `m₀ > 0`
and `‖u t₁ - u t₂‖ ≤ D |t₁ - t₂|`, then
`|w(v t₁) - w(u t₂)| ≤ (‖v t₁ - u t₁‖ + D |t₁ - t₂|)/m₀`. -/
theorem slope_composed {v u : ℝ → Coord} {m₀ D t₁ t₂ : ℝ} (hm : 0 < m₀)
    (hv : 0 ≤ (v t₁).1 ∧ 0 ≤ (v t₁).2 ∧ m₀ ≤ (v t₁).1 + (v t₁).2)
    (hu₁ : 0 ≤ (u t₁).1 ∧ 0 ≤ (u t₁).2 ∧ m₀ ≤ (u t₁).1 + (u t₁).2)
    (hu₂ : 0 ≤ (u t₂).1 ∧ 0 ≤ (u t₂).2 ∧ m₀ ≤ (u t₂).1 + (u t₂).2)
    (lip : ‖u t₁ - u t₂‖ ≤ D * |t₁ - t₂|) :
    |slopeOf (v t₁) - slopeOf (u t₂)| ≤ (‖v t₁ - u t₁‖ + D * |t₁ - t₂|) / m₀ := by
  have a := slope_lipschitz hm hv.1 hv.2.1 hv.2.2 hu₁.2.2
  have b := slope_lipschitz hm hu₁.1 hu₁.2.1 hu₁.2.2 hu₂.2.2
  calc _ ≤ |slopeOf (v t₁) - slopeOf (u t₁)| + |slopeOf (u t₁) - slopeOf (u t₂)| :=
        abs_sub_le _ _ _
    _ ≤ ‖v t₁ - u t₁‖ / m₀ + ‖u t₁ - u t₂‖ / m₀ := add_le_add a b
    _ ≤ ‖v t₁ - u t₁‖ / m₀ + D * |t₁ - t₂| / m₀ := by gcongr
    _ = _ := by ring

/-- S10 (eq. 9.4). Let `v` be forward with progress rate at least `m₀ > 0` and `D`-Lipschitz on
`[a, b]` (`D ≥ 0`), and let the progress `σ` grow at rate at least `m₀` there. Then the slope is
`D/m₀²`-Lipschitz in progress: `|w(v t) - w(v t')| ≤ (D/m₀²) |σ t - σ t'|`. -/
theorem slope_progress_lipschitz {v : ℝ → Coord} {σ : ℝ → ℝ} {a b m₀ D : ℝ} (hm : 0 < m₀)
    (hD : 0 ≤ D)
    (forward : ∀ t ∈ Icc a b, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2 ∧ m₀ ≤ (v t).1 + (v t).2)
    (lip : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ‖v t - v t'‖ ≤ D * |t - t'|)
    (grow : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → m₀ * (y - x) ≤ σ y - σ x)
    {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
    |slopeOf (v t) - slopeOf (v t')| ≤ D / m₀ ^ 2 * |σ t - σ t'| := by
  have f := forward t ht
  have f' := forward t' ht'
  have s := slope_lipschitz hm f.1 f.2.1 f.2.2 f'.2.2
  have time : m₀ * |t - t'| ≤ |σ t - σ t'| := by
    have := inverse_stability (σ := σ) grow ht ht'
    simpa using this
  calc |slopeOf (v t) - slopeOf (v t')| ≤ ‖v t - v t'‖ / m₀ := s
    _ ≤ D * |t - t'| / m₀ := by gcongr; exact lip t ht t' ht'
    _ = D / m₀ ^ 2 * (m₀ * |t - t'|) := by field_simp
    _ ≤ D / m₀ ^ 2 * |σ t - σ t'| := by gcongr

/-- Under the hypotheses of `slope_progress_lipschitz`, the slope read along a map `τ` from
`[p, q]` into `[a, b]` with `σ (τ s) = s` is `D/m₀²`-Lipschitz on `[p, q]`. -/
theorem slope_along_inverse {v : ℝ → Coord} {σ τ : ℝ → ℝ} {a b m₀ D p q : ℝ} (hm : 0 < m₀)
    (hD : 0 ≤ D)
    (forward : ∀ t ∈ Icc a b, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2 ∧ m₀ ≤ (v t).1 + (v t).2)
    (lip : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ‖v t - v t'‖ ≤ D * |t - t'|)
    (grow : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → m₀ * (y - x) ≤ σ y - σ x)
    (inv : ∀ s ∈ Icc p q, τ s ∈ Icc a b ∧ σ (τ s) = s) :
    ∀ s ∈ Icc p q, ∀ s' ∈ Icc p q,
      |slopeOf (v (τ s)) - slopeOf (v (τ s'))| ≤ D / m₀ ^ 2 * |s - s'| := by
  intro s hs s' hs'
  have h := slope_progress_lipschitz hm hD forward lip grow (inv s hs).1 (inv s' hs').1
  rwa [(inv s hs).2, (inv s' hs').2] at h

/-- The report's constant: with `D = 24√2 L_G V²/λ`, `V² = (Λ/λ) R²` and `m₀² = (λ/Λ) R²`,
`D/m₀² = 24√2 L_G Λ²/λ³`, independent of `R > 0`. -/
theorem slope_constant {LG lam Lam R V m₀ D : ℝ} (hl : 0 < lam) (hL : 0 < Lam) (hR : 0 < R)
    (hD : D = 24 * Real.sqrt 2 * LG * V ^ 2 / lam) (hV : V ^ 2 = Lam / lam * R ^ 2)
    (hm : m₀ ^ 2 = lam / Lam * R ^ 2) :
    D / m₀ ^ 2 = 24 * Real.sqrt 2 * LG * Lam ^ 2 / lam ^ 3 := by
  rw [hD, hm, hV]
  field_simp

/-! ## Mean deviation and the chord slope -/

theorem integral_abs_sub {a d x : ℝ} (hx : x ∈ Icc a d) :
    ∫ y in a..d, |x - y| = ((x - a) ^ 2 + (d - x) ^ 2) / 2 := by
  have c : Continuous fun y : ℝ => |x - y| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable a x)
    (c.intervalIntegrable x d)]
  have l : ∫ y in a..x, |x - y| = ∫ y in a..x, (x - y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    exact abs_of_nonneg (by linarith [hy.2])
  have r : ∫ y in x..d, |x - y| = ∫ y in x..d, (y - x) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.2] at hy
    rw [abs_sub_comm]
    exact abs_of_nonneg (by linarith [hy.1])
  rw [l, r,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id,
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul]
  ring

/-- S10. A `W`-Lipschitz function on `[a, d]`, `a < d`, `W ≥ 0`, is within `W (d - a)/2` of its
mean at every point of `[a, d]`. -/
theorem mean_deviation {f : ℝ → ℝ} {a d W : ℝ} (had : a < d) (hW : 0 ≤ W)
    (lip : ∀ x ∈ Icc a d, ∀ y ∈ Icc a d, |f x - f y| ≤ W * |x - y|) {x : ℝ} (hx : x ∈ Icc a d) :
    |f x - (∫ y in a..d, f y) / (d - a)| ≤ W * (d - a) / 2 := by
  have hl : 0 < d - a := sub_pos.2 had
  have cont : ContinuousOn f (Icc a d) :=
    (LipschitzOnWith.of_dist_le_mul (K := W.toNNReal) fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hW]
      exact lip x hx y hy).continuousOn
  have hi : IntervalIntegrable f volume a d :=
    (cont.mono (by rw [uIcc_of_le had.le])).intervalIntegrable
  have key : |(d - a) * f x - ∫ y in a..d, f y| ≤ W * (d - a) ^ 2 / 2 := by
    have e : (d - a) * f x - ∫ y in a..d, f y = ∫ y in a..d, (f x - f y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
        intervalIntegral.integral_const,
        smul_eq_mul]
    rw [e]
    calc |∫ y in a..d, (f x - f y)| ≤ ∫ y in a..d, |f x - f y| :=
          intervalIntegral.abs_integral_le_integral_abs had.le
      _ ≤ ∫ y in a..d, W * |x - y| := by
          refine intervalIntegral.integral_mono_on had.le ?_ ?_ fun y hy => lip x hx y hy
          · exact ((intervalIntegrable_const).sub hi).abs
          · exact (continuous_const.mul (by fun_prop : Continuous fun y : ℝ => |x - y|))
              |>.intervalIntegrable _ _
      _ = W * (((x - a) ^ 2 + (d - x) ^ 2) / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_abs_sub hx]
      _ ≤ W * (d - a) ^ 2 / 2 := by
          have : (x - a) ^ 2 + (d - x) ^ 2 ≤ (d - a) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]
          nlinarith
  have e : f x - (∫ y in a..d, f y) / (d - a) = ((d - a) * f x - ∫ y in a..d, f y) / (d - a) := by
    field_simp
  rw [e, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  nlinarith

/-- S10 (eq. 9.5), graph form. Let `y` have slope `w` on `[a, d]`, `a < d`, with `w`
`W`-Lipschitz there, `W ≥ 0`, and meet a curve `g` at both ends. Then at every point the slope
is within `W (d - a)/2` of the chord slope of `g`; for any reference slope `μ`, within
`W (d - a)/2 + |chord - μ|` of `μ`. -/
theorem chord_slope {y w g : ℝ → ℝ} {a d W μ : ℝ} (had : a < d) (hW : 0 ≤ W)
    (hy : ∀ x ∈ Icc a d, HasDerivAt y (w x) x)
    (lip : ∀ x ∈ Icc a d, ∀ x' ∈ Icc a d, |w x - w x'| ≤ W * |x - x'|)
    (ha : y a = g a) (hd : y d = g d) {x : ℝ} (hx : x ∈ Icc a d) :
    |w x - (g d - g a) / (d - a)| ≤ W * (d - a) / 2 ∧
      |w x - μ| ≤ W * (d - a) / 2 + |(g d - g a) / (d - a) - μ| := by
  have cont : ContinuousOn w (Icc a d) :=
    (LipschitzOnWith.of_dist_le_mul (K := W.toNNReal) fun x hx x' hx' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hW]
      exact lip x hx x' hx').continuousOn
  have ftc : ∫ x in a..d, w x = g d - g a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hy x (by rwa [uIcc_of_le had.le] at hx))
      ((cont.mono (by rw [uIcc_of_le had.le])).intervalIntegrable), ha, hd]
  have m := mean_deviation had hW lip hx
  rw [ftc] at m
  refine ⟨m, ?_⟩
  calc |w x - μ| = |(w x - (g d - g a) / (d - a)) + ((g d - g a) / (d - a) - μ)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
