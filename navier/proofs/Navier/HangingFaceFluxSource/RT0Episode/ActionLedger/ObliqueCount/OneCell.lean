import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Clamp
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Lower

/-! # One cell, three regimes, a terminal vertical run (X3)

The landed one-sided class: progress `x = x₁ ∈ [0, 1]`, slope `u = dx₂/dx₁ ≥ 0`, metric
`G = S/(1 + x₁)`, `S = [[1, r], [r, 1]]`, `r = 24/25`, so `a = c = 1/(1 + x)`, `b = r/(1 + x)`,
momentum `s = 1/√2`. On `[0, 1)` the landed calibrated slope (`Slope.slope`) is
`max(0, -24/25 + (7/25) √((1 + x)/(1 - x)))`; it vanishes exactly on `[0, 527/625]` (horizontal
stop up to `2r² - 1`) and is positive on `(527/625, 1)` (free arc). It is unbounded at `x = 1`
but integrable: `u ≤ (7/25) √2 (1 - x)^(-1/2)` on the free arc gives
`∫₀¹ u ≤ 196/625 < (7/25)(1 + π/2) < 1`. So the ordinate gained before `x = 1` is below one,
and the remainder is a vertical run at `x = 1`, the only place where a vertical velocity meets
the calibration with equality: `s ≤ √c(x)` on `[0, 1]`, with equality exactly at `x = 1`.

What the landed route theory lacks here. `Route.Admissible.below` asks `s² < c` on all of
`[0, 1]`, but `s² = c(1)`; so `Route.Admissible.route_spec`, `Route.Admissible.unique` and
`Route.rise_continuousOn` do not apply. `route_spec` also needs unit rise with no vertical piece.
At `x = 1` the landed `Slope.cost` evaluates the root with `√(c - s²) = 0`, giving `1/√2`, not
the infimum `r/√2` of `F - su`, which is not attained; a calibration through `calibration_length`
needs that continuous extension. The minimizer statement with the vertical run is not formalized.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

open StopCalibration StopCalibration.Slope

noncomputable section

namespace OneCell

def a (x : ℝ) : ℝ := 1 / (1 + x)

def b (x : ℝ) : ℝ := 24 / 25 / (1 + x)

def c (x : ℝ) : ℝ := 1 / (1 + x)

def s : ℝ := 1 / Real.sqrt 2

/-- The landed calibrated slope. -/
def u (x : ℝ) : ℝ := Slope.slope (a x) (b x) (c x) s

theorem s_sq : s ^ 2 = 1 / 2 := by
  rw [s, div_pow, Real.sq_sqrt (by norm_num), one_pow]

theorem s_pos : 0 < s := by
  unfold s
  positivity

theorem s_eq : s = Real.sqrt (1 / 2) := by
  rw [s, one_div, one_div, Real.sqrt_inv]

theorem elliptic {x : ℝ} (hx : 0 ≤ x) : Elliptic (a x) (b x) (c x) := by
  have h : 0 < 1 + x := by linarith
  refine ⟨by unfold a; positivity, ?_⟩
  unfold a b c
  rw [div_pow, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1 + x)]

theorem sq_lt_c {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : s ^ 2 < c x := by
  rw [s_sq]
  unfold c
  rw [div_lt_div_iff₀ (by norm_num) (by linarith [hx.1])]
  linarith [hx.2]

theorem le_div_sqrt_iff {X Y k : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hk : 0 ≤ k) :
    k ≤ Y / Real.sqrt X ↔ k ^ 2 * X ≤ Y ^ 2 := by
  rw [← not_lt, div_sqrt_lt_iff hX hY hk, not_lt]

/-- The stop: `u = 0` exactly on `[0, 527/625]` within `[0, 1)`. -/
theorem u_eq_zero_iff {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : u x = 0 ↔ x ≤ 527 / 625 := by
  have h : 0 < 1 + x := by linarith [hx.1]
  have hb : 0 ≤ b x := by unfold b; positivity
  rw [u, (elliptic hx.1).slope_eq_zero_iff (sq_lt_c hx), threshold_eq,
    le_div_sqrt_iff (elliptic hx.1).pos hb s_pos.le, s_sq, ← sub_nonneg]
  have e : b x ^ 2 - 1 / 2 * a x = (527 / 625 - x) / (2 * (1 + x) ^ 2) := by
    unfold a b
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]

/-- The free arc: `u > 0` on `(527/625, 1)`. -/
theorem u_pos {x : ℝ} (hx : x ∈ Ioo (527 / 625 : ℝ) 1) : 0 < u x := by
  have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  refine lt_of_le_of_ne (le_max_left _ _) fun e => ?_
  have := (u_eq_zero_iff hx').1 e.symm
  linarith [hx.1]

/-- The landed root in closed form on `[0, 1)`. -/
theorem root_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    root (a x) (b x) (c x) s = -(24 / 25) + 7 / 25 * Real.sqrt ((1 + x) / (1 - x)) := by
  have h₁ : 0 < 1 + x := by linarith [hx.1]
  have h₂ : 0 < 1 - x := by linarith [hx.2]
  have det : 0 < a x * c x - b x ^ 2 := by linarith [(elliptic hx.1).det]
  have gap : 0 < c x - s ^ 2 := by linarith [sq_lt_c hx]
  have first : -b x / c x = -(24 / 25) := by
    unfold b c
    field_simp
  set T := s * Real.sqrt (a x * c x - b x ^ 2) / (c x * Real.sqrt (c x - s ^ 2))
  have hc : 0 < c x := by unfold c; positivity
  have T0 : 0 ≤ T := div_nonneg (mul_nonneg s_pos.le (Real.sqrt_nonneg _))
    (mul_nonneg hc.le (Real.sqrt_nonneg _))
  have n₁ : 1 + x ≠ 0 := h₁.ne'
  have n₂ : 1 - x ≠ 0 := h₂.ne'
  have T2 : T ^ 2 = 49 / 625 * ((1 + x) / (1 - x)) := by
    simp only [T]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt det.le, Real.sq_sqrt gap.le, s_sq]
    unfold a b c
    field_simp
    linear_combination 30625 * mul_inv_cancel₀ n₂
  have R0 : 0 ≤ 7 / 25 * Real.sqrt ((1 + x) / (1 - x)) := by positivity
  have R2 : (7 / 25 * Real.sqrt ((1 + x) / (1 - x))) ^ 2 = 49 / 625 * ((1 + x) / (1 - x)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have : T = 7 / 25 * Real.sqrt ((1 + x) / (1 - x)) :=
    (pow_left_inj₀ T0 R0 two_ne_zero).1 (T2.trans R2.symm)
  rw [root, show -b x / c x + s * Real.sqrt (a x * c x - b x ^ 2) /
    (c x * Real.sqrt (c x - s ^ 2)) = -b x / c x + T from rfl, first, this]

theorem u_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    u x = max 0 (-(24 / 25) + 7 / 25 * Real.sqrt ((1 + x) / (1 - x))) := by
  simp only [u, StopCalibration.Slope.slope, root_eq hx]

/-! ## The ordinate gained before `x = 1` -/

/-- The integrable majorant `(7/25) √2 (1 - x)^(-1/2)`. -/
def g (x : ℝ) : ℝ := 7 / 25 * Real.sqrt 2 * (1 - x) ^ (-(1 / 2 : ℝ))

theorem u_le_g {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : u x ≤ g x := by
  have h₂ : 0 < 1 - x := by linarith [hx.2]
  rw [u_eq hx, g, Real.rpow_neg h₂.le, ← Real.sqrt_eq_rpow]
  refine max_le (by positivity) ?_
  have mono : Real.sqrt ((1 + x) / (1 - x)) ≤ Real.sqrt 2 * (Real.sqrt (1 - x))⁻¹ := by
    rw [← div_eq_mul_inv, ← Real.sqrt_div' _ h₂.le]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [hx.2]) h₂.le)
  nlinarith [Real.sqrt_nonneg ((1 + x) / (1 - x))]

theorem g_integrable : IntervalIntegrable g volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
    (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
  simp only [sub_self, sub_zero] at h
  exact h.const_mul _

/-- The majorant over the free arc: `∫_{527/625}^1 g = (7/25) √2 · 2 √(98/625) = 196/625`. -/
theorem integral_g : ∫ x in (527 / 625 : ℝ)..1, g x = 196 / 625 := by
  have e := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
    (a := 527 / 625) (b := 1) 1
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 527 / 625 = 98 / 625 by norm_num] at e
  rw [show (fun x => g x) = fun x => 7 / 25 * Real.sqrt 2 * (1 - x) ^ (-(1 / 2 : ℝ)) from rfl,
    intervalIntegral.integral_const_mul, e, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  have key : Real.sqrt 2 * Real.sqrt (98 / 625) = 14 / 25 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (98 / 625) = (14 / 25) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [sub_zero, div_div_eq_mul_div, div_one]
  linear_combination 14 / 25 * key

theorem u_continuousOn : ContinuousOn u (Ico 0 1) := by
  have f : ContinuousOn (fun x : ℝ => max 0 (-(24 / 25) + 7 / 25 *
      Real.sqrt ((1 + x) / (1 - x)))) (Ico 0 1) :=
    ContinuousOn.sup continuousOn_const (continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.add continuousOn_id).div
        (continuousOn_const.sub continuousOn_id) fun x hx => by linarith [hx.2]))))
  exact f.congr fun x hx => u_eq hx

theorem u_integrable : IntervalIntegrable u volume 0 1 := by
  refine g_integrable.mono_fun' ?_ ?_
  · rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (u_continuousOn.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with x hx hne
    have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact u_le_g hx'

/-- The ordinate gained before `x = 1`: `u = 0` on `[0, 527/625]` and `u ≤ g` after, so
`∫₀¹ u ≤ 196/625 < (7/25)(1 + π/2) < 1`. -/
theorem rise_lt : ∫ x in (0 : ℝ)..1, u x ≤ 196 / 625 ∧
    (196 / 625 : ℝ) < 7 / 25 * (1 + Real.pi / 2) ∧ 7 / 25 * (1 + Real.pi / 2) < 1 := by
  have sub₁ : uIcc (0 : ℝ) (527 / 625) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have sub₂ : uIcc (527 / 625 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have stop : ∫ x in (0 : ℝ)..527 / 625, u x = 0 := by
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num)] at hx
    exact (u_eq_zero_iff ⟨hx.1, by linarith [hx.2]⟩).2 hx.2
  have free : ∫ x in (527 / 625 : ℝ)..1, u x ≤ 196 / 625 := by
    rw [← integral_g]
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) (u_integrable.mono_set sub₂)
      (g_integrable.mono_set sub₂) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with x hx hne
    exact u_le_g ⟨by linarith [hx.1], lt_of_le_of_ne hx.2 hne⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (u_integrable.mono_set sub₁)
      (u_integrable.mono_set sub₂), stop, zero_add]
    exact free
  · linarith [Real.pi_gt_three]
  · linarith [Real.pi_lt_four]

/-! ## Vertical velocity meets the calibration only at `x = 1` -/

theorem vertical {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    s ≤ Real.sqrt (c x) ∧ (s = Real.sqrt (c x) ↔ x = 1) := by
  have h : 0 < 1 + x := by linarith [hx.1]
  have cpos : 0 ≤ c x := by unfold c; positivity
  rw [s_eq]
  refine ⟨Real.sqrt_le_sqrt ?_, ?_⟩
  · unfold c
    rw [div_le_div_iff₀ (by norm_num) h]
    linarith [hx.2]
  · rw [Real.sqrt_inj (by norm_num) cpos]
    unfold c
    rw [one_div, one_div, inv_inj]
    constructor <;> intro e <;> linarith

/-- In the landed form, `√(vᵀGv) = s v₂` for a vertical velocity `(0, v₂)`, `v₂ > 0`, holds
exactly at `x = 1`. -/
theorem vertical_form {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) {v₂ : ℝ} (hv : 0 < v₂) :
    s * v₂ = Real.sqrt (form a b c (x, y) (0, v₂)) ↔ x = 1 := by
  have h : 0 < 1 + x := by linarith [hx.1]
  have e : form a b c (x, y) (0, v₂) = c x * v₂ ^ 2 := by
    simp [form]
  rw [e, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hv.le, ← (vertical hx).2]
  constructor
  · intro h'
    exact mul_right_cancel₀ hv.ne' h'
  · intro h'
    rw [h']

end OneCell

/-- X3: one cell `G = S/(1 + x₁)`, `S = [[1, 24/25], [24/25, 1]]`, momentum `1/√2`, in the landed
one-sided class. The calibrated slope is the closed form on `[0, 1)`, vanishes exactly up to
`527/625` and is positive after; its total ordinate before `x₁ = 1` is at most `196/625`, below
`(7/25)(1 + π/2) < 1`, so a vertical run of positive length remains, and a vertical velocity
meets the calibration with equality exactly at `x₁ = 1`. -/
theorem one_cell :
    let a : ℝ → ℝ := fun x => 1 / (1 + x)
    let b : ℝ → ℝ := fun x => 24 / 25 / (1 + x)
    let c : ℝ → ℝ := fun x => 1 / (1 + x)
    let s : ℝ := 1 / Real.sqrt 2
    (∀ x ∈ Ico (0 : ℝ) 1, s ^ 2 < c x ∧
      Slope.slope (a x) (b x) (c x) s =
        max 0 (-(24 / 25) + 7 / 25 * Real.sqrt ((1 + x) / (1 - x)))) ∧
    (∀ x ∈ Ico (0 : ℝ) 1, Slope.slope (a x) (b x) (c x) s = 0 ↔ x ≤ 527 / 625) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, s ≤ Real.sqrt (c x) ∧ (s = Real.sqrt (c x) ↔ x = 1)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y v₂ : ℝ, 0 < v₂ →
      (s * v₂ = Real.sqrt (form a b c (x, y) (0, v₂)) ↔ x = 1)) ∧
    IntervalIntegrable (fun x => Slope.slope (a x) (b x) (c x) s) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, Slope.slope (a x) (b x) (c x) s ≤ 196 / 625 ∧
    (196 / 625 : ℝ) < 7 / 25 * (1 + Real.pi / 2) ∧ 7 / 25 * (1 + Real.pi / 2) < 1 := by
  intro a' b' c' s'
  exact ⟨fun x hx => ⟨OneCell.sq_lt_c hx, OneCell.u_eq hx⟩, fun x hx => OneCell.u_eq_zero_iff hx,
    fun x hx => OneCell.vertical hx, fun x hx y v₂ hv => OneCell.vertical_form hx y hv,
    OneCell.u_integrable, OneCell.rise_lt.1, OneCell.rise_lt.2.1, OneCell.rise_lt.2.2⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
