import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Lower
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Junction

/-! # A boundary stop with loss of `C²`: the two-cell instance

Unit square, `T = 1`, `τ = 1/2`, level `x₁ + x₂ = 2`, so the contact is the corner `(1, 1)` and
the second slab is stationary. The metric is `G = I/64 + w wᵀ/(64 (1 + 9x₁))` with
`w = (1, 3)`: numerators `I/64` and `w wᵀ/64`, masses `1` and `1 + 9x₁`. Without the scale,
`a = 1 + k`, `b = 3k`, `c = 1 + 9k` with `k = 1/(1 + 9x₁)`. This is a prescribed metric: an
RT₀ cell with the rank-one form `w wᵀ` would need zero mass slope along `(3, -1)`, so the displayed
cells are not landed RT₀ cells, and the action density is stated explicitly. Thresholds and momenta
below refer to the unscaled coefficients.

For `0 ≤ s < √(19/10)` every competitor costs at least `(∫₀¹ φ_s + s)²/32`, where
`φ_s(x) = min_{u ≥ 0} (F(x, u) - su)`. The threshold `B = b/√a` falls strictly from `3/√2` to
`3/√110`. For `3/√110 < s < √(19/10)` the calibrated slope `u_s` vanishes exactly up to the
release point `x₀ ∈ (0, 1)` with `B(x₀) = s` and is positive beyond it. Its one-sided
derivatives at `x₀` are `0` and `-B'(x₀)/F_uu(x₀, 0) = 27k²(k + 2)/(2(1 + 10k)) > 0`, so `u_s` is
not differentiable there and the calibrated graph `y = ∫₀ˣ u_s` is `C¹` but not `C²`.

That the calibrated route attains the bound, hence is a minimizer, is in `BoundaryOptimum`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Boundary

open PotentialLower (Coord rate AC)
open Slope

noncomputable section

/-- `k = 1/(1 + 9x)`, the reciprocal mass of the second cell. -/
def weight (x : ℝ) : ℝ := 1 / (1 + 9 * x)

def ga (x : ℝ) : ℝ := 1 + weight x

def gb (x : ℝ) : ℝ := 3 * weight x

def gc (x : ℝ) : ℝ := 1 + 9 * weight x

/-- The release threshold `B(x) = b/√a`. -/
def release (x : ℝ) : ℝ := threshold (ga x) (gb x)

/-- The calibrated slope `u_s(x)`, the minimizer of `F(x, u) - su` over `u ≥ 0`. -/
def edgeSlope (s x : ℝ) : ℝ := slope (ga x) (gb x) (gc x) s

/-- `φ_s(x) = min_{u ≥ 0} (F(x, u) - su)`. -/
def edgeCost (s x : ℝ) : ℝ := cost (ga x) (gb x) (gc x) s

/-! ## Coefficients -/

theorem weight_pos {x : ℝ} (hx : 0 ≤ x) : 0 < weight x := by
  unfold weight
  positivity

theorem weight_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 / 10 ≤ weight x := by
  unfold weight
  rw [div_le_div_iff₀ (by norm_num) (by linarith [hx.1])]
  linarith [hx.2]

theorem weight_hasDerivAt {x : ℝ} (hx : 0 ≤ x) : HasDerivAt weight (-9 * weight x ^ 2) x := by
  have h : 1 + 9 * x ≠ 0 := by linarith
  have d := (hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).const_mul 9).const_add 1) h
  refine d.congr_deriv ?_
  unfold weight
  field_simp
  ring

theorem weight_continuousOn : ContinuousOn weight (Icc 0 1) :=
  continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun x hx => by linarith [hx.1]

theorem elliptic {x : ℝ} (hx : 0 ≤ x) : Elliptic (ga x) (gb x) (gc x) := by
  have k := weight_pos hx
  refine ⟨by unfold ga; linarith, ?_⟩
  unfold ga gb gc
  nlinarith

theorem gc_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 19 / 10 ≤ gc x := by
  unfold gc
  linarith [weight_ge hx]

/-- The two-cell action density is the form `[[a, b], [b, c]]` over `64`. -/
theorem edge_action_eq {x v : Coord} (hx : 0 ≤ x.1) :
    (v.1 ^ 2 + v.2 ^ 2) / 64 + (v.1 + 3 * v.2) ^ 2 / (64 * (1 + 9 * x.1)) =
      form ga gb gc x v / 64 := by
  have h : 1 + 9 * x.1 ≠ 0 := by linarith
  simp only [form, ga, gb, gc, weight]
  field_simp
  ring

/-! ## The threshold -/

private theorem ratio_lt {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    p / Real.sqrt (1 + p) < q / Real.sqrt (1 + q) := by
  have h₁ := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 + p)
  have h₂ := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 + q)
  rw [div_lt_div_iff₀ h₁ h₂]
  have e₁ : p * Real.sqrt (1 + q) = Real.sqrt (p ^ 2 * (1 + q)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
  have e₂ : q * Real.sqrt (1 + p) = Real.sqrt (q ^ 2 * (1 + p)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [e₁, e₂]
  refine Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (by linarith)) ?_
  nlinarith [mul_pos (sub_pos.2 hpq) (by nlinarith [mul_pos hp (hp.trans hpq)] :
    0 < q + p + p * q)]

/-- `B = b/√a = 3k/√(1 + k)` is strictly decreasing on `x ≥ 0`. -/
theorem release_strictAntiOn : StrictAntiOn release (Ici 0) := by
  intro x hx y hy hxy
  have hy' := weight_pos (show (0 : ℝ) ≤ y from hy)
  have lt : weight y < weight x := by
    unfold weight
    exact one_div_lt_one_div_of_lt (by linarith [show (0 : ℝ) ≤ x from hx]) (by linarith)
  have r := ratio_lt hy' lt
  change gb y / Real.sqrt (ga y) < gb x / Real.sqrt (ga x)
  unfold ga gb
  rw [mul_div_assoc, mul_div_assoc]
  linarith

theorem release_continuousOn : ContinuousOn release (Icc 0 1) := by
  have hw := weight_continuousOn
  refine ContinuousOn.div (continuousOn_const.mul hw)
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add hw)) fun x hx => ?_
  exact (Real.sqrt_pos.2 (by unfold ga; linarith [weight_pos hx.1])).ne'

theorem release_zero : release 0 = 3 / Real.sqrt 2 := by
  norm_num [release, threshold, ga, gb, weight]

theorem release_one : release 1 = 3 / Real.sqrt 110 := by
  have e : Real.sqrt 110 = 10 * Real.sqrt (11 / 10) := by
    rw [show (110 : ℝ) = 10 ^ 2 * (11 / 10) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have p := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 11 / 10)
  rw [e]
  norm_num [release, threshold, ga, gb, weight]
  field_simp

/-- `3/√110 < √(19/10) < 3/√2`. -/
theorem release_bracket : 3 / Real.sqrt 110 < Real.sqrt (19 / 10) ∧
    Real.sqrt (19 / 10) < 3 / Real.sqrt 2 := by
  have p₁ := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 110)
  have p₂ := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  have p₃ := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 19 / 10)
  have s₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 110)
  have s₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have s₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19 / 10)
  constructor
  · rw [div_lt_iff₀ p₁]
    nlinarith [mul_pos p₁ p₃]
  · rw [lt_div_iff₀ p₂]
    nlinarith [mul_pos p₂ p₃]

/-- For `3/√110 < s < 3/√2` there is exactly one release point `x₀ ∈ (0, 1)` with
`B(x₀) = s`. -/
theorem release_point {s : ℝ} (lo : 3 / Real.sqrt 110 < s) (hi : s < 3 / Real.sqrt 2) :
    ∃! x₀, x₀ ∈ Ioo (0 : ℝ) 1 ∧ release x₀ = s := by
  have mem : s ∈ Ioo (release 1) (release 0) := by
    rw [release_zero, release_one]
    exact ⟨lo, hi⟩
  obtain ⟨x₀, hx₀, e⟩ := intermediate_value_Ioo' zero_le_one release_continuousOn mem
  refine ⟨x₀, ⟨hx₀, e⟩, fun y ⟨hy, ey⟩ => ?_⟩
  exact StrictAntiOn.injOn release_strictAntiOn (show (0 : ℝ) ≤ y from hy.1.le)
    (show (0 : ℝ) ≤ x₀ from hx₀.1.le) (ey.trans e.symm)

/-! ## The calibrated slope -/

theorem sq_lt_gc {s x : ℝ} (hs : s ^ 2 < 19 / 10) (hx : x ∈ Icc (0 : ℝ) 1) :
    s ^ 2 < gc x :=
  hs.trans_le (gc_ge hx)

/-- Beyond the release point the slope is positive; up to it the bottom edge is followed. -/
theorem edgeSlope_eq_zero_iff {s x₀ x : ℝ} (hs : s ^ 2 < 19 / 10) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (e : release x₀ = s) (hx : x ∈ Icc (0 : ℝ) 1) : edgeSlope s x = 0 ↔ x ≤ x₀ := by
  rw [edgeSlope, (elliptic hx.1).slope_eq_zero_iff (sq_lt_gc hs hx), ← e]
  exact StrictAntiOn.le_iff_ge release_strictAntiOn (show (0 : ℝ) ≤ x₀ from hx₀.1)
    (show (0 : ℝ) ≤ x from hx.1)

theorem edgeSlope_pos_iff {s x₀ x : ℝ} (hs : s ^ 2 < 19 / 10) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (e : release x₀ = s) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < edgeSlope s x ↔ x₀ < x := by
  rw [edgeSlope, (elliptic hx.1).slope_pos_iff (sq_lt_gc hs hx), ← e]
  exact StrictAntiOn.lt_iff_gt release_strictAntiOn (show (0 : ℝ) ≤ x from hx.1)
    (show (0 : ℝ) ≤ x₀ from hx₀.1)

/-- The root of `F_u = s` along the edge, a smooth function of `x`. -/
def edgeRoot (s x : ℝ) : ℝ := root (ga x) (gb x) (gc x) s

theorem edgeRoot_continuousOn {s : ℝ} (hs : s ^ 2 < 19 / 10) :
    ContinuousOn (edgeRoot s) (Icc 0 1) := by
  have hw := weight_continuousOn
  have ha : ContinuousOn ga (Icc 0 1) := continuousOn_const.add hw
  have hb : ContinuousOn gb (Icc 0 1) := continuousOn_const.mul hw
  have hc : ContinuousOn gc (Icc 0 1) := continuousOn_const.add (continuousOn_const.mul hw)
  have c0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : gc x ≠ 0 := by linarith [gc_ge hx]
  have σ0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Real.sqrt (gc x - s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith [sq_lt_gc hs hx])).ne'
  refine (hb.neg.div hc c0).add ((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
    ((ha.mul hc).sub (hb.pow 2)))).div (hc.mul (Real.continuous_sqrt.comp_continuousOn
    (hc.sub continuousOn_const))) fun x hx => mul_ne_zero (c0 x hx) (σ0 x hx))

theorem edgeSlope_continuousOn {s : ℝ} (hs : s ^ 2 < 19 / 10) :
    ContinuousOn (edgeSlope s) (Icc 0 1) :=
  continuousOn_const.sup (edgeRoot_continuousOn hs)

theorem edgeCost_continuousOn {s : ℝ} (hs : s ^ 2 < 19 / 10) :
    ContinuousOn (edgeCost s) (Icc 0 1) := by
  have hw := weight_continuousOn
  have ha : ContinuousOn ga (Icc 0 1) := continuousOn_const.add hw
  have hb : ContinuousOn gb (Icc 0 1) := continuousOn_const.mul hw
  have hc : ContinuousOn gc (Icc 0 1) := continuousOn_const.add (continuousOn_const.mul hw)
  have hu := edgeSlope_continuousOn hs
  refine (Real.continuous_sqrt.comp_continuousOn ((ha.add ((continuousOn_const.mul hb).mul hu)).add
    (hc.mul (hu.pow 2)))).sub (continuousOn_const.mul hu)

/-! ## The calibrated lower bound -/

/-- Lower bound (Part 2). For `0 ≤ s < √(19/10)`, every absolutely continuous path from
`(0, 0)` to `(1, 1)` on `[0, 1]` in the unit square with forward rates, meeting
`x₁ + x₂ = 2` at time `1/2`, with integrable action, has action at least
`(∫₀¹ φ_s + s)²/32`, with `φ_s(x) = min_{u ≥ 0} (√(a + 2bu + cu²) - su)` (`edgeCost_isLeast`).
Neither the final endpoint nor strictness of the prefix is needed. -/
theorem edge_lower {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ^ 2 < 19 / 10) {r : ℝ → Coord}
    (hr : AC r 0 1) (start : r 0 = (0, 0))
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 2)).1 + (r (1 / 2)).2 = 2)
    (finite : IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
      ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1))) (Ioc 0 1)) :
    ((∫ x in (0 : ℝ)..1, edgeCost s x) + s) ^ 2 / 32 ≤
      ∫ t in (0 : ℝ)..1, (((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
        ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1))) := by
  set E := fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
      ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1)) with hE
  have half : r (1 / 2) = (1, 1) := by
    have h := states (1 / 2) (by norm_num)
    have h₁ := h.1.2
    have h₂ := h.2.2
    exact Prod.ext (by linarith) (by linarith)
  have eqForm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      E t = form ga gb gc (r t) (rate r t) / 64 :=
    edge_action_eq (states t ht).1.1
  have Enonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ E t := by
    rw [eqForm t ht]
    have hx := (states t ht).1.1
    exact div_nonneg (form_nonneg (elliptic hx).pos (elliptic hx).det _) (by norm_num)
  have sub : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have finL : IntegrableOn E (Ioc 0 (1 / 2)) :=
    finite.mono_set (Ioc_subset_Ioc le_rfl (by norm_num))
  have finR : IntegrableOn E (Ioc (1 / 2) 1) :=
    finite.mono_set (Ioc_subset_Ioc (by norm_num) le_rfl)
  have formFin : IntegrableOn (fun t => form ga gb gc (r t) (rate r t)) (Ioc 0 (1 / 2)) := by
    refine IntegrableOn.congr_fun (finL.const_mul 64) (fun t ht => ?_) measurableSet_Ioc
    change 64 * E t = form ga gb gc (r t) (rate r t)
    rw [eqForm t ⟨ht.1.le, ht.2.trans (by norm_num)⟩]
    ring
  have act := calibration_action (a := ga) (b := gb) (c := gc) (φ := edgeCost s)
    (by norm_num : (0 : ℝ) < 1 / 2) (edgeCost_continuousOn hs)
    (fun x hx u hu => (elliptic hx.1).cost_le (sq_lt_gc hs hx) hu)
    (fun x hx => ((Real.lt_sqrt hs₀).2 (sq_lt_gc hs hx)).le)
    (fun x hx => ⟨(elliptic hx.1).pos, (elliptic hx.1).det⟩)
    (add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      (elliptic hx.1).cost_nonneg (sq_lt_gc hs hx) (by unfold gb; linarith [weight_pos hx.1])) hs₀)
    (hr.mono sub) start half (fun t ht => (states t ⟨ht.1, ht.2.trans (by norm_num)⟩).1)
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl (by norm_num)) forward) formFin
  have iL := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 finL
  have iR := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).2 finR
  have left : ∫ t in (0 : ℝ)..1 / 2, E t =
      (∫ t in (0 : ℝ)..1 / 2, form ga gb gc (r t) (rate r t)) / 64 := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact eqForm t ⟨ht.1, ht.2.trans (by norm_num)⟩
  have right : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, E t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      Enonneg t ⟨(show (0 : ℝ) ≤ 1 / 2 by norm_num).trans ht.1, ht.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, left]
  rw [sub_zero] at act
  have : ((∫ x in (0 : ℝ)..1, edgeCost s x) + s) ^ 2 / (1 / 2) =
      2 * ((∫ x in (0 : ℝ)..1, edgeCost s x) + s) ^ 2 := by ring
  rw [this] at act
  linarith

theorem edgeCost_isLeast {s x : ℝ} (hs : s ^ 2 < 19 / 10) (hx : x ∈ Icc (0 : ℝ) 1) :
    IsLeast ((fun u => Real.sqrt (ga x + 2 * gb x * u + gc x * u ^ 2) - s * u) '' Ici 0)
      (edgeCost s x) :=
  (elliptic hx.1).cost_isLeast (sq_lt_gc hs hx)

/-! ## Loss of `C²` at the release point -/

theorem ga_hasDerivAt {x : ℝ} (hx : 0 ≤ x) : HasDerivAt ga (-9 * weight x ^ 2) x :=
  (weight_hasDerivAt hx).const_add 1

theorem gb_hasDerivAt {x : ℝ} (hx : 0 ≤ x) : HasDerivAt gb (3 * (-9 * weight x ^ 2)) x :=
  (weight_hasDerivAt hx).const_mul 3

theorem gc_hasDerivAt {x : ℝ} (hx : 0 ≤ x) : HasDerivAt gc (9 * (-9 * weight x ^ 2)) x :=
  ((weight_hasDerivAt hx).const_mul 9).const_add 1

/-- `B'(x) = (2 a b' - b a')/(2 a √a)`. -/
theorem release_hasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt release ((2 * ga x * (3 * (-9 * weight x ^ 2)) - gb x * (-9 * weight x ^ 2)) /
      (2 * ga x * Real.sqrt (ga x))) x :=
  threshold_hasDerivAt (ga_hasDerivAt hx) (gb_hasDerivAt hx) (elliptic hx).pos

/-- At the release point `x₀` the slope has derivative `0` from the left and
`ρ = 27k²(k + 2)/(2(1 + 10k)) = -B'(x₀)/F_uu(x₀, 0) > 0` from the right. -/
theorem edgeSlope_release {s x₀ : ℝ} (hs : s ^ 2 < 19 / 10) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (e : release x₀ = s) :
    HasDerivWithinAt (edgeSlope s) 0 (Icc 0 x₀) x₀ ∧
      HasDerivWithinAt (edgeSlope s)
        (27 * weight x₀ ^ 2 * (weight x₀ + 2) / (2 * (1 + 10 * weight x₀))) (Icc x₀ 1) x₀ ∧
      0 < 27 * weight x₀ ^ 2 * (weight x₀ + 2) / (2 * (1 + 10 * weight x₀)) ∧
      27 * weight x₀ ^ 2 * (weight x₀ + 2) / (2 * (1 + 10 * weight x₀)) =
        -((2 * ga x₀ * (3 * (-9 * weight x₀ ^ 2)) - gb x₀ * (-9 * weight x₀ ^ 2)) /
          (2 * ga x₀ * Real.sqrt (ga x₀))) / curvature (ga x₀) (gb x₀) (gc x₀) 0 := by
  have h0 : (0 : ℝ) ≤ x₀ := hx₀.1.le
  have mem : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1.le, hx₀.2.le⟩
  have k := weight_pos h0
  have ell := elliptic h0
  have hb0 : gb x₀ ≠ 0 := by unfold gb; positivity
  obtain ⟨-, hR⟩ := root_hasDerivAt_release (ga_hasDerivAt h0) (gb_hasDerivAt h0)
    (gc_hasDerivAt h0) ell (sq_lt_gc hs mem) hb0 e.symm
  have value : (gb x₀ * (-9 * weight x₀ ^ 2) - 2 * ga x₀ * (3 * (-9 * weight x₀ ^ 2))) /
      (2 * (ga x₀ * gc x₀ - gb x₀ ^ 2)) =
        27 * weight x₀ ^ 2 * (weight x₀ + 2) / (2 * (1 + 10 * weight x₀)) := by
    unfold ga gb gc
    congr 1 <;> ring
  rw [value] at hR
  refine ⟨?_, ?_, by positivity, ?_⟩
  · refine (hasDerivWithinAt_const x₀ (Icc 0 x₀) (0 : ℝ)).congr_of_mem (fun x hx => ?_)
      ⟨h0, le_rfl⟩
    exact (edgeSlope_eq_zero_iff hs mem e ⟨hx.1, hx.2.trans hx₀.2.le⟩).2 hx.2
  · refine hR.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) ⟨le_rfl, hx₀.2.le⟩
    have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hx.1, hx.2⟩
    have hle : release x ≤ s := by
      rw [← e]
      exact StrictAntiOn.antitoneOn release_strictAntiOn (show (0 : ℝ) ≤ x₀ from h0)
        (show (0 : ℝ) ≤ x from hxm.1) hx.1
    have hr : 0 ≤ root (ga x) (gb x) (gc x) s := by
      rcases hle.lt_or_eq with h | h
      · exact ((elliptic hxm.1).root_pos_iff (sq_lt_gc hs hxm)).2 h |>.le
      · exact ((elliptic hxm.1).root_eq_zero_iff (sq_lt_gc hs hxm)).2 h.symm |>.ge
    exact max_eq_right hr
  · rw [← value]
    exact release_slope_eq ell.pos

/-- The calibrated slope is not differentiable at the release point. -/
theorem edgeSlope_not_differentiableAt {s x₀ : ℝ} (hs : s ^ 2 < 19 / 10)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (e : release x₀ = s) : ¬ DifferentiableAt ℝ (edgeSlope s) x₀ := by
  obtain ⟨l, r, pos, -⟩ := edgeSlope_release hs hx₀ e
  intro hd
  have e₁ := ((uniqueDiffOn_Icc hx₀.1) x₀ ⟨hx₀.1.le, le_rfl⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt l
  have e₂ := ((uniqueDiffOn_Icc hx₀.2) x₀ ⟨le_rfl, hx₀.2.le⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt r
  linarith

/-- The calibrated graph `y = ∫₀ˣ u_s` is `C¹` near the release point with derivative `u_s`,
and its derivative is not differentiable there. -/
theorem edge_graph_not_C2 {s x₀ : ℝ} (hs : s ^ 2 < 19 / 10) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (e : release x₀ = s) :
    (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => ∫ z in (0 : ℝ)..y, edgeSlope s z)
      (edgeSlope s x) x) ∧
      ¬ DifferentiableAt ℝ (deriv fun y => ∫ z in (0 : ℝ)..y, edgeSlope s z) x₀ := by
  have hc := edgeSlope_continuousOn hs
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun y => ∫ z in (0 : ℝ)..y, edgeSlope s z) (edgeSlope s x) x := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hc.mono (by
        rw [uIcc_of_le hx.1.le]
        exact Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable
    · exact (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  refine ⟨hd, ?_⟩
  have near : (deriv fun y => ∫ z in (0 : ℝ)..y, edgeSlope s z) =ᶠ[𝓝 x₀] edgeSlope s :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun x hx => (hd x hx).deriv
  rw [near.differentiableAt_iff]
  exact edgeSlope_not_differentiableAt hs hx₀ e

/-- Headline (Part 2, structure of the calibration). For `3/√110 < s < √(19/10)` there is a
unique release point `x₀ ∈ (0, 1)` with `B(x₀) = s`; on `[0, 1]` the calibrated slope `u_s`
vanishes exactly on `[0, x₀]`, and `u_s` is not differentiable at `x₀`. -/
theorem edge_release {s : ℝ} (lo : 3 / Real.sqrt 110 < s) (hs : s ^ 2 < 19 / 10) :
    ∃! x₀, x₀ ∈ Ioo (0 : ℝ) 1 ∧ release x₀ = s ∧
      (∀ x ∈ Icc (0 : ℝ) 1, edgeSlope s x = 0 ↔ x ≤ x₀) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < edgeSlope s x ↔ x₀ < x) ∧
      ¬ DifferentiableAt ℝ (edgeSlope s) x₀ := by
  have hi : s < 3 / Real.sqrt 2 := by
    have p := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 19 / 10)
    have : s < Real.sqrt (19 / 10) := by
      rcases le_or_gt s 0 with h | h
      · linarith
      · exact (Real.lt_sqrt h.le).2 hs
    exact this.trans release_bracket.2
  obtain ⟨x₀, ⟨hx₀, e⟩, uniq⟩ := release_point lo hi
  have mem : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1.le, hx₀.2.le⟩
  refine ⟨x₀, ⟨hx₀, e, fun x hx => edgeSlope_eq_zero_iff hs mem e hx,
    fun x hx => edgeSlope_pos_iff hs mem e hx, edgeSlope_not_differentiableAt hs hx₀ e⟩,
    fun y hy => uniq y ⟨hy.1, hy.2.1⟩⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Boundary
