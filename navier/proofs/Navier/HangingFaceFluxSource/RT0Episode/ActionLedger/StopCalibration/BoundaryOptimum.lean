import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Boundary
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Route

/-! # The two-cell minimizer leaves the bottom edge with a velocity kink

The calibrated slope `u_s` increases in `x`, because `F_u` increases in `k` at a fixed positive
slope. A left Riemann sum on seven rational points with rational square-root brackets gives a
total rise above one at `s₁ = 1723/1250`, where `s₁² < 19/10`; at `s₀ = 3/√110` the rise is zero.
The rise is continuous in `s`, so some `s ∈ (s₀, s₁]` has rise exactly one. Its calibrated
route attains the lower bound of `edge_lower`, so it is a minimizer. It rides the bottom edge
until it releases at `x₀`, and its velocity is not differentiable at the release time.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Boundary

open PotentialLower (Coord rate AC)
open Slope Route

noncomputable section

theorem edge_admissible {s : ℝ} (hs : s ^ 2 < 19 / 10) : Admissible ga gb gc s where
  ca := continuousOn_const.add weight_continuousOn
  cb := continuousOn_const.mul weight_continuousOn
  cc := continuousOn_const.add (continuousOn_const.mul weight_continuousOn)
  elliptic := fun _ hx => elliptic hx.1
  below := fun _ hx => sq_lt_gc hs hx

/-! ## Monotonicity of the slope -/

/-- At a fixed positive slope, `F_u` increases with the reciprocal mass `k`. -/
theorem momentum_lt_of_weight {k₁ k₂ u : ℝ} (hu : 0 < u) (hk : 0 < k₁) (hlt : k₁ < k₂) :
    momentum (1 + k₁) (3 * k₁) (1 + 9 * k₁) u < momentum (1 + k₂) (3 * k₂) (1 + 9 * k₂) u := by
  set w := 1 + 3 * u
  set N₁ := 3 * k₁ + (1 + 9 * k₁) * u
  set N₂ := 3 * k₂ + (1 + 9 * k₂) * u
  set Q₁ := 1 + k₁ + 2 * (3 * k₁) * u + (1 + 9 * k₁) * u ^ 2
  set Q₂ := 1 + k₂ + 2 * (3 * k₂) * u + (1 + 9 * k₂) * u ^ 2
  have hk₂ : 0 < k₂ := hk.trans hlt
  have n₁ : 0 < N₁ := by positivity
  have n₂ : 0 < N₂ := by positivity
  have q₁ : 0 < Q₁ := by positivity
  have q₂ : 0 < Q₂ := by positivity
  have key : N₂ ^ 2 * Q₁ - N₁ ^ 2 * Q₂ =
      w * (k₂ - k₁) * (N₁ * (6 * Q₁ - N₁ * w) + 9 * w * (k₂ - k₁) * Q₁) := by
    simp only [w, N₁, N₂, Q₁, Q₂]
    ring
  have inner : 0 < 6 * Q₁ - N₁ * w := by
    simp only [w, N₁, Q₁]
    nlinarith [sq_nonneg (u - 1 / 6), mul_pos hk (sq_pos_of_pos (by linarith : 0 < 1 + 3 * u))]
  have gap : N₁ ^ 2 * Q₂ < N₂ ^ 2 * Q₁ := by
    have : 0 < w * (k₂ - k₁) * (N₁ * (6 * Q₁ - N₁ * w) + 9 * w * (k₂ - k₁) * Q₁) := by
      have hw : 0 < w := by positivity
      have hδ : 0 < k₂ - k₁ := sub_pos.2 hlt
      positivity
    linarith
  show N₁ / Real.sqrt Q₁ < N₂ / Real.sqrt Q₂
  have r₁ := Real.sqrt_pos.2 q₁
  have r₂ := Real.sqrt_pos.2 q₂
  rw [div_lt_div_iff₀ r₁ r₂]
  have e₁ : N₁ * Real.sqrt Q₂ = Real.sqrt (N₁ ^ 2 * Q₂) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq n₁.le]
  have e₂ : N₂ * Real.sqrt Q₁ = Real.sqrt (N₂ ^ 2 * Q₁) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq n₂.le]
  rw [e₁, e₂]
  exact Real.sqrt_lt_sqrt (by positivity) gap

theorem edgeSlope_monotoneOn {s : ℝ} (hs : s ^ 2 < 19 / 10) :
    MonotoneOn (edgeSlope s) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases le_or_gt (root (ga x) (gb x) (gc x) s) 0 with hr | hr
  · unfold edgeSlope Slope.slope
    rw [max_eq_left hr]
    exact le_max_left _ _
  · have kx := weight_pos hx.1
    have ky := weight_pos hy.1
    rcases hxy.lt_or_eq with hlt | heq
    · have hw : weight y < weight x := by
        unfold weight
        exact one_div_lt_one_div_of_lt (by linarith [hx.1]) (by linarith)
      have m := momentum_lt_of_weight hr ky hw
      have ex : momentum (ga x) (gb x) (gc x) (root (ga x) (gb x) (gc x) s) = s :=
        (elliptic hx.1).momentum_root (sq_lt_gc hs hx)
      have ey : momentum (ga y) (gb y) (gc y) (root (ga y) (gb y) (gc y) s) = s :=
        (elliptic hy.1).momentum_root (sq_lt_gc hs hy)
      change momentum (ga y) (gb y) (gc y) _ < momentum (ga x) (gb x) (gc x) _ at m
      have m' : momentum (ga y) (gb y) (gc y) (root (ga x) (gb x) (gc x) s) <
          momentum (ga y) (gb y) (gc y) (root (ga y) (gb y) (gc y) s) := by
        rw [ey]
        rw [ex] at m
        exact m
      have lt := (elliptic hy.1).momentum_strictMono.lt_iff_lt.1 m'
      unfold edgeSlope Slope.slope
      rw [max_eq_right hr.le]
      exact lt.le.trans (le_max_right _ _)
    · rw [heq]

/-! ## The total rise -/

private theorem root_ge {a b c s p q r : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hpD : p ^ 2 ≤ a * c - b ^ 2) (hq : 0 < q) (hqe : c - s ^ 2 ≤ q ^ 2) (he : 0 < c - s ^ 2)
    (target : r ≤ -b / c + s * p / (c * q)) : r ≤ root a b c s := by
  have sD : p ≤ Real.sqrt (a * c - b ^ 2) := Real.le_sqrt_of_sq_le hpD
  have se : Real.sqrt (c - s ^ 2) ≤ q := by
    rw [show q = Real.sqrt (q ^ 2) from (Real.sqrt_sq hq.le).symm]
    exact Real.sqrt_le_sqrt hqe
  have sp := Real.sqrt_pos.2 he
  refine target.trans ?_
  unfold root
  gcongr

private theorem integral_ge {f : ℝ → ℝ} {p q r : ℝ} (hpq : p ≤ q)
    (hf : IntervalIntegrable f volume p q) (h : ∀ x ∈ Icc p q, r ≤ f x) :
    r * (q - p) ≤ ∫ x in p..q, f x := by
  have := intervalIntegral.integral_mono_on hpq intervalIntegrable_const hf h
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- `s₁ = 1723/1250`. -/
def s₁ : ℝ := 1723 / 1250

theorem s₁_sq : s₁ ^ 2 < 19 / 10 := by norm_num [s₁]

/-- At `s₁` the total rise exceeds one. -/
theorem rise_s₁ : 1 ≤ ∫ x in (0 : ℝ)..1, edgeSlope s₁ x := by
  have mono := edgeSlope_monotoneOn s₁_sq
  have cont := edgeSlope_continuousOn s₁_sq
  have ii (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
      IntervalIntegrable (edgeSlope s₁) volume p q :=
    (cont.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have piece (p q r : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
      (hr : r ≤ root (ga p) (gb p) (gc p) s₁) :
      r * (q - p) ≤ ∫ x in p..q, edgeSlope s₁ x := by
    refine integral_ge hpq (ii p q hp hq hpq) fun x hx => ?_
    refine hr.trans ((le_max_right (0 : ℝ) _).trans ?_)
    exact mono ⟨hp, hpq.trans hq⟩ ⟨hp.trans hx.1, hx.2.trans hq⟩ hx.1
  have g₀ := piece (3 / 10) (1 / 2) (38 / 100) (by norm_num) (by norm_num) (by norm_num)
    (root_ge (p := 24053 / 12500) (q := 7737 / 6250) (by norm_num [gc, weight])
      (by norm_num [s₁]) (by norm_num [ga, gb, gc, weight]) (by norm_num)
      (by norm_num [gc, weight, s₁]) (by norm_num [gc, weight, s₁])
      (by norm_num [gb, gc, weight, s₁]))
  have g₁ := piece (1 / 2) (7 / 10) (81 / 100) (by norm_num) (by norm_num) (by norm_num)
    (root_ge (p := 209843 / 125000) (q := 1373 / 1600) (by norm_num [gc, weight])
      (by norm_num [s₁]) (by norm_num [ga, gb, gc, weight]) (by norm_num)
      (by norm_num [gc, weight, s₁]) (by norm_num [gc, weight, s₁])
      (by norm_num [gb, gc, weight, s₁]))
  have g₂ := piece (7 / 10) (4 / 5) (146 / 100) (by norm_num) (by norm_num) (by norm_num)
    (root_ge (p := 307887 / 200000) (q := 576967 / 1000000) (by norm_num [gc, weight])
      (by norm_num [s₁]) (by norm_num [ga, gb, gc, weight]) (by norm_num)
      (by norm_num [gc, weight, s₁]) (by norm_num [gc, weight, s₁])
      (by norm_num [gb, gc, weight, s₁]))
  have g₃ := piece (4 / 5) (9 / 10) (202 / 100) (by norm_num) (by norm_num) (by norm_num)
    (root_ge (p := 744901 / 500000) (q := 222247 / 500000) (by norm_num [gc, weight])
      (by norm_num [s₁]) (by norm_num [ga, gb, gc, weight]) (by norm_num)
      (by norm_num [gc, weight, s₁]) (by norm_num [gc, weight, s₁])
      (by norm_num [gb, gc, weight, s₁]))
  have g₄ := piece (9 / 10) (24 / 25) (319 / 100) (by norm_num) (by norm_num) (by norm_num)
    (root_ge (p := 724379 / 500000) (q := 29837 / 100000) (by norm_num [gc, weight])
      (by norm_num [s₁]) (by norm_num [ga, gb, gc, weight]) (by norm_num)
      (by norm_num [gc, weight, s₁]) (by norm_num [gc, weight, s₁])
      (by norm_num [gb, gc, weight, s₁]))
  have g₅ := piece (24 / 25) (99 / 100) (538 / 100) (by norm_num) (by norm_num) (by norm_num)
    (root_ge (p := 285471 / 200000) (q := 183367 / 1000000) (by norm_num [gc, weight])
      (by norm_num [s₁]) (by norm_num [ga, gb, gc, weight]) (by norm_num)
      (by norm_num [gc, weight, s₁]) (by norm_num [gc, weight, s₁])
      (by norm_num [gb, gc, weight, s₁]))
  have g₆ := piece (99 / 100) 1 (111 / 10) (by norm_num) (by norm_num) (by norm_num)
    (root_ge (p := 70871 / 50000) (q := 90483 / 1000000) (by norm_num [gc, weight])
      (by norm_num [s₁]) (by norm_num [ga, gb, gc, weight]) (by norm_num)
      (by norm_num [gc, weight, s₁]) (by norm_num [gc, weight, s₁])
      (by norm_num [gb, gc, weight, s₁]))
  have g : 0 ≤ ∫ x in (0 : ℝ)..3 / 10, edgeSlope s₁ x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => le_max_left _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (3 / 10) le_rfl (by norm_num)
      (by norm_num)) (ii (3 / 10) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (3 / 10) (1 / 2) (by norm_num)
      (by norm_num) (by norm_num)) (ii (1 / 2) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (1 / 2) (7 / 10) (by norm_num)
      (by norm_num) (by norm_num)) (ii (7 / 10) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (7 / 10) (4 / 5) (by norm_num)
      (by norm_num) (by norm_num)) (ii (4 / 5) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (4 / 5) (9 / 10) (by norm_num)
      (by norm_num) (by norm_num)) (ii (9 / 10) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (9 / 10) (24 / 25) (by norm_num)
      (by norm_num) (by norm_num)) (ii (24 / 25) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (24 / 25) (99 / 100) (by norm_num)
      (by norm_num) (by norm_num)) (ii (99 / 100) 1 (by norm_num) le_rfl (by norm_num))]
  norm_num at g₀ g₁ g₂ g₃ g₄ g₅ g₆
  linarith

/-- At `s₀ = 3/√110 = B(1)` the slope vanishes on `[0, 1]`. -/
theorem rise_s₀ : ∫ x in (0 : ℝ)..1, edgeSlope (3 / Real.sqrt 110) x = 0 := by
  have hs : (3 / Real.sqrt 110) ^ 2 < 19 / 10 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at hx
  rw [edgeSlope_eq_zero_iff hs ⟨zero_le_one, le_rfl⟩ release_one hx]
  exact hx.2

/-- Some momentum `s ∈ (3/√110, 1723/1250]` gives total rise exactly one. -/
theorem exists_unit_rise : ∃ s ∈ Ioc (3 / Real.sqrt 110) s₁,
    ∫ x in (0 : ℝ)..1, edgeSlope s x = 1 := by
  have p := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 110)
  have s0pos : 0 < 3 / Real.sqrt 110 := by positivity
  have lt : 3 / Real.sqrt 110 < s₁ := by
    rw [div_lt_iff₀ p, s₁]
    have : (10 : ℝ) ≤ Real.sqrt 110 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have below : ∀ s ∈ Icc (3 / Real.sqrt 110) s₁, ∀ x ∈ Icc (0 : ℝ) 1, s ^ 2 < gc x := by
    intro s hs x hx
    have : s ^ 2 ≤ s₁ ^ 2 := pow_le_pow_left₀ (s0pos.le.trans hs.1) hs.2 2
    exact this.trans_lt (s₁_sq.trans_le (gc_ge hx))
  have cont := rise_continuousOn (s₀ := 3 / Real.sqrt 110) (s₁ := s₁)
    (continuousOn_const.add weight_continuousOn) (continuousOn_const.mul weight_continuousOn)
    (continuousOn_const.add (continuousOn_const.mul weight_continuousOn))
    (fun _ hx => elliptic hx.1) below
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc lt.le cont
    (show (1 : ℝ) ∈ Icc (∫ x in (0 : ℝ)..1, slopeAt ga gb gc (3 / Real.sqrt 110) x)
      (∫ x in (0 : ℝ)..1, slopeAt ga gb gc s₁ x) from ⟨by
        change (1 : ℝ) ≥ ∫ x in (0 : ℝ)..1, edgeSlope (3 / Real.sqrt 110) x
        rw [rise_s₀]
        norm_num, rise_s₁⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => ?_, hs.2⟩, e⟩
  rw [← h] at e
  change ∫ x in (0 : ℝ)..1, edgeSlope (3 / Real.sqrt 110) x = 1 at e
  rw [rise_s₀] at e
  norm_num at e

/-! ## The minimizer -/

private theorem const_integral {f : ℝ → ℝ} {p q c : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Ioo p q, f t = c) :
    IntervalIntegrable f volume p q ∧ ∫ t in p..q, f t = c * (q - p) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc p q)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne q] with t hq ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hq⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hpq (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Headline (refutes H-C2). For the prescribed two-cell metric action on the unit square with
`T = 1`, `τ = 1/2` and level `x₁ + x₂ = 2`, there are a momentum `s`, a release point `x₀ ∈ (0, 1)`,
a release time `t₀ ∈ (0, 1/2)` and a path `r` such that: `r` is Lipschitz from `(0, 0)` to `(1, 1)`
in the unit square with forward rates, first meets the level at `1/2` with `x₁ + x₂ < 2` before, has
integrable action, and costs no more than any absolutely continuous competitor in the unit square
with forward rates, the contact at `1/2` and integrable action; `r` keeps `x₂ = 0` on `[0, t₀]`,
with `x₁(t₀) = x₀`; and the velocity of `r` is not differentiable at `t₀`. The momentum has unit
rise, `x₀` is its release point, and `r` is its calibrated route. -/
theorem edge_minimizer_kink :
    ∃ s ∈ Ioo (3 / Real.sqrt 110) (Real.sqrt (19 / 10)), ∃ x₀ ∈ Ioo (0 : ℝ) 1,
      ∃ t₀ ∈ Ioo (0 : ℝ) (1 / 2), ∃ r : ℝ → Coord,
      (ActiveControls.Lipschitz r 0 1 ∧ AC r 0 1 ∧ r 0 = (0, 0) ∧ r 1 = (1, 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2) ∧
        (r (1 / 2)).1 + (r (1 / 2)).2 = 2 ∧
        (∀ t ∈ Ico (0 : ℝ) (1 / 2), (r t).1 + (r t).2 < 2) ∧
        IntegrableOn (fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
          ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1))) (Ioc 0 1)) ∧
      (∀ r' : ℝ → Coord, AC r' 0 1 → r' 0 = (0, 0) →
        (∀ t ∈ Icc (0 : ℝ) 1, r' t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2) →
        (r' (1 / 2)).1 + (r' (1 / 2)).2 = 2 →
        IntegrableOn (fun t => ((rate r' t).1 ^ 2 + (rate r' t).2 ^ 2) / 64 +
          ((rate r' t).1 + 3 * (rate r' t).2) ^ 2 / (64 * (1 + 9 * (r' t).1))) (Ioc 0 1) →
        ∫ t in (0 : ℝ)..1, (((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
          ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1))) ≤
        ∫ t in (0 : ℝ)..1, (((rate r' t).1 ^ 2 + (rate r' t).2 ^ 2) / 64 +
          ((rate r' t).1 + 3 * (rate r' t).2) ^ 2 / (64 * (1 + 9 * (r' t).1)))) ∧
      (∀ t ∈ Icc (0 : ℝ) t₀, (r t).2 = 0) ∧ (r t₀).1 = x₀ ∧
      ¬ DifferentiableAt ℝ (rate r) t₀ ∧
      (∫ x in (0 : ℝ)..1, edgeSlope s x = 1) ∧ release x₀ = s ∧
      ∃ h : Admissible ga gb gc s, r = h.route (1 / 2) := by
  obtain ⟨s, ⟨lo, hi⟩, rise⟩ := exists_unit_rise
  have s0 : 0 < s := (by positivity : (0 : ℝ) < 3 / Real.sqrt 110).trans lo
  have hs : s ^ 2 < 19 / 10 := (pow_le_pow_left₀ s0.le hi 2).trans_lt s₁_sq
  have sP : s < Real.sqrt (19 / 10) := (Real.lt_sqrt s0.le).2 hs
  obtain ⟨x₀, ⟨hx₀, e, zero, -, kink⟩, -⟩ := edge_release lo hs
  have h := edge_admissible hs
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨lip, ac, r0, r1, mem, fw, rτ, before, formEq, after⟩ :=
    h.route_spec hτ (by norm_num : (1 / 2 : ℝ) < 1) rise
  set r := h.route (1 / 2)
  set ℓ := arc ga gb gc s 1
  set E := fun t => ((rate r t).1 ^ 2 + (rate r t).2 ^ 2) / 64 +
    ((rate r t).1 + 3 * (rate r t).2) ^ 2 / (64 * (1 + 9 * (r t).1)) with hE
  have left : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), E t = ℓ ^ 2 / 16 := by
    intro t ht
    have mt := mem t ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
    simp only [hE]
    rw [edge_action_eq mt.1.1, formEq t ht]
    ring
  have right : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, E t = 0 := by
    intro t ht
    simp only [hE]
    rw [after t ht]
    norm_num
  obtain ⟨iL, vL⟩ := const_integral (by norm_num : (0 : ℝ) ≤ 1 / 2) left
  obtain ⟨iR, vR⟩ := const_integral (by norm_num : (1 / 2 : ℝ) ≤ 1) right
  have total : ∫ t in (0 : ℝ)..1, E t = ℓ ^ 2 / 32 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
    ring
  have ellEq : ℓ = (∫ x in (0 : ℝ)..1, edgeCost s x) + s := by
    have := h.ell_eq
    change ℓ = (∫ x in (0 : ℝ)..1, edgeCost s x) + s * ∫ x in (0 : ℝ)..1, edgeSlope s x
      at this
    rw [this, rise, mul_one]
  set t₀ := Admissible.passage (a := ga) (b := gb) (c := gc) (s := s) (1 / 2) x₀
  have ht₀ := h.passage_mem hτ hx₀
  have cl : h.clock (1 / 2) t₀ = x₀ := h.clock_passage hτ x₀
  refine ⟨s, ⟨lo, sP⟩, x₀, hx₀, t₀, ht₀, r, ⟨lip, ac, r0, r1, mem, fw, ?_, ?_,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR)⟩, ?_, ?_, ?_,
    h.rate_not_differentiableAt hτ hx₀ kink, rise, e, h, rfl⟩
  · rw [rτ]
    norm_num
  · intro t ht
    have m := mem t ⟨ht.1, ht.2.le.trans (by norm_num)⟩
    linarith [before t ht, m.2.2]
  · intro r' hr' start' states' forward' hit' finite'
    change ∫ t in (0 : ℝ)..1, E t ≤ _
    rw [total, ellEq]
    exact edge_lower s0.le hs hr' start' states' forward' hit' finite'
  · intro t ht
    have ht' : t ≤ 1 / 2 := ht.2.trans ht₀.2.le
    have mt := h.clock_mem hτ ⟨ht.1, ht'⟩
    have le : h.clock (1 / 2) t ≤ x₀ := by
      rw [← cl]
      exact (h.clock_strictMono hτ).monotone ht.2
    rw [show r t = _ from h.route_left ht']
    change height ga gb gc s (h.clock (1 / 2) t) = 0
    unfold height
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le mt.1] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans mt.2⟩
    rw [frozen_eq hx']
    exact (edgeSlope_eq_zero_iff hs ⟨hx₀.1.le, hx₀.2.le⟩ e hx').2 (hx.2.trans le)
  · rw [show r t₀ = _ from h.route_left ht₀.2.le]
    exact cl

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Boundary
