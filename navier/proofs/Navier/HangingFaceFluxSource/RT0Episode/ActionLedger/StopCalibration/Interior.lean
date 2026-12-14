import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.BoundaryOptimum

/-! # An interior stop: the three-cell instance

Unit square, `T = 1`, `τ = 1/2`, level `x₁ + x₂ = 2`. Masses `1`, `1 + 16x₁`, `17 - 16x₁`;
numerators `[[101, 10], [10, 1]]` and twice `v vᵀ` with `v = (40, -1)`; common scale `1/32768`.
Without the scale, `a = 101 + 1600k`, `b = 10 - 40k`, `c = 1 + k` with
`k = 1/(1 + 16x) + 1/(17 - 16x)`, symmetric about `x = 1/2`. As in the two-cell model this is a
prescribed metric: the rank-one forms vanish along `(1, 40)`, where the mass slopes are `±16`,
so the displayed cells are not landed RT₀ cells. Thresholds and momenta refer to the unscaled
coefficients.

`b < 0` at `x = 0` and `b > 0` at `x = 1/2`. The threshold `b/√a` strictly decreases in `k`, with
derivative `(-12040 - 32000k)/a^{3/2}`. For a momentum `s` between the threshold at `x = 0` and
`0` the calibrated slope vanishes exactly on a central interval `[x₀, 1 - x₀]`,
`0 < x₀ < 1/2`. At `s = 0` the slope is `max(0, (40k - 10)/(1 + k)) ≥ 290/71` on `[0, 1/8]` and
on `[7/8, 1]`, so the rise is at least `145/142 > 1`. Continuity gives a momentum with unit rise.
Its calibrated route is a minimizer that stops `x₂` at height `1/2` while `x₁` crosses
`[x₀, 1 - x₀]`, a segment in the interior of the square.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Interior

open PotentialLower (Coord rate AC)
open Slope Route

noncomputable section

/-- `k = 1/(1 + 16x) + 1/(17 - 16x)`, the summed reciprocal masses of the rank-one cells. -/
def weight (x : ℝ) : ℝ := 1 / (1 + 16 * x) + 1 / (17 - 16 * x)

def ia (x : ℝ) : ℝ := 101 + 1600 * weight x

def ib (x : ℝ) : ℝ := 10 - 40 * weight x

def ic (x : ℝ) : ℝ := 1 + weight x

/-- The threshold as a function of `k`: `B(k) = (10 - 40k)/√(101 + 1600k)`. -/
def thresholdK (k : ℝ) : ℝ := threshold (101 + 1600 * k) (10 - 40 * k)

/-- The release threshold `B(k(x))`. -/
def release (x : ℝ) : ℝ := thresholdK (weight x)

/-- The calibrated slope `u_s(x)`. -/
def midSlope (s x : ℝ) : ℝ := slope (ia x) (ib x) (ic x) s

/-- `φ_s(x) = min_{u ≥ 0} (F(x, u) - su)`. -/
def midCost (s x : ℝ) : ℝ := cost (ia x) (ib x) (ic x) s

/-! ## The weight -/

theorem weight_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    weight x = 18 / (17 + 256 * (x * (1 - x))) := by
  have h₁ : 1 + 16 * x ≠ 0 := by linarith [hx.1]
  have h₂ : 17 - 16 * x ≠ 0 := by linarith [hx.2]
  have h₃ : 17 + 256 * (x * (1 - x)) ≠ 0 := by nlinarith [hx.1, hx.2]
  unfold weight
  rw [div_add_div _ _ h₁ h₂, div_eq_div_iff (mul_ne_zero h₁ h₂) h₃]
  ring

theorem weight_symm (x : ℝ) : weight (1 - x) = weight x := by
  unfold weight
  ring_nf

theorem weight_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 2 / 9 ≤ weight x ∧ weight x ≤ 18 / 17 := by
  rw [weight_eq hx]
  have p : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  have q : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

theorem weight_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < weight x :=
  lt_of_lt_of_le (by norm_num) (weight_bounds hx).1

theorem weight_strictAntiOn : StrictAntiOn weight (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
  rw [weight_eq hx', weight_eq hy']
  have p : 0 ≤ x * (1 - x) := mul_nonneg hx'.1 (by linarith [hx'.2])
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  nlinarith [mul_pos (sub_pos.2 hxy) (by linarith [hy.2] : (0 : ℝ) < 1 - x - y)]

theorem weight_continuousOn : ContinuousOn weight (Icc 0 1) := by
  have h₁ : ContinuousOn (fun x : ℝ => 1 / (1 + 16 * x)) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun x hx => by linarith [hx.1]
  have h₂ : ContinuousOn (fun x : ℝ => 1 / (17 - 16 * x)) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun x hx => by linarith [hx.2]
  exact h₁.add h₂

theorem weight_zero : weight 0 = 18 / 17 := by norm_num [weight]

theorem weight_half : weight (1 / 2) = 2 / 9 := by norm_num [weight]

/-! ## Coefficients and the threshold -/

theorem elliptic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Elliptic (ia x) (ib x) (ic x) := by
  have k := weight_pos hx
  refine ⟨by unfold ia; positivity, ?_⟩
  unfold ia ib ic
  nlinarith

/-- `ac - b² = 1 + 2501k`. -/
theorem det_eq (x : ℝ) : ia x * ic x - ib x ^ 2 = 1 + 2501 * weight x := by
  unfold ia ib ic
  ring

theorem ib_signs : ib 0 < 0 ∧ 0 < ib (1 / 2) := by
  constructor <;> norm_num [ib, weight]

/-- `B'(k) = (-12040 - 32000k)/(a√a)`. -/
theorem thresholdK_hasDerivAt {k : ℝ} (hk : 0 ≤ k) :
    HasDerivAt thresholdK ((-12040 - 32000 * k) /
      ((101 + 1600 * k) * Real.sqrt (101 + 1600 * k))) k := by
  have ha : HasDerivAt (fun k : ℝ => 101 + 1600 * k) 1600 k := by
    simpa using ((hasDerivAt_id' k).const_mul (1600 : ℝ)).const_add 101
  have hb : HasDerivAt (fun k : ℝ => 10 - 40 * k) (-40) k := by
    simpa using ((hasDerivAt_id' k).const_mul (40 : ℝ)).const_sub 10
  have d := threshold_hasDerivAt ha hb (by positivity : (0 : ℝ) < 101 + 1600 * k)
  refine d.congr_deriv ?_
  have p := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 101 + 1600 * k)
  field_simp
  ring

theorem thresholdK_strictAntiOn : StrictAntiOn thresholdK (Ici 0) := by
  have cont : ContinuousOn thresholdK (Ici 0) := fun k hk =>
    (thresholdK_hasDerivAt hk).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) cont fun k hk => ?_
  rw [interior_Ici] at hk
  have hk' : (0 : ℝ) ≤ k := le_of_lt hk
  rw [(thresholdK_hasDerivAt hk').deriv]
  have p := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 101 + 1600 * k)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem release_strictMonoOn : StrictMonoOn release (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have kx := (weight_pos ⟨hx.1, hx.2.trans (by norm_num)⟩).le
  have ky := (weight_pos ⟨hy.1, hy.2.trans (by norm_num)⟩).le
  exact thresholdK_strictAntiOn (show (0 : ℝ) ≤ weight y from ky)
    (show (0 : ℝ) ≤ weight x from kx) (weight_strictAntiOn hx hy hxy)

theorem release_continuousOn : ContinuousOn release (Icc 0 1) := by
  have hw := weight_continuousOn
  refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul hw))
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul hw)))
    fun x hx => (Real.sqrt_pos.2 (by linarith [weight_pos hx])).ne'

theorem release_symm (x : ℝ) : release (1 - x) = release x := by
  rw [release, release, weight_symm]

theorem release_eq (x : ℝ) : release x = threshold (ia x) (ib x) := rfl

/-- The threshold at the ends, `B(18/17) = -550/√518789`, is negative with square below one. -/
theorem release_zero_bounds : release 0 < 0 ∧ release 0 ^ 2 < 1 := by
  have e : release 0 = (10 - 40 * (18 / 17)) / Real.sqrt (101 + 1600 * (18 / 17)) := by
    rw [release, weight_zero]
    rfl
  have p := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 101 + 1600 * (18 / 17))
  rw [e]
  constructor
  · exact div_neg_of_neg_of_pos (by norm_num) p
  · rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem release_half_pos : 0 < release (1 / 2) := by
  have e : release (1 / 2) = (10 - 40 * (2 / 9)) / Real.sqrt (101 + 1600 * (2 / 9)) := by
    rw [release, weight_half]
    rfl
  rw [e]
  exact div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))

/-! ## The central stopped interval -/

theorem midSlope_symm (s x : ℝ) : midSlope s (1 - x) = midSlope s x := by
  simp only [midSlope, ia, ib, ic, weight_symm]

private theorem sq_lt_ic {s x : ℝ} (hs : s ^ 2 < 1) (hx : x ∈ Icc (0 : ℝ) 1) : s ^ 2 < ic x := by
  unfold ic
  linarith [weight_pos hx]

/-- For a momentum between the end threshold and zero there is a unique `x₀ ∈ (0, 1/2)` with
`B(x₀) = s`, and on `[0, 1]` the calibrated slope vanishes exactly on `[x₀, 1 - x₀]`. -/
theorem central_stop {s : ℝ} (lo : release 0 < s) (hi : s ≤ 0) :
    ∃ x₀ ∈ Ioo (0 : ℝ) (1 / 2), release x₀ = s ∧
      ∀ x ∈ Icc (0 : ℝ) 1, midSlope s x = 0 ↔ x ∈ Icc x₀ (1 - x₀) := by
  have hs : s ^ 2 < 1 := by
    have := release_zero_bounds.2
    nlinarith [release_zero_bounds.1]
  have mem : s ∈ Ioo (release 0) (release (1 / 2)) := ⟨lo, hi.trans_lt release_half_pos⟩
  obtain ⟨x₀, hx₀, e⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (release_continuousOn.mono (Icc_subset_Icc le_rfl (by norm_num))) mem
  refine ⟨x₀, hx₀, e, fun x hx => ?_⟩
  have m₀ : x₀ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx₀.1.le, hx₀.2.le⟩
  have zero_iff {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) : midSlope s y = 0 ↔ x₀ ≤ y := by
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    rw [midSlope, (elliptic hy').slope_eq_zero_iff (sq_lt_ic hs hy'), ← release_eq, ← e]
    exact release_strictMonoOn.le_iff_le m₀ hy
  rcases le_total x (1 / 2) with h | h
  · rw [zero_iff ⟨hx.1, h⟩]
    constructor
    · intro h'
      exact ⟨h', by linarith [hx₀.2]⟩
    · exact fun h' => h'.1
  · rw [← midSlope_symm, zero_iff ⟨by linarith [hx.2], by linarith⟩]
    constructor
    · intro h'
      exact ⟨by linarith [hx₀.2], by linarith⟩
    · intro h'
      linarith [h'.2]

/-! ## The rise at zero momentum -/

theorem midSlope_zero (x : ℝ) : midSlope 0 x = max 0 ((40 * weight x - 10) / (1 + weight x)) := by
  simp only [midSlope, Slope.slope, Slope.root, ib, ic, zero_mul, zero_div, add_zero]
  congr 1
  ring

/-- On `[0, 1/8]` and on `[7/8, 1]`, `k ≥ 20/51` and the zero-momentum slope is at least
`290/71`. -/
theorem midSlope_zero_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 8) ∪ Icc (7 / 8) 1) :
    290 / 71 ≤ midSlope 0 x := by
  have key {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 8)) : 290 / 71 ≤ midSlope 0 y := by
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    have k : 20 / 51 ≤ weight y := by
      unfold weight
      have a : 1 / 3 ≤ 1 / (1 + 16 * y) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [hy.1])]
        linarith [hy.2]
      have b : 1 / 17 ≤ 1 / (17 - 16 * y) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [hy.2])]
        linarith [hy.1]
      linarith
    rw [midSlope_zero]
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (by linarith [weight_pos hy'])]
    linarith
  rcases hx with h | h
  · exact key h
  · rw [← sub_sub_cancel 1 x, midSlope_symm]
    exact key ⟨by linarith [h.2], by linarith [h.1]⟩

theorem midSlope_continuousOn {s : ℝ} (hs : s ^ 2 < 1) :
    ContinuousOn (midSlope s) (Icc 0 1) :=
  (Admissible.slope_continuousOn (a := ia) (b := ib) (c := ic) (s := s)
    ⟨continuousOn_const.add (continuousOn_const.mul weight_continuousOn),
     continuousOn_const.sub (continuousOn_const.mul weight_continuousOn),
     continuousOn_const.add weight_continuousOn, fun _ hx => elliptic hx,
     fun _ hx => sq_lt_ic hs hx⟩)

/-- At zero momentum the total rise is at least `145/142 > 1`. -/
theorem rise_zero : 145 / 142 ≤ ∫ x in (0 : ℝ)..1, midSlope 0 x := by
  have cont := midSlope_continuousOn (s := 0) (by norm_num)
  have ii (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
      IntervalIntegrable (midSlope 0) volume p q :=
    (cont.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have g₁ : 290 / 71 * (1 / 8 - 0) ≤ ∫ x in (0 : ℝ)..1 / 8, midSlope 0 x := by
    have := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (ii 0 (1 / 8) le_rfl (by norm_num) (by norm_num)) fun x hx => midSlope_zero_ge (Or.inl hx)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have g₂ : 0 ≤ ∫ x in (1 / 8 : ℝ)..7 / 8, midSlope 0 x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => le_max_left _ _
  have g₃ : 290 / 71 * (1 - 7 / 8) ≤ ∫ x in (7 / 8 : ℝ)..1, midSlope 0 x := by
    have := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (ii (7 / 8) 1 (by norm_num) le_rfl (by norm_num)) fun x hx => midSlope_zero_ge (Or.inr hx)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (1 / 8) le_rfl (by norm_num)
      (by norm_num)) (ii (1 / 8) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (1 / 8) (7 / 8) (by norm_num)
      (by norm_num) (by norm_num)) (ii (7 / 8) 1 (by norm_num) le_rfl (by norm_num))]
  linarith

/-- At the end threshold the slope vanishes on `[0, 1]`. -/
theorem rise_release_zero : ∫ x in (0 : ℝ)..1, midSlope (release 0) x = 0 := by
  have hs := release_zero_bounds.2
  refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at hx
  rw [midSlope, (elliptic hx).slope_eq_zero_iff (sq_lt_ic hs hx), ← release_eq]
  rcases le_total x (1 / 2) with h | h
  · exact release_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx.1, h⟩ hx.1
  · rw [← release_symm x]
    exact release_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩
      ⟨by linarith [hx.2], by linarith⟩ (by linarith [hx.2])

/-- Some momentum strictly between the end threshold and zero gives unit rise. -/
theorem exists_unit_rise : ∃ s ∈ Ioo (release 0) 0, ∫ x in (0 : ℝ)..1, midSlope s x = 1 := by
  obtain ⟨neg, sq⟩ := release_zero_bounds
  have below : ∀ s ∈ Icc (release 0) 0, ∀ x ∈ Icc (0 : ℝ) 1, s ^ 2 < ic x := by
    intro s hs x hx
    have : s ^ 2 ≤ release 0 ^ 2 := by nlinarith [hs.1, hs.2]
    exact sq_lt_ic (this.trans_lt sq) hx
  have cont := rise_continuousOn (s₀ := release 0) (s₁ := 0)
    (continuousOn_const.add (continuousOn_const.mul weight_continuousOn))
    (continuousOn_const.sub (continuousOn_const.mul weight_continuousOn))
    (continuousOn_const.add weight_continuousOn) (fun _ hx => elliptic hx) below
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc neg.le cont
    (show (1 : ℝ) ∈ Icc (∫ x in (0 : ℝ)..1, slopeAt ia ib ic (release 0) x)
      (∫ x in (0 : ℝ)..1, slopeAt ia ib ic 0 x) from ⟨by
        change (1 : ℝ) ≥ ∫ x in (0 : ℝ)..1, midSlope (release 0) x
        rw [rise_release_zero]
        norm_num, by
        change (1 : ℝ) ≤ ∫ x in (0 : ℝ)..1, midSlope 0 x
        linarith [rise_zero]⟩)
  change ∫ x in (0 : ℝ)..1, midSlope s x = 1 at e
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => ?_, lt_of_le_of_ne hs.2 fun h => ?_⟩, e⟩
  · rw [← h, rise_release_zero] at e
    norm_num at e
  · rw [h] at e
    linarith [rise_zero]

/-! ## The calibrated lower bound and the minimizer -/

/-- The three-cell action density is the form `[[a, b], [b, c]]` over `32768`. -/
theorem mid_action_eq {x v : Coord} (hx : x.1 ∈ Icc (0 : ℝ) 1) :
    (101 * v.1 ^ 2 + 20 * v.1 * v.2 + v.2 ^ 2) / 32768 +
      (40 * v.1 - v.2) ^ 2 / (32768 * (1 + 16 * x.1)) +
      (40 * v.1 - v.2) ^ 2 / (32768 * (17 - 16 * x.1)) = form ia ib ic x v / 32768 := by
  have h₁ : 1 + 16 * x.1 ≠ 0 := by linarith [hx.1]
  have h₂ : 17 - 16 * x.1 ≠ 0 := by linarith [hx.2]
  simp only [form, ia, ib, ic, weight]
  field_simp
  ring

/-- Lower bound (Part 3). For `B(k(0)) < s ≤ 0`, every absolutely continuous path from
`(0, 0)` on `[0, 1]` in the unit square with forward rates, meeting `x₁ + x₂ = 2` at time
`1/2`, with integrable action, has action at least `(∫₀¹ φ_s + s)²/16384`. -/
theorem mid_lower {s : ℝ} (lo : release 0 < s) (hi : s ≤ 0) {r : ℝ → Coord}
    (hr : AC r 0 1) (start : r 0 = (0, 0))
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 2)).1 + (r (1 / 2)).2 = 2)
    (finite : IntegrableOn (fun t => (101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
      (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
      (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
      (32768 * (17 - 16 * (r t).1))) (Ioc 0 1)) :
    ((∫ x in (0 : ℝ)..1, midCost s x) + s) ^ 2 / 16384 ≤
      ∫ t in (0 : ℝ)..1, ((101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
        (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
        (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
        (32768 * (17 - 16 * (r t).1))) := by
  have hs : s ^ 2 < 1 := by
    have := release_zero_bounds.2
    nlinarith [release_zero_bounds.1]
  have s1 : -1 < s := by nlinarith
  set E := fun t => (101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
      (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
      (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
      (32768 * (17 - 16 * (r t).1)) with hE
  have half : r (1 / 2) = (1, 1) := by
    have h := states (1 / 2) (by norm_num)
    exact Prod.ext (by linarith [h.1.2, h.2.2]) (by linarith [h.1.2, h.2.2])
  have eqForm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      E t = form ia ib ic (r t) (rate r t) / 32768 :=
    mid_action_eq (states t ht).1
  have Enonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ E t := by
    rw [eqForm t ht]
    have hx := (states t ht).1
    exact div_nonneg (form_nonneg (elliptic hx).pos (elliptic hx).det _) (by norm_num)
  have sub : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have finL : IntegrableOn E (Ioc 0 (1 / 2)) :=
    finite.mono_set (Ioc_subset_Ioc le_rfl (by norm_num))
  have finR : IntegrableOn E (Ioc (1 / 2) 1) :=
    finite.mono_set (Ioc_subset_Ioc (by norm_num) le_rfl)
  have formFin : IntegrableOn (fun t => form ia ib ic (r t) (rate r t)) (Ioc 0 (1 / 2)) := by
    refine IntegrableOn.congr_fun (finL.const_mul 32768) (fun t ht => ?_) measurableSet_Ioc
    change 32768 * E t = form ia ib ic (r t) (rate r t)
    rw [eqForm t ⟨ht.1.le, ht.2.trans (by norm_num)⟩]
    ring
  have costGe (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ midCost s x := by
    refine le_trans ?_ ((elliptic hx).cost_ge hi)
    rw [det_eq]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by unfold ic; linarith [weight_pos hx])]
    unfold ic
    nlinarith [weight_pos hx]
  have nonneg : 0 ≤ (∫ x in (0 : ℝ)..1, midCost s x) + s := by
    have : (1 : ℝ) * (1 - 0) ≤ ∫ x in (0 : ℝ)..1, midCost s x := by
      have ci : IntervalIntegrable (midCost s) volume 0 1 :=
        (Admissible.cost_continuousOn (a := ia) (b := ib) (c := ic) (s := s)
          ⟨continuousOn_const.add (continuousOn_const.mul weight_continuousOn),
           continuousOn_const.sub (continuousOn_const.mul weight_continuousOn),
           continuousOn_const.add weight_continuousOn, fun _ hx => elliptic hx,
           fun _ hx => sq_lt_ic hs hx⟩).intervalIntegrable_of_Icc zero_le_one
      have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ci costGe
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    linarith
  have act := calibration_action (a := ia) (b := ib) (c := ic) (φ := midCost s)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (Admissible.cost_continuousOn (a := ia) (b := ib) (c := ic) (s := s)
      ⟨continuousOn_const.add (continuousOn_const.mul weight_continuousOn),
       continuousOn_const.sub (continuousOn_const.mul weight_continuousOn),
       continuousOn_const.add weight_continuousOn, fun _ hx => elliptic hx,
       fun _ hx => sq_lt_ic hs hx⟩)
    (fun x hx u hu => (elliptic hx).cost_le (sq_lt_ic hs hx) hu)
    (fun x _ => hi.trans (Real.sqrt_nonneg _))
    (fun x hx => ⟨(elliptic hx).pos, (elliptic hx).det⟩) nonneg
    (hr.mono sub) start half (fun t ht => (states t ⟨ht.1, ht.2.trans (by norm_num)⟩).1)
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl (by norm_num)) forward) formFin
  have iL := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 finL
  have iR := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).2 finR
  have left : ∫ t in (0 : ℝ)..1 / 2, E t =
      (∫ t in (0 : ℝ)..1 / 2, form ia ib ic (r t) (rate r t)) / 32768 := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact eqForm t ⟨ht.1, ht.2.trans (by norm_num)⟩
  have right : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, E t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      Enonneg t ⟨(show (0 : ℝ) ≤ 1 / 2 by norm_num).trans ht.1, ht.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, left]
  rw [sub_zero] at act
  have : ((∫ x in (0 : ℝ)..1, midCost s x) + s) ^ 2 / (1 / 2) =
      2 * ((∫ x in (0 : ℝ)..1, midCost s x) + s) ^ 2 := by ring
  rw [this] at act
  linarith

theorem mid_admissible {s : ℝ} (hs : s ^ 2 < 1) : Admissible ia ib ic s where
  ca := continuousOn_const.add (continuousOn_const.mul weight_continuousOn)
  cb := continuousOn_const.sub (continuousOn_const.mul weight_continuousOn)
  cc := continuousOn_const.add weight_continuousOn
  elliptic := fun _ hx => elliptic hx
  below := fun _ hx => sq_lt_ic hs hx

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

/-- With unit rise and a symmetric slope, the half rise is `1/2`. -/
theorem half_rise {s : ℝ} (hs : s ^ 2 < 1) (rise : ∫ x in (0 : ℝ)..1, midSlope s x = 1) :
    ∫ x in (0 : ℝ)..1 / 2, midSlope s x = 1 / 2 := by
  have cont := midSlope_continuousOn hs
  have i₁ := (cont.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have i₂ := (cont.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have mirror : ∫ x in (1 / 2 : ℝ)..1, midSlope s x = ∫ x in (0 : ℝ)..1 / 2, midSlope s x := by
    have e := intervalIntegral.integral_comp_sub_left (fun x => midSlope s x)
      (a := 1 / 2) (b := 1) (1 : ℝ)
    simp only [midSlope_symm] at e
    rw [e]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, mirror] at rise
  linarith

/-- Headline (refutes H-S). For the prescribed three-cell metric action on the unit square with
`T = 1`, `τ = 1/2` and level `x₁ + x₂ = 2`, there are a momentum `s < 0`, a point `x₀ ∈ (0, 1/2)`,
times `0 < t₁ < t₂ < 1/2` and a path `r` such that: `r` is Lipschitz from `(0, 0)` to `(1, 1)` in
the unit square with forward rates, first meets the level at `1/2` with `x₁ + x₂ < 2` before, has
integrable action, and costs no more than any absolutely continuous competitor in the unit square
with forward rates, the contact at `1/2` and integrable action; and on `[t₁, t₂]` it keeps
`x₂ = 1/2` with zero rate while `x₁` runs from `x₀` to `1 - x₀`. That segment lies in the interior
of the square. The momentum has unit rise, `x₀` is its release point, and `r` is its calibrated
route. -/
theorem interior_minimizer_stop :
    ∃ s ∈ Ioo (release 0) 0, ∃ x₀ ∈ Ioo (0 : ℝ) (1 / 2), ∃ t₁ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ t₂ ∈ Ioo t₁ (1 / 2), ∃ r : ℝ → Coord,
      (ActiveControls.Lipschitz r 0 1 ∧ AC r 0 1 ∧ r 0 = (0, 0) ∧ r 1 = (1, 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2) ∧
        (r (1 / 2)).1 + (r (1 / 2)).2 = 2 ∧
        (∀ t ∈ Ico (0 : ℝ) (1 / 2), (r t).1 + (r t).2 < 2) ∧
        IntegrableOn (fun t => (101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
          (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
          (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
          (32768 * (17 - 16 * (r t).1))) (Ioc 0 1)) ∧
      (∀ r' : ℝ → Coord, AC r' 0 1 → r' 0 = (0, 0) →
        (∀ t ∈ Icc (0 : ℝ) 1, r' t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2) →
        (r' (1 / 2)).1 + (r' (1 / 2)).2 = 2 →
        IntegrableOn (fun t => (101 * (rate r' t).1 ^ 2 + 20 * (rate r' t).1 * (rate r' t).2 +
          (rate r' t).2 ^ 2) / 32768 + (40 * (rate r' t).1 - (rate r' t).2) ^ 2 /
          (32768 * (1 + 16 * (r' t).1)) + (40 * (rate r' t).1 - (rate r' t).2) ^ 2 /
          (32768 * (17 - 16 * (r' t).1))) (Ioc 0 1) →
        ∫ t in (0 : ℝ)..1, ((101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
          (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
          (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
          (32768 * (17 - 16 * (r t).1))) ≤
        ∫ t in (0 : ℝ)..1, ((101 * (rate r' t).1 ^ 2 + 20 * (rate r' t).1 * (rate r' t).2 +
          (rate r' t).2 ^ 2) / 32768 + (40 * (rate r' t).1 - (rate r' t).2) ^ 2 /
          (32768 * (1 + 16 * (r' t).1)) + (40 * (rate r' t).1 - (rate r' t).2) ^ 2 /
          (32768 * (17 - 16 * (r' t).1)))) ∧
      (∀ t ∈ Icc t₁ t₂, (r t).2 = 1 / 2 ∧ (r t).1 ∈ Icc x₀ (1 - x₀)) ∧
      (∀ t ∈ Ioo t₁ t₂, (rate r t).2 = 0) ∧ (r t₁).1 = x₀ ∧ (r t₂).1 = 1 - x₀ ∧
      (∫ x in (0 : ℝ)..1, midSlope s x = 1) ∧ release x₀ = s ∧
      ∃ h : Admissible ia ib ic s, r = h.route (1 / 2) := by
  obtain ⟨s, ⟨lo, hi⟩, rise⟩ := exists_unit_rise
  have hs : s ^ 2 < 1 := by
    have := release_zero_bounds.2
    nlinarith [release_zero_bounds.1]
  obtain ⟨x₀, hx₀, e, zero⟩ := central_stop lo hi.le
  have h := mid_admissible hs
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨lip, ac, r0, r1, mem, fw, rτ, before, formEq, after⟩ :=
    h.route_spec hτ (by norm_num : (1 / 2 : ℝ) < 1) rise
  set r := h.route (1 / 2)
  set ℓ := arc ia ib ic s 1
  set E := fun t => (101 * (rate r t).1 ^ 2 + 20 * (rate r t).1 * (rate r t).2 +
    (rate r t).2 ^ 2) / 32768 + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
    (32768 * (1 + 16 * (r t).1)) + (40 * (rate r t).1 - (rate r t).2) ^ 2 /
    (32768 * (17 - 16 * (r t).1)) with hE
  have left : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), E t = ℓ ^ 2 / 8192 := by
    intro t ht
    have mt := mem t ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
    simp only [hE]
    rw [mid_action_eq mt.1, formEq t ht]
    ring
  have right : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, E t = 0 := by
    intro t ht
    simp only [hE]
    rw [after t ht]
    norm_num
  obtain ⟨iL, vL⟩ := const_integral (by norm_num : (0 : ℝ) ≤ 1 / 2) left
  obtain ⟨iR, vR⟩ := const_integral (by norm_num : (1 / 2 : ℝ) ≤ 1) right
  have total : ∫ t in (0 : ℝ)..1, E t = ℓ ^ 2 / 16384 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
    ring
  have ellEq : ℓ = (∫ x in (0 : ℝ)..1, midCost s x) + s := by
    have := h.ell_eq
    change ℓ = (∫ x in (0 : ℝ)..1, midCost s x) + s * ∫ x in (0 : ℝ)..1, midSlope s x
      at this
    rw [this, rise, mul_one]
  have hx₁ : 1 - x₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hx₀' : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hx₀.1, hx₀.2.trans (by norm_num)⟩
  set t₁ := Admissible.passage (a := ia) (b := ib) (c := ic) (s := s) (1 / 2) x₀
  set t₂ := Admissible.passage (a := ia) (b := ib) (c := ic) (s := s) (1 / 2) (1 - x₀)
  have ht₁ := h.passage_mem hτ hx₀'
  have ht₂ := h.passage_mem hτ hx₁
  have c₁ : h.clock (1 / 2) t₁ = x₀ := h.clock_passage hτ x₀
  have c₂ : h.clock (1 / 2) t₂ = 1 - x₀ := h.clock_passage hτ (1 - x₀)
  have lt : t₁ < t₂ := by
    have := h.ell_pos
    have a := h.arc_strictMono (show x₀ < 1 - x₀ by linarith [hx₀.2])
    show arc ia ib ic s x₀ * (1 / 2) / ℓ < arc ia ib ic s (1 - x₀) * (1 / 2) / ℓ
    gcongr
  have clockMem {t : ℝ} (ht : t ∈ Icc t₁ t₂) : h.clock (1 / 2) t ∈ Icc x₀ (1 - x₀) := by
    have m := (h.clock_strictMono hτ).monotone
    exact ⟨c₁ ▸ m ht.1, c₂ ▸ m ht.2⟩
  have zeroOn {y : ℝ} (hy : y ∈ Icc x₀ (1 - x₀)) : midSlope s y = 0 :=
    (zero y ⟨hx₀.1.le.trans hy.1, hy.2.trans (by linarith [hx₀.1])⟩).2 hy
  have heightMid {y : ℝ} (hy : y ∈ Icc x₀ (1 - x₀)) : height ia ib ic s y = 1 / 2 := by
    have fc := frozen_continuous (Admissible.slope_continuousOn h)
    have split := intervalIntegral.integral_add_adjacent_intervals
      (fc.intervalIntegrable (μ := volume) 0 (1 / 2))
      (fc.intervalIntegrable (μ := volume) (1 / 2) y)
    have tail : ∫ z in (1 / 2 : ℝ)..y, frozen (slopeAt ia ib ic s) z = 0 := by
      refine (intervalIntegral.integral_congr fun z hz => ?_).trans intervalIntegral.integral_zero
      have hz' : z ∈ Icc x₀ (1 - x₀) := by
        rcases le_total (1 / 2) y with hy' | hy'
        · rw [uIcc_of_le hy'] at hz
          exact ⟨by linarith [hz.1, hx₀.2], hz.2.trans hy.2⟩
        · rw [uIcc_of_ge hy'] at hz
          exact ⟨hy.1.trans hz.1, by linarith [hz.2, hx₀.2]⟩
      have hz'' : z ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1.le.trans hz'.1, hz'.2.trans (by linarith [hx₀.1])⟩
      rw [frozen_eq hz'']
      exact zeroOn hz'
    have headEq : ∫ z in (0 : ℝ)..1 / 2, frozen (slopeAt ia ib ic s) z =
        ∫ z in (0 : ℝ)..1 / 2, midSlope s z := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (by norm_num)] at hz
      exact frozen_eq ⟨hz.1, hz.2.trans (by norm_num)⟩
    unfold height
    rw [← split, tail, headEq, half_rise hs rise, add_zero]
  refine ⟨s, ⟨lo, hi⟩, x₀, hx₀, t₁, ht₁, t₂, ⟨lt, ht₂.2⟩, r,
    ⟨lip, ac, r0, r1, mem, fw, ?_, ?_,
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR)⟩,
    ?_, ?_, ?_, ?_, ?_, rise, e, h, rfl⟩
  · rw [rτ]
    norm_num
  · intro t ht
    have m := mem t ⟨ht.1, ht.2.le.trans (by norm_num)⟩
    linarith [before t ht, m.2.2]
  · intro r' hr' start' states' forward' hit' finite'
    change ∫ t in (0 : ℝ)..1, E t ≤ _
    rw [total, ellEq]
    exact mid_lower lo hi.le hr' start' states' forward' hit' finite'
  · intro t ht
    have ht' : t ≤ 1 / 2 := ht.2.trans ht₂.2.le
    rw [show r t = _ from h.route_left ht']
    exact ⟨heightMid (clockMem ht), clockMem ht⟩
  · intro t ht
    have ht' : t < 1 / 2 := ht.2.trans ht₂.2
    rw [h.route_rate_left ht']
    have cm := clockMem ⟨ht.1.le, ht.2.le⟩
    have cm' : h.clock (1 / 2) t ∈ Icc (0 : ℝ) 1 :=
      ⟨hx₀.1.le.trans cm.1, cm.2.trans (by linarith [hx₀.1])⟩
    change frozen (slopeAt ia ib ic s) (h.clock (1 / 2) t) * h.clockSpeed (1 / 2) t = 0
    rw [frozen_eq cm']
    change midSlope s (h.clock (1 / 2) t) * _ = 0
    rw [zeroOn cm, zero_mul]
  · rw [show r t₁ = _ from h.route_left ht₁.2.le]
    exact c₁
  · rw [show r t₂ = _ from h.route_left ht₂.2.le]
    exact c₂

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Interior
