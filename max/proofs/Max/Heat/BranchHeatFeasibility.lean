import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared-baseline branch heat feasibility

Eliminate the common baseline at fixed compliance. The three pair differences
then bound the marked heat over a compliance interval. The bounds remain
available when the measured probe powers overlap.
-/

namespace Max.BranchHeatFeasibility

set_option autoImplicit false

/-- An exact closed interval for a total steady power, in watts. -/
structure PowerBand where
  lower : ℚ
  upper : ℚ
  nonnegative : 0 ≤ lower
  ordered : lower ≤ upper

def PowerBand.Contains (band : PowerBand) (watts : ℚ) : Prop :=
  band.lower ≤ watts ∧ watts ≤ band.upper

/-- Baseline and two positive, ordered relative conductance increases. -/
structure Readings where
  baseline : PowerBand
  weaker : PowerBand
  stronger : PowerBand
  firstChange : ℚ
  secondChange : ℚ
  firstPositive : 0 < firstChange
  ordered : firstChange < secondChange

def gain (x compliance : ℚ) : ℚ := x / (1 + x * compliance)

/-- Gain of the direct stronger-minus-weaker power difference. -/
def Readings.gapGain (r : Readings) (compliance : ℚ) : ℚ :=
  (r.secondChange - r.firstChange) / ((1 + r.firstChange * compliance) * (1 + r.secondChange * compliance))

/-- Compatibility with the shared response and its compliance bound. -/
structure Readings.Fits (r : Readings) (baseline heat compliance : ℚ) : Prop where
  heatNonneg : 0 ≤ heat
  complianceNonneg : 0 ≤ compliance
  complianceLeOne : compliance ≤ 1
  base : r.baseline.Contains baseline
  first : r.weaker.Contains (baseline + heat * gain r.firstChange compliance)
  second : r.stronger.Contains (baseline + heat * gain r.secondChange compliance)

variable (r : Readings)

private theorem den_pos {x compliance : ℚ} (hx : 0 < x) (hc : 0 ≤ compliance) :
    0 < 1 + x * compliance :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hx.le hc))

private theorem gain_pos {x compliance : ℚ} (hx : 0 < x) (hc : 0 ≤ compliance) :
    0 < gain x compliance := div_pos hx (den_pos hx hc)

private theorem Readings.gap_pos {a : ℚ} (ha : 0 ≤ a) : 0 < r.gapGain a :=
  div_pos (sub_pos.mpr r.ordered)
    (mul_pos (den_pos r.firstPositive ha) (den_pos (r.firstPositive.trans r.ordered) ha))

private theorem Readings.gap_eq_sub {a : ℚ} (ha : 0 ≤ a) :
    r.gapGain a = gain r.secondChange a - gain r.firstChange a := by
  unfold Readings.gapGain gain
  field_simp [(den_pos r.firstPositive ha).ne', (den_pos (r.firstPositive.trans r.ordered) ha).ne']
  ring

private theorem gain_decreases {x a b : ℚ} (xPositive : 0 < x) (aNonneg : 0 ≤ a)
    (ordered : a ≤ b) : gain x b ≤ gain x a :=
  div_le_div_of_nonneg_left xPositive.le (den_pos xPositive aNonneg)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ordered xPositive.le))

private theorem Readings.gap_decreases {a b : ℚ} (aNonneg : 0 ≤ a) (ordered : a ≤ b) :
    r.gapGain b ≤ r.gapGain a := by
  have secondPositive := r.firstPositive.trans r.ordered
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr r.ordered.le)
    (mul_pos (den_pos r.firstPositive aNonneg) (den_pos secondPositive aNonneg))
  exact mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ordered r.firstPositive.le))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ordered secondPositive.le))
    (den_pos secondPositive aNonneg).le (den_pos r.firstPositive (aNonneg.trans ordered)).le

/-- The six cross-interval inequalities for the three possible ordered differences. -/
structure Readings.Differences (first second gap : ℚ) : Prop where
  firstLower : r.weaker.lower - r.baseline.upper ≤ first
  firstUpper : first ≤ r.weaker.upper - r.baseline.lower
  secondLower : r.stronger.lower - r.baseline.upper ≤ second
  secondUpper : second ≤ r.stronger.upper - r.baseline.lower
  gapLower : r.stronger.lower - r.weaker.upper ≤ gap
  gapUpper : gap ≤ r.stronger.upper - r.weaker.lower

/-- Pair constraints are sufficient because the shifted readings are intervals on one line. -/
theorem Readings.shared_baseline_iff {first second : ℚ} :
    (∃ b, r.baseline.Contains b ∧ r.weaker.Contains (b + first) ∧
      r.stronger.Contains (b + second)) ↔ r.Differences first second (second - first) := by
  constructor
  · rintro ⟨b, ⟨bl, bu⟩, ⟨fl, fu⟩, ⟨sl, su⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨fl, fu, sl, su, gl, gu⟩
    let b := max r.baseline.lower (max (r.weaker.lower - first) (r.stronger.lower - second))
    have hl₀ : r.baseline.lower ≤ b := le_max_left _ _
    have hl₁ : r.weaker.lower - first ≤ b := (le_max_left _ _).trans (le_max_right _ _)
    have hl₂ : r.stronger.lower - second ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    have hu₀ : b ≤ r.baseline.upper := max_le r.baseline.ordered (max_le (by linarith) (by linarith))
    have hu₁ : b ≤ r.weaker.upper - first := max_le (by linarith)
      (max_le (sub_le_sub_right r.weaker.ordered _) (by linarith))
    have hu₂ : b ≤ r.stronger.upper - second := max_le (by linarith)
      (max_le (by linarith) (sub_le_sub_right r.stronger.ordered _))
    exact ⟨b, ⟨hl₀, hu₀⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem Readings.Fits.differences {r : Readings} {b h a : ℚ} (fit : r.Fits b h a) :
    r.Differences (h * gain r.firstChange a) (h * gain r.secondChange a) (h * r.gapGain a) := by
  rw [r.gap_eq_sub fit.complianceNonneg, mul_sub]
  exact r.shared_baseline_iff.mp ⟨b, fit.base, fit.first, fit.second⟩

/-- Lower endpoint of the projected heat interval. -/
def Readings.heatLowerAt (a : ℚ) : ℚ :=
  max 0 (max ((r.weaker.lower - r.baseline.upper) / gain r.firstChange a)
    (max ((r.stronger.lower - r.baseline.upper) / gain r.secondChange a)
      ((r.stronger.lower - r.weaker.upper) / r.gapGain a)))

/-- Upper endpoint of the projected heat interval. -/
def Readings.heatUpperAt (a : ℚ) : ℚ :=
  min ((r.weaker.upper - r.baseline.lower) / gain r.firstChange a)
    (min ((r.stronger.upper - r.baseline.lower) / gain r.secondChange a)
      ((r.stronger.upper - r.weaker.lower) / r.gapGain a))

theorem Readings.Fits.lower_of_compliance {r : Readings} {b h a lo : ℚ} (fit : r.Fits b h a)
    (loNonneg : 0 ≤ lo) (bound : lo ≤ a) : r.heatLowerAt lo ≤ h := by
  have difference := fit.differences
  have firstPositive := gain_pos r.firstPositive loNonneg
  have secondPositive := gain_pos (r.firstPositive.trans r.ordered) loNonneg
  have gapPositive := r.gap_pos loNonneg
  apply max_le fit.heatNonneg
  refine max_le ((div_le_iff₀ firstPositive).mpr ?_)
    (max_le ((div_le_iff₀ secondPositive).mpr ?_) ((div_le_iff₀ gapPositive).mpr ?_))
  · exact difference.firstLower.trans (mul_le_mul_of_nonneg_left
      (gain_decreases r.firstPositive loNonneg bound) fit.heatNonneg)
  · exact difference.secondLower.trans (mul_le_mul_of_nonneg_left
      (gain_decreases (r.firstPositive.trans r.ordered) loNonneg bound) fit.heatNonneg)
  · exact difference.gapLower.trans (mul_le_mul_of_nonneg_left
      (r.gap_decreases loNonneg bound) fit.heatNonneg)

theorem Readings.Fits.upper_of_compliance {r : Readings} {b h a hi : ℚ} (fit : r.Fits b h a)
    (bound : a ≤ hi) : h ≤ r.heatUpperAt hi := by
  have difference := fit.differences
  have hiNonneg := fit.complianceNonneg.trans bound
  have firstPositive := gain_pos r.firstPositive hiNonneg
  have secondPositive := gain_pos (r.firstPositive.trans r.ordered) hiNonneg
  have gapPositive := r.gap_pos hiNonneg
  refine le_min ((le_div_iff₀ firstPositive).mpr ?_)
    (le_min ((le_div_iff₀ secondPositive).mpr ?_) ((le_div_iff₀ gapPositive).mpr ?_))
  · exact (mul_le_mul_of_nonneg_left
      (gain_decreases r.firstPositive fit.complianceNonneg bound) fit.heatNonneg).trans difference.firstUpper
  · exact (mul_le_mul_of_nonneg_left (gain_decreases (r.firstPositive.trans r.ordered)
      fit.complianceNonneg bound) fit.heatNonneg).trans difference.secondUpper
  · exact (mul_le_mul_of_nonneg_left (r.gap_decreases fit.complianceNonneg bound)
      fit.heatNonneg).trans difference.gapUpper

/-- At fixed admissible compliance this projected heat interval is exact. -/
theorem Readings.feasible_at_iff {a h : ℚ} (aNonneg : 0 ≤ a) (aLeOne : a ≤ 1) :
    (∃ b, r.Fits b h a) ↔ r.heatLowerAt a ≤ h ∧ h ≤ r.heatUpperAt a := by
  constructor
  · rintro ⟨b, fit⟩
    exact ⟨fit.lower_of_compliance aNonneg le_rfl, fit.upper_of_compliance le_rfl⟩
  · intro ⟨lo, hi⟩
    simp only [Readings.heatLowerAt, max_le_iff] at lo
    simp only [Readings.heatUpperAt, le_min_iff] at hi
    obtain ⟨heatNonneg, firstLower, secondLower, gapLower⟩ := lo
    obtain ⟨firstUpper, secondUpper, gapUpper⟩ := hi
    have f := gain_pos r.firstPositive aNonneg
    have s := gain_pos (r.firstPositive.trans r.ordered) aNonneg
    have d := r.gap_pos aNonneg
    have difference : r.Differences (h * gain r.firstChange a) (h * gain r.secondChange a) (h * r.gapGain a) :=
      ⟨(div_le_iff₀ f).mp firstLower, (le_div_iff₀ f).mp firstUpper,
        (div_le_iff₀ s).mp secondLower, (le_div_iff₀ s).mp secondUpper,
        (div_le_iff₀ d).mp gapLower, (le_div_iff₀ d).mp gapUpper⟩
    rw [r.gap_eq_sub aNonneg, mul_sub] at difference
    obtain ⟨b, base, first, second⟩ := r.shared_baseline_iff.mpr difference
    exact ⟨b, heatNonneg, aNonneg, aLeOne, base, first, second⟩

/-- The first rise and an upper bound on the direct probe gap give a compliance floor. -/
def Readings.complianceLower : ℚ :=
  let scaledGap := (r.stronger.upper - r.weaker.lower) * r.firstChange
  if 0 < scaledGap then
    max 0 (((r.weaker.lower - r.baseline.upper) * (r.secondChange - r.firstChange) - scaledGap) /
      (scaledGap * r.secondChange))
  else 0

theorem Readings.complianceLower_nonneg : 0 ≤ r.complianceLower := by
  dsimp only [Readings.complianceLower]
  split <;> simp

theorem Readings.Fits.complianceLower_le {r : Readings} {b h a : ℚ} (fit : r.Fits b h a) :
    r.complianceLower ≤ a := by
  dsimp only [Readings.complianceLower]
  split
  next scaledPositive =>
    apply max_le fit.complianceNonneg
    have sPositive := r.firstPositive.trans r.ordered
    have margin := den_pos sPositive fit.complianceNonneg
    apply (div_le_iff₀ (mul_pos scaledPositive sPositive)).mpr
    have difference := fit.differences
    have step : 0 ≤ r.secondChange - r.firstChange := sub_nonneg.mpr r.ordered.le
    have identity : h * gain r.firstChange a * (r.secondChange - r.firstChange) =
        h * r.gapGain a * r.firstChange * (1 + r.secondChange * a) := by
      unfold gain Readings.gapGain
      field_simp [(den_pos r.firstPositive fit.complianceNonneg).ne', margin.ne']
      rw [mul_comm a r.secondChange, mul_div_cancel_right₀ _ margin.ne']
    have chain := calc
      (r.weaker.lower - r.baseline.upper) * (r.secondChange - r.firstChange) ≤
          h * gain r.firstChange a * (r.secondChange - r.firstChange) :=
        mul_le_mul_of_nonneg_right difference.firstLower step
      _ = h * r.gapGain a * r.firstChange * (1 + r.secondChange * a) := identity
      _ ≤ (r.stronger.upper - r.weaker.lower) * r.firstChange * (1 + r.secondChange * a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right difference.gapUpper
          r.firstPositive.le) margin.le
    linarith only [chain, show
        (r.stronger.upper - r.weaker.lower) * r.firstChange * (1 + r.secondChange * a) =
        (r.stronger.upper - r.weaker.lower) * r.firstChange +
          a * (((r.stronger.upper - r.weaker.lower) * r.firstChange) * r.secondChange) by ring]
  next => exact fit.complianceNonneg

/-- Threshold decisions from the outer heat band. -/
inductive Verdict where
  | incompatible
  | atOrBelow
  | above
  | inconclusive
  deriving DecidableEq

def Readings.classify (limit : ℚ) : Verdict :=
  let lower := r.heatLowerAt r.complianceLower
  let upper := r.heatUpperAt 1
  if upper < lower then .incompatible
  else if upper ≤ limit then .atOrBelow
  else if limit < lower then .above
  else .inconclusive

/-- Every compatible heat obeys the returned decision. Incompatibility excludes all fits. -/
theorem Readings.classify_sound (limit : ℚ) :
    match r.classify limit with
    | .incompatible => ¬ ∃ b h a, r.Fits b h a
    | .atOrBelow => ∀ {b h a}, r.Fits b h a → h ≤ limit
    | .above => ∀ {b h a}, r.Fits b h a → limit < h
    | .inconclusive => r.heatLowerAt r.complianceLower ≤ limit ∧ limit < r.heatUpperAt 1 := by
  have lower {b h a : ℚ} (fit : r.Fits b h a) :=
    fit.lower_of_compliance r.complianceLower_nonneg fit.complianceLower_le
  have upper {b h a : ℚ} (fit : r.Fits b h a) :=
    fit.upper_of_compliance fit.complianceLeOne
  by_cases reverse : r.heatUpperAt 1 < r.heatLowerAt r.complianceLower
  · simp only [Readings.classify, if_pos reverse]
    rintro ⟨b, h, a, fit⟩
    exact reverse.not_ge ((lower fit).trans (upper fit))
  · by_cases below : r.heatUpperAt 1 ≤ limit
    · simp only [Readings.classify, if_neg reverse, if_pos below]
      intro b h a fit
      exact (upper fit).trans below
    · by_cases above : limit < r.heatLowerAt r.complianceLower
      · simp only [Readings.classify, if_neg reverse, if_neg below, if_pos above]
        intro b h a fit
        exact above.trans_le (lower fit)
      · simp only [Readings.classify, if_neg reverse, if_neg below, if_neg above]
        exact ⟨le_of_not_gt above, lt_of_not_ge below⟩

end Max.BranchHeatFeasibility

/-- info: 'Max.BranchHeatFeasibility.Readings.feasible_at_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatFeasibility.Readings.feasible_at_iff

/-- info: 'Max.BranchHeatFeasibility.Readings.classify_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatFeasibility.Readings.classify_sound
