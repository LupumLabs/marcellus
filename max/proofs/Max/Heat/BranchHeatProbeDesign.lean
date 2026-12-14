import Max.Heat.BranchHeatFeasibility
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-! # Heat diameter of a shared two-probe transcript

The probe diameter bound uses the full widths of the bands at zero and at two positive
relative conductance changes. Each candidate has one baseline, heat, and
compliance for all three readings. The bound uses only the probe amplitudes,
the compliance cap, and the band widths.
-/

namespace Max.BranchHeatProbeDesign

open Max.BranchHeatFeasibility (PowerBand Readings gain)

set_option autoImplicit false

section OrderedField

variable {R : Type*} [Field R]

/-- Total power at a relative conductance change `x`. -/
def power (b h a x : R) : R := b + h * (x / (1 + x * a))

/-- The power contrast between two models after clearing both response denominators. -/
def contrastNumerator (b h a b' h' a' x : R) : R :=
  (power b h a x - power b' h' a' x) * ((1 + x * a) * (1 + x * a'))

/-- An upper diameter bound for a common full width `η`. -/
def diameterBound (A s L η : R) : R := 2 * η * L * (1 + A * s) ^ 2 / (s * (L - s))

/-- The smaller probe that minimizes `diameterBound` for a prescribed larger probe. -/
def balancedProbe (A L : R) : R := L / (2 + A * L)

variable [LinearOrder R] [IsStrictOrderedRing R]
variable {b h a b' h' a' A s L η : R}

private theorem denominator_pos {x a : R} (hx : 0 ≤ x) (ha : 0 ≤ a) : 0 < 1 + x * a :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx ha)

private theorem contrastNumerator_eq {x : R} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    contrastNumerator b h a b' h' a' x =
      (b - b') + ((b - b') * (a + a') + (h - h')) * x +
        ((b - b') * a * a' + h * a' - h' * a) * x ^ 2 := by
  unfold contrastNumerator power
  field_simp [(denominator_pos hx ha).ne', (denominator_pos hx ha').ne']
  ring

/-- Interpolation at zero and two positive probes recovers the exact heat contrast. -/
theorem heat_difference_eq_interpolation (hs : 0 < s) (hsL : s < L)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    h - h' = L * contrastNumerator b h a b' h' a' s / (s * (L - s)) -
      s * contrastNumerator b h a b' h' a' L / (L * (L - s)) -
      (1 / s + 1 / L + a + a') * (b - b') := by
  have hL := hs.trans hsL
  rw [contrastNumerator_eq hs.le ha ha', contrastNumerator_eq hL.le ha ha']
  field_simp [hs.ne', hL.ne', (sub_pos.mpr hsL).ne']
  ring

private theorem abs_contrastNumerator_le {x : R} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (haA : a ≤ A) (ha'A : a' ≤ A) (width : |power b h a x - power b' h' a' x| ≤ η) :
    |contrastNumerator b h a b' h' a' x| ≤ η * (1 + A * x) ^ 2 := by
  have denominatorNonneg := mul_nonneg (denominator_pos hx ha).le (denominator_pos hx ha').le
  have productBound : (1 + x * a) * (1 + x * a') ≤ (1 + A * x) ^ 2 := by
    rw [pow_two, mul_comm A x]
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left haA hx))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha'A hx))
      (denominator_pos hx ha').le (denominator_pos hx (ha.trans haA)).le
  rw [contrastNumerator, abs_mul, abs_of_nonneg denominatorNonneg]
  exact mul_le_mul width productBound denominatorNonneg ((abs_nonneg _).trans width)

/-- The diameter bound with separate budgets for the three power contrasts. -/
theorem heat_diameter_le_of_contrasts {η₀ ηs ηL : R} (hs : 0 < s) (hsL : s < L)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (haA : a ≤ A) (ha'A : a' ≤ A)
    (base : |b - b'| ≤ η₀) (first : |power b h a s - power b' h' a' s| ≤ ηs)
    (second : |power b h a L - power b' h' a' L| ≤ ηL) :
    |h - h'| ≤ (1 / s + 1 / L + 2 * A) * η₀ +
      L * (1 + A * s) ^ 2 / (s * (L - s)) * ηs +
      s * (1 + A * L) ^ 2 / (L * (L - s)) * ηL := by
  have hL := hs.trans hsL
  have step := sub_pos.mpr hsL
  let firstWeight := L / (s * (L - s))
  let secondWeight := s / (L * (L - s))
  let baseWeight := 1 / s + 1 / L + a + a'
  let firstNumerator := contrastNumerator b h a b' h' a' s
  let secondNumerator := contrastNumerator b h a b' h' a' L
  have firstNonneg : 0 ≤ firstWeight := div_nonneg hL.le (mul_nonneg hs.le step.le)
  have secondNonneg : 0 ≤ secondWeight := div_nonneg hs.le (mul_nonneg hL.le step.le)
  have baseNonneg : 0 ≤ baseWeight :=
    add_nonneg (add_nonneg (add_nonneg (one_div_nonneg.mpr hs.le) (one_div_nonneg.mpr hL.le)) ha) ha'
  have baseWeightBound : baseWeight ≤ 1 / s + 1 / L + 2 * A := by
    unfold baseWeight
    linarith only [haA, ha'A]
  have identity : h - h' = firstWeight * firstNumerator - secondWeight * secondNumerator -
      baseWeight * (b - b') := by
    simpa only [firstWeight, secondWeight, div_mul_eq_mul_div] using
      (heat_difference_eq_interpolation (b := b) (h := h) (b' := b') (h' := h') hs hsL ha ha')
  have triangle := (abs_sub (firstWeight * firstNumerator - secondWeight * secondNumerator)
    (baseWeight * (b - b'))).trans (add_le_add (abs_sub _ _) le_rfl)
  simp only [← identity, abs_mul, abs_of_nonneg firstNonneg, abs_of_nonneg secondNonneg,
    abs_of_nonneg baseNonneg] at triangle
  have firstBound := abs_contrastNumerator_le hs.le ha ha' haA ha'A first
  have secondBound := abs_contrastNumerator_le hL.le ha ha' haA ha'A second
  calc
    |h - h'| ≤ firstWeight * |firstNumerator| + secondWeight * |secondNumerator| +
        baseWeight * |b - b'| := triangle
    _ ≤ firstWeight * (ηs * (1 + A * s) ^ 2) + secondWeight * (ηL * (1 + A * L) ^ 2) +
        (1 / s + 1 / L + 2 * A) * η₀ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left firstBound firstNonneg)
        (mul_le_mul_of_nonneg_left secondBound secondNonneg))
        (mul_le_mul baseWeightBound base (abs_nonneg _) (baseNonneg.trans baseWeightBound))
    _ = _ := by
      unfold firstWeight secondWeight
      ring

private theorem equal_width_bound_eq (hs : 0 < s) (hsL : s < L) :
    (1 / s + 1 / L + 2 * A) * η + L * (1 + A * s) ^ 2 / (s * (L - s)) * η +
      s * (1 + A * L) ^ 2 / (L * (L - s)) * η = diameterBound A s L η := by
  unfold diameterBound
  field_simp [hs.ne', (hs.trans hsL).ne', (sub_pos.mpr hsL).ne']
  ring

/-- Replacing one weaker-probe factor by the larger-probe factor also gives an upper bound. -/
theorem diameterBound_le_mixed_product (hA : 0 ≤ A) (hη : 0 ≤ η) (hs : 0 < s) (hsL : s < L) :
    diameterBound A s L η ≤ 2 * η * (1 + A * s) * (1 + A * L) * L / (s * (L - s)) := by
  have hL := hs.trans hsL
  have firstFactor : 0 ≤ 1 + A * s := add_nonneg zero_le_one (mul_nonneg hA hs.le)
  have factorsOrdered : 1 + A * s ≤ 1 + A * L :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hsL.le hA)
  unfold diameterBound
  apply div_le_div_of_nonneg_right _ (mul_nonneg hs.le (sub_nonneg.mpr hsL.le))
  calc
    2 * η * L * (1 + A * s) ^ 2 ≤ 2 * η * L * ((1 + A * s) * (1 + A * L)) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left factorsOrdered firstFactor)
        (mul_nonneg (mul_nonneg zero_le_two hη) hL.le)
    _ = _ := by ring

private theorem balancedProbe_den_gt_one (hA : 0 ≤ A) (hL : 0 < L) : 1 < 2 + A * L :=
  one_lt_two.trans_le (le_add_of_nonneg_right (mul_nonneg hA hL.le))

theorem balancedProbe_ordered (hA : 0 ≤ A) (hL : 0 < L) :
    0 < balancedProbe A L ∧ balancedProbe A L < L := by
  have denominator := balancedProbe_den_gt_one hA hL
  exact ⟨div_pos hL (zero_lt_one.trans denominator), div_lt_self hL denominator⟩

/-- Completing the square gives the exact difference from the balanced design's bound. -/
theorem diameterBound_sub_minimum (hs : 0 < s) (hsL : s < L) :
    diameterBound A s L η - 8 * η * (1 / L + A) =
      2 * η * ((2 + A * L) * s - L) ^ 2 / (L * s * (L - s)) := by
  unfold diameterBound
  field_simp [hs.ne', (hs.trans hsL).ne', (sub_pos.mpr hsL).ne']
  ring

theorem diameterBound_balanced (hA : 0 ≤ A) (hL : 0 < L) :
    diameterBound A (balancedProbe A L) L η = 8 * η * (1 / L + A) := by
  have ordered := balancedProbe_ordered hA hL
  have denominator := zero_lt_one.trans (balancedProbe_den_gt_one hA hL)
  have balance : (2 + A * L) * balancedProbe A L - L = 0 := by
    unfold balancedProbe
    rw [mul_comm, div_mul_cancel₀ _ denominator.ne', sub_self]
  have difference := diameterBound_sub_minimum (A := A) (η := η) ordered.1 ordered.2
  simpa only [balance, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, sub_eq_zero] using difference

theorem diameterBound_minimal (hA : 0 ≤ A) (hη : 0 ≤ η) (hs : 0 < s) (hsL : s < L) :
    diameterBound A (balancedProbe A L) L η ≤ diameterBound A s L η := by
  have hL := hs.trans hsL
  rw [diameterBound_balanced hA hL, ← sub_nonneg, diameterBound_sub_minimum hs hsL]
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hη) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hL.le hs.le) (sub_nonneg.mpr hsL.le))

theorem diameterBound_strictly_minimal (hA : 0 ≤ A) (hη : 0 < η) (hs : 0 < s) (hsL : s < L)
    (different : s ≠ balancedProbe A L) :
    diameterBound A (balancedProbe A L) L η < diameterBound A s L η := by
  have hL := hs.trans hsL
  have denominator := zero_lt_one.trans (balancedProbe_den_gt_one hA hL)
  have offBalance : (2 + A * L) * s - L ≠ 0 := by
    intro zero
    exact different ((eq_div_iff denominator.ne').mpr (by rw [mul_comm, sub_eq_zero.mp zero]))
  rw [diameterBound_balanced hA hL, ← sub_pos, diameterBound_sub_minimum hs hsL]
  exact div_pos (mul_pos (mul_pos zero_lt_two hη) (sq_pos_of_ne_zero offBalance))
    (mul_pos (mul_pos hL hs) (sub_pos.mpr hsL))

/-- Among continuous pairs with larger probe at most `cap`, use `cap` as the larger probe. -/
theorem diameterBound_minimal_under_cap {cap : R} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hs : 0 < s) (hsL : s < L) (hCap : L ≤ cap) :
    diameterBound A (balancedProbe A cap) cap η ≤ diameterBound A s L η := by
  have hL := hs.trans hsL
  calc
    diameterBound A (balancedProbe A cap) cap η = 8 * η * (1 / cap + A) :=
      diameterBound_balanced hA (hL.trans_le hCap)
    _ ≤ 8 * η * (1 / L + A) := mul_le_mul_of_nonneg_left
      (add_le_add (one_div_le_one_div_of_le hL hCap) le_rfl)
      (mul_nonneg (by norm_num) hη)
    _ = diameterBound A (balancedProbe A L) L η := (diameterBound_balanced hA hL).symm
    _ ≤ diameterBound A s L η := diameterBound_minimal hA hη hs hsL

end OrderedField

/-- Full width of a closed band in the rational feasibility checker. -/
def bandWidth (band : PowerBand) : ℚ := band.upper - band.lower

private theorem abs_sub_le_bandWidth {band : PowerBand} {p q : ℚ}
    (hp : band.Contains p) (hq : band.Contains q) : |p - q| ≤ bandWidth band :=
  abs_sub_le_iff.mpr ⟨sub_le_sub hp.2 hq.1, sub_le_sub hq.2 hp.1⟩

variable {r : Readings} {b h a b' h' a' A η : ℚ}

/-- Two fits of the same three bands satisfy the unequal-width diameter bound. -/
theorem heat_diameter_le_of_fits {η₀ ηs ηL : ℚ} (fit : r.Fits b h a) (fit' : r.Fits b' h' a')
    (haA : a ≤ A) (ha'A : a' ≤ A) (base : bandWidth r.baseline ≤ η₀)
    (first : bandWidth r.weaker ≤ ηs) (second : bandWidth r.stronger ≤ ηL) :
    |h - h'| ≤ (1 / r.firstChange + 1 / r.secondChange + 2 * A) * η₀ +
      r.secondChange * (1 + A * r.firstChange) ^ 2 /
        (r.firstChange * (r.secondChange - r.firstChange)) * ηs +
      r.firstChange * (1 + A * r.secondChange) ^ 2 /
        (r.secondChange * (r.secondChange - r.firstChange)) * ηL :=
  heat_diameter_le_of_contrasts r.firstPositive r.ordered fit.complianceNonneg fit'.complianceNonneg
    haA ha'A ((abs_sub_le_bandWidth fit.base fit'.base).trans base)
    (by simpa only [power, gain] using (abs_sub_le_bandWidth fit.first fit'.first).trans first)
    (by simpa only [power, gain] using (abs_sub_le_bandWidth fit.second fit'.second).trans second)

/-- The common-width guarantee with the sharper squared smaller-probe factor. -/
theorem heat_diameter_le_equal_width (fit : r.Fits b h a) (fit' : r.Fits b' h' a')
    (haA : a ≤ A) (ha'A : a' ≤ A) (base : bandWidth r.baseline ≤ η)
    (first : bandWidth r.weaker ≤ η) (second : bandWidth r.stronger ≤ η) :
    |h - h'| ≤ diameterBound A r.firstChange r.secondChange η :=
  equal_width_bound_eq r.firstPositive r.ordered ▸ heat_diameter_le_of_fits fit fit' haA ha'A base first second

theorem heat_diameter_le_mixed_product (fit : r.Fits b h a) (fit' : r.Fits b' h' a')
    (haA : a ≤ A) (ha'A : a' ≤ A) (base : bandWidth r.baseline ≤ η)
    (first : bandWidth r.weaker ≤ η) (second : bandWidth r.stronger ≤ η) :
    |h - h'| ≤ 2 * η * (1 + A * r.firstChange) * (1 + A * r.secondChange) * r.secondChange /
      (r.firstChange * (r.secondChange - r.firstChange)) :=
  (heat_diameter_le_equal_width fit fit' haA ha'A base first second).trans
    (diameterBound_le_mixed_product (fit.complianceNonneg.trans haA)
      ((sub_nonneg.mpr r.baseline.ordered).trans base) r.firstPositive r.ordered)

/-- Exact readings at distinct positive probes identify the heat, including zero heat. -/
theorem heat_eq_of_exact_readings (fit : r.Fits b h a) (fit' : r.Fits b' h' a')
    (base : bandWidth r.baseline = 0) (first : bandWidth r.weaker = 0) (second : bandWidth r.stronger = 0) :
    h = h' := by
  have bound := heat_diameter_le_equal_width fit fit' fit.complianceLeOne fit'.complianceLeOne
    base.le first.le second.le
  simpa [diameterBound, sub_eq_zero] using bound

/-- Independent changes to the baseline can hide a heat difference even at width zero. -/
theorem changing_baseline_can_hide_heat :
    power (1 : ℚ) (5 / 64) (1 / 2) 0 = power 1 (5 / 32) (1 / 2) 0 ∧
    power (1 : ℚ) (5 / 64) (1 / 2) (1 / 2) = power (31 / 32) (5 / 32) (1 / 2) (1 / 2) ∧
    power (1 : ℚ) (5 / 64) (1 / 2) 2 = power (59 / 64) (5 / 32) (1 / 2) 2 ∧
    diameterBound (1 / 2 : ℚ) (1 / 2) 2 0 < |(5 / 64 : ℚ) - 5 / 32| := by
  decide +kernel

example : balancedProbe (1 / 2 : ℚ) 2 = 2 / 3 ∧
    diameterBound (1 / 2 : ℚ) (balancedProbe (1 / 2) 2) 2 (1 / 64) = 1 / 8 := by
  decide +kernel

private def nearbyReadings : Readings where
  baseline := ⟨1, 1, by decide +kernel, by decide +kernel⟩
  weaker := ⟨17 / 16 - 1 / 4096, 17 / 16 - 1 / 8192, by decide +kernel, by decide +kernel⟩
  stronger := ⟨17 / 16, 17 / 16, by decide +kernel, by decide +kernel⟩
  firstChange := 255 / 256
  secondChange := 1
  firstPositive := by decide +kernel
  ordered := by decide +kernel

-- Two close probes permit a heat difference much larger than the observation width.
example : nearbyReadings.Fits 1 (5 / 64) (1 / 4) ∧ nearbyReadings.Fits 1 (3 / 32) (1 / 2) ∧
    bandWidth nearbyReadings.weaker = 1 / 8192 ∧ 1 / 8192 < |(5 / 64 : ℚ) - 3 / 32| := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [PowerBand.Contains, nearbyReadings, gain, bandWidth]

end Max.BranchHeatProbeDesign

/-- info: 'Max.BranchHeatProbeDesign.heat_difference_eq_interpolation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeDesign.heat_difference_eq_interpolation

/-- info: 'Max.BranchHeatProbeDesign.heat_diameter_le_of_fits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeDesign.heat_diameter_le_of_fits

/-- info: 'Max.BranchHeatProbeDesign.heat_diameter_le_mixed_product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeDesign.heat_diameter_le_mixed_product

/-- info: 'Max.BranchHeatProbeDesign.diameterBound_strictly_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeDesign.diameterBound_strictly_minimal

/-- info: 'Max.BranchHeatProbeDesign.diameterBound_minimal_under_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeDesign.diameterBound_minimal_under_cap

/-- info: 'Max.BranchHeatProbeDesign.heat_eq_of_exact_readings' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeDesign.heat_eq_of_exact_readings

/-- info: 'Max.BranchHeatProbeDesign.changing_baseline_can_hide_heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeDesign.changing_baseline_can_hide_heat
