import Navier.Stokes3NormalHeatDecayCapture.Enclosure
import Mathlib.Analysis.Real.Sqrt

open Aeneas Aeneas.Std WP
open NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3NormalHeatDecayCapture

abbrev scale32 : ℤ := 4294967296

/-- Integer ceiling root from the exact square test in the collector. -/
def upperRoot (norm lower : ℤ) : ℤ :=
  lower + if lower * lower < norm * scale32 ^ 2 then 1 else 0

def physicalBin (period piLo lower : ℤ) : ℤ :=
  min (2 * piLo * lower / (period * scale32 * 4 * scale)) 63

def physicalRadiusHi (period piHi norm lower : ℤ) : ℤ :=
  ceilQuotient (2 * piHi * upperRoot norm lower) (period * scale)

private theorem upper_root_sq {norm lower : ℤ}
    (next : norm * scale32 ^ 2 < (lower + 1) * (lower + 1)) :
    norm * scale32 ^ 2 ≤ (upperRoot norm lower)^2 := by
  unfold upperRoot
  split
  · simpa only [pow_two] using next.le
  · rename_i exact_square
    rw [Int.add_zero]
    simpa only [pow_two] using (not_lt.mp exact_square)

private theorem root_bracket {norm lower : ℤ}
    (nonneg : 0 ≤ lower) (floor : lower * lower ≤ norm * scale32 ^ 2)
    (next : norm * scale32 ^ 2 < (lower + 1) * (lower + 1)) :
    (lower : ℝ) / (scale32 : ℝ) ≤ √(norm : ℝ) ∧
      √(norm : ℝ) ≤ (upperRoot norm lower : ℝ) / (scale32 : ℝ) := by
  have grid_pos : (0 : ℝ) < (scale32 : ℝ) := by norm_num
  have norm_nonneg : 0 ≤ norm := by
    have h : 0 ≤ norm * scale32 ^ 2 := (Int.mul_nonneg nonneg nonneg).trans floor
    have sc : scale32 ^ 2 = 18446744073709551616 := by decide
    rw [sc] at h
    omega
  have lo_nonneg : 0 ≤ (lower : ℝ) / (scale32 : ℝ) :=
    div_nonneg (by exact_mod_cast nonneg) grid_pos.le
  have up_nonneg : 0 ≤ upperRoot norm lower := by
    unfold upperRoot
    split <;> omega
  have upper_nonneg : 0 ≤ (upperRoot norm lower : ℝ) / (scale32 : ℝ) :=
    div_nonneg (by exact_mod_cast up_nonneg) grid_pos.le
  constructor
  · refine (Real.le_sqrt lo_nonneg (by exact_mod_cast norm_nonneg)).2 ?_
    rw [div_pow, div_le_iff₀ (pow_pos grid_pos 2)]
    exact_mod_cast (show lower ^ 2 ≤ norm * scale32 ^ 2 by simpa only [pow_two] using floor)
  · refine (Real.sqrt_le_left upper_nonneg).2 ?_
    rw [div_pow, le_div_iff₀ (pow_pos grid_pos 2)]
    exact_mod_cast upper_root_sq next

/-- These are the scalar values assigned before the collector's first Vec
access. A Q32 integer floor-root, a positive period and a Q48 enclosure of
the positive frequency constant suffice for both directions. -/
theorem collector_frequency_bracket {period piLo piHi norm lower : ℤ} {π : ℝ}
    (period_pos : 0 < period) (piLo_nonneg : 0 ≤ piLo)
    (pi_low : value piLo ≤ π) (pi_high : π ≤ value piHi) (root_nonneg : 0 ≤ lower)
    (root_floor : lower * lower ≤ norm * scale32 ^ 2)
    (root_next : norm * scale32 ^ 2 < (lower + 1) * (lower + 1)) :
    let bin := physicalBin period piLo lower
    let hi := physicalRadiusHi period piHi norm lower
    let q := 2 * π * √(norm : ℝ) / (period : ℝ)
    0 ≤ bin ∧ bin < 64 ∧ 4 * (bin : ℝ) ≤ q ∧ q ≤ (hi : ℝ) / (scale32 : ℝ) := by
  dsimp only
  have grid_pos : (0 : ℝ) < (scale32 : ℝ) := by norm_num
  have scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num
  have p_pos : (0 : ℝ) < (period : ℝ) := by exact_mod_cast period_pos
  have piLo_value_nonneg : 0 ≤ value piLo := div_nonneg (by exact_mod_cast piLo_nonneg) scale_pos.le
  have pi_nonneg := piLo_value_nonneg.trans pi_low
  have piHi_nonneg : 0 ≤ value piHi := pi_nonneg.trans pi_high
  obtain ⟨root_lo, root_hi⟩ := root_bracket root_nonneg root_floor root_next
  let numerator := 2 * piLo * lower
  let denominator := period * scale32 * 4 * scale
  have den_pos : 0 < denominator := by dsimp [denominator]; positivity
  have num_nonneg : 0 ≤ numerator := by dsimp [numerator]; positivity
  have quot_nonneg := Int.ediv_nonneg num_nonneg den_pos.le
  have bin_nonneg : 0 ≤ physicalBin period piLo lower := le_min quot_nonneg (by decide)
  have bin_lt : physicalBin period piLo lower < 64 := (min_le_right _ _).trans_lt (by decide)
  refine ⟨bin_nonneg, bin_lt, ?_, ?_⟩
  · have raw_floor : physicalBin period piLo lower * denominator ≤ numerator := by
      exact (Int.mul_le_mul_of_nonneg_right (min_le_left _ _) den_pos.le).trans
        (Int.ediv_mul_le numerator den_pos.ne')
    have raw_floor_real : (physicalBin period piLo lower : ℝ) * (denominator : ℝ) ≤
        (numerator : ℝ) := by exact_mod_cast raw_floor
    have floor_le := (le_div_iff₀ (show (0 : ℝ) < (denominator : ℝ) by exact_mod_cast den_pos)).2
      raw_floor_real
    have scaled_floor : 4 * (physicalBin period piLo lower : ℝ) ≤
        2 * value piLo * ((lower : ℝ) / (scale32 : ℝ)) / (period : ℝ) := by
      calc
        _ ≤ 4 * ((numerator : ℝ) / (denominator : ℝ)) :=
          mul_le_mul_of_nonneg_left floor_le (by norm_num)
        _ = _ := by
          dsimp only [numerator, denominator, value]
          push_cast
          field_simp [p_pos.ne', scale_pos.ne', grid_pos.ne']
    have left_nonneg : 0 ≤ (lower : ℝ) / (scale32 : ℝ) :=
      div_nonneg (by exact_mod_cast root_nonneg) grid_pos.le
    exact scaled_floor.trans (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left pi_low (by norm_num)) root_lo left_nonneg
        (by positivity)) p_pos.le)
  · have ceil_lower := le_ceilQuotient_mul (2 * piHi * upperRoot norm lower)
      (period * scale) (by positivity : 0 < period * scale)
    have ceil_real : (2 : ℝ) * (piHi : ℝ) * (upperRoot norm lower : ℝ) ≤
        (physicalRadiusHi period piHi norm lower : ℝ) * ((period : ℝ) * (scale : ℝ)) := by
      exact_mod_cast ceil_lower
    have upper_le : 2 * value piHi * ((upperRoot norm lower : ℝ) / (scale32 : ℝ)) /
        (period : ℝ) ≤ (physicalRadiusHi period piHi norm lower : ℝ) / (scale32 : ℝ) := by
      unfold value
      apply (le_div_iff₀ grid_pos).2
      calc
        _ = (2 : ℝ) * (piHi : ℝ) * (upperRoot norm lower : ℝ) /
            ((period : ℝ) * (scale : ℝ)) := by
          field_simp [p_pos.ne', scale_pos.ne', grid_pos.ne']
        _ ≤ _ := (div_le_iff₀ (mul_pos p_pos scale_pos)).2 ceil_real
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left pi_high (by norm_num)) root_hi (Real.sqrt_nonneg _)
        (by positivity)) p_pos.le).trans upper_le

/-- The scalar collector contract can feed the already checked emitted
decay root. The physical upper radius is kept for the first moment. -/
theorem bin_decay_at_collected_frequency (a : I128) (bin : Usize)
    {period piLo piHi norm lower : ℤ} {π nu lag : ℝ}
    (ha : 0 ≤ a.val) (ha_cap : a.val ≤ 2 * scale) (lag_word : value a.val ≤ nu * lag)
    (period_pos : 0 < period) (piLo_nonneg : 0 ≤ piLo)
    (pi_low : value piLo ≤ π) (pi_high : π ≤ value piHi) (root_nonneg : 0 ≤ lower)
    (root_floor : lower * lower ≤ norm * scale32 ^ 2)
    (root_next : norm * scale32 ^ 2 < (lower + 1) * (lower + 1))
    (bin_word : (bin.val : ℤ) = physicalBin period piLo lower) :
    let q := 2 * π * √(norm : ℝ) / (period : ℝ)
    q ≤ (physicalRadiusHi period piHi norm lower : ℝ) / (scale32 : ℝ) ∧
      (kernel.bin_decay a bin ⦃ out => Real.exp (-(nu * lag * q^2)) ≤ value out.val ∧
        0 ≤ out.val ∧ out.val ≤ scale ⦄) := by
  obtain ⟨_, bin_lt, floor_le, upper⟩ :=
    collector_frequency_bracket period_pos piLo_nonneg pi_low pi_high root_nonneg root_floor root_next
  rw [← bin_word] at bin_lt floor_le
  push_cast at floor_le
  exact ⟨upper, bin_decay_encloses a bin ha ha_cap (by exact_mod_cast bin_lt) lag_word floor_le⟩

/-- Integer multiplication by the upward physical radius preserves the
outward first moment after the final Q32 ceiling. -/
theorem collected_first_moment {bound radiusHi : ℤ} {q W : ℝ}
    (q_nonneg : 0 ≤ q) (row_nonneg : 0 ≤ W)
    (row_le : W ≤ value bound) (radius_le : q ≤ (radiusHi : ℝ) / (scale32 : ℝ)) :
    W * q ≤ value (ceilQuotient (bound * radiusHi) scale32) := by
  have scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num
  have grid_pos : (0 : ℝ) < (scale32 : ℝ) := by norm_num
  have numerator_le : (bound : ℝ) * (radiusHi : ℝ) ≤
      (ceilQuotient (bound * radiusHi) scale32 : ℝ) * (scale32 : ℝ) := by
    exact_mod_cast le_ceilQuotient_mul (bound * radiusHi) scale32 (by decide)
  calc
    _ ≤ value bound * ((radiusHi : ℝ) / (scale32 : ℝ)) :=
      mul_le_mul row_le radius_le q_nonneg (row_nonneg.trans row_le)
    _ = (((bound : ℝ) * (radiusHi : ℝ)) / (scale32 : ℝ)) / (scale : ℝ) := by
      unfold value
      ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ grid_pos).2 numerator_le) scale_pos.le

end NavierStokes3NormalHeatDecayCapture

/-- info: 'NavierStokes3NormalHeatDecayCapture.collector_frequency_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.collector_frequency_bracket

/-- info: 'NavierStokes3NormalHeatDecayCapture.bin_decay_at_collected_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.bin_decay_at_collected_frequency

/-- info: 'NavierStokes3NormalHeatDecayCapture.collected_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.collected_first_moment
