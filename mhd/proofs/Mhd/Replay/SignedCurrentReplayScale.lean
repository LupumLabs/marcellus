import Mhd.Generated.SignedCurrentReplay
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

namespace Mhd.SignedCurrentReplayScale

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.SignedCurrent

private theorem widen_value (word : I16) : (word.cast .I32).val = word.val :=
  IScalar.val_mod_pow_greater_numBits .I32 word (by simp)

private theorem exponent_bounds (word : I16) : -32768 ≤ word.val ∧ word.val ≤ 32767 := by
  scalar_tac

/-- The captured exponent computation is exact over the entire encoded range. -/
theorem heat_exponent_spec (current duration resistance : I16) :
    ∃ exponent, signed_current_replay.kernel.heat_exponent current duration resistance = ok exponent ∧
      exponent.val = 2 * current.val + duration.val + resistance.val - 1 := by
  let c := current.cast .I32
  let t := duration.cast .I32
  let r := resistance.cast .I32
  have hc : c.val = current.val := widen_value current
  have ht : t.val = duration.val := widen_value duration
  have hr : r.val = resistance.val := widen_value resistance
  have bc := exponent_bounds current
  have bt := exponent_bounds duration
  have br := exponent_bounds resistance
  have two : (2#i32 : I32).val = 2 := rfl
  have one : (1#i32 : I32).val = 1 := rfl
  obtain ⟨twice, mulRun, mulVal⟩ := spec_imp_exists (I32.mul_spec (x := 2#i32) (y := c)
    (by rw [I32.min_eq, two, hc]; omega) (by rw [I32.max_eq, two, hc]; omega))
  rw [two, hc] at mulVal
  obtain ⟨withTime, timeRun, timeVal⟩ := spec_imp_exists (I32.add_spec (x := twice) (y := t)
    (by rw [I32.min_eq, mulVal, ht]; omega) (by rw [I32.max_eq, mulVal, ht]; omega))
  rw [mulVal, ht] at timeVal
  obtain ⟨withResistance, resistanceRun, resistanceVal⟩ :=
    spec_imp_exists (I32.add_spec (x := withTime) (y := r)
      (by rw [I32.min_eq, timeVal, hr]; omega) (by rw [I32.max_eq, timeVal, hr]; omega))
  rw [timeVal, hr] at resistanceVal
  obtain ⟨exponent, subRun, subVal⟩ := spec_imp_exists
    (I32.sub_spec (x := withResistance) (y := 1#i32)
      (by rw [I32.min_eq, resistanceVal, one]; omega)
      (by rw [I32.max_eq, resistanceVal, one]; omega))
  refine ⟨exponent, ?_, by simpa only [resistanceVal, one] using subVal⟩
  change (do
    let currentTwice ← 2#i32 * c
    let withDuration ← currentTwice + t
    let withAll ← withDuration + r
    withAll - 1#i32) = _
  simp only [mulRun, timeRun, resistanceRun, subRun, bind_tc_ok]

/-- The returned binary unit includes the factor of one half for each slot. -/
theorem heat_unit (current duration resistance : I16) :
    ∃ exponent, signed_current_replay.kernel.heat_exponent current duration resistance = ok exponent ∧
      (2 : ℝ) ^ exponent.val = ((2 : ℝ) ^ current.val) ^ 2 *
        (2 : ℝ) ^ duration.val * (2 : ℝ) ^ resistance.val / 2 := by
  obtain ⟨exponent, run, value⟩ := heat_exponent_spec current duration resistance
  refine ⟨exponent, run, ?_⟩
  have base : (2 : ℝ) ≠ 0 := by norm_num
  rw [value, sub_eq_add_neg, two_mul, zpow_add₀ base, zpow_add₀ base, zpow_add₀ base,
    zpow_add₀ base, zpow_neg, zpow_one, pow_two, div_eq_mul_inv]

/-- info: 'Mhd.SignedCurrentReplayScale.heat_exponent_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_exponent_spec

/-- info: 'Mhd.SignedCurrentReplayScale.heat_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_unit

end Mhd.SignedCurrentReplayScale
