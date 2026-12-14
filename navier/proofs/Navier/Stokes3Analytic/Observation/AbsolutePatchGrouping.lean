import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! Exact coefficient grouping and interval error for a shared character component.
Every index belongs to its declared key. In an endpoint readout, all terms with that key
must use the same scalar multiplier, including the same power of the physical scale. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchGrouping

open scoped BigOperators

/-- The exact sum of the coefficients belonging to one key. -/
def coefficientSum {ι κ : Type*} [DecidableEq κ] (terms : Finset ι) (key : ι → κ)
    (coefficient : ι → ℝ) (k : κ) : ℝ :=
  ∑ i ∈ terms with key i = k, coefficient i

/-- The finite sum can be regrouped when every term's key is visited. -/
theorem exact_sum_by_key {ι κ : Type*} [DecidableEq κ] (terms : Finset ι) (keys : Finset κ)
    (key : ι → κ) (coefficient : ι → ℝ) (value : κ → ℝ)
    (covered : ∀ i ∈ terms, key i ∈ keys) :
    (∑ k ∈ keys, coefficientSum terms key coefficient k * value k) =
      ∑ i ∈ terms, coefficient i * value (key i) := by
  calc
    _ = ∑ k ∈ keys, ∑ i ∈ terms with key i = k, coefficient i * value (key i) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coefficientSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to covered _

/-- Enclosing one character component per key charges the absolute value of the exact
coefficient sum against that component's radius. -/
theorem grouped_error_le {ι κ : Type*} [DecidableEq κ] (terms : Finset ι) (keys : Finset κ)
    (key : ι → κ) (coefficient : ι → ℝ) (value center radius : κ → ℝ)
    (covered : ∀ i ∈ terms, key i ∈ keys)
    (enclosed : ∀ k ∈ keys, |value k - center k| ≤ radius k) :
    |(∑ i ∈ terms, coefficient i * value (key i)) -
      (∑ k ∈ keys, coefficientSum terms key coefficient k * center k)| ≤
      ∑ k ∈ keys, |coefficientSum terms key coefficient k| * radius k := by
  rw [← exact_sum_by_key terms keys key coefficient value covered, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (enclosed k hk) (abs_nonneg _)

/-- A merge within a key can reduce the width paid for its shared uncertainty. -/
theorem merged_radius_le (a b : ℝ) {radius : ℝ} (nonneg : 0 ≤ radius) :
    |a + b| * radius ≤ (|a| + |b|) * radius :=
  mul_le_mul_of_nonneg_right (abs_add_le a b) nonneg

/-- Independent boxes for opposite coefficients lose exact cancellation at any positive radius. -/
theorem split_loses_cancellation {radius : ℝ} (positive : 0 < radius) :
    |(1 : ℝ) + (-1)| * radius = 0 ∧
      0 < (|(1 : ℝ)| + |(-1 : ℝ)|) * radius := by
  constructor
  · norm_num
  · simpa using mul_pos (show (0 : ℝ) < 2 by norm_num) positive

/-- Opposite coefficients at two phases can add to a nonzero observation. -/
theorem merge_distinct_characters_changes_value :
    (1 : ℝ) * 1 + (-1) * (-1) = 2 ∧ (1 + (-1) : ℝ) * 1 = 0 := by
  norm_num

/-- Bound on both integers of a reduced rational. -/
def Fits (bits : ℕ) (x : ℚ) : Prop :=
  x.num.natAbs < 2 ^ bits ∧ x.den < 2 ^ bits

/-- With a 256-bit limit on reduced values, all three inputs and their total fit.
Every binary merge schedule first forms one of the three sums that exceed the limit. -/
theorem fitting_total_can_refuse_every_first_merge :
    let a : ℚ := -(2 ^ 255)
    let b : ℚ := 2 ^ 255 / 3
    let c := b
    Fits 256 a ∧ Fits 256 b ∧ Fits 256 c ∧ Fits 256 (a + b + c) ∧
      ¬Fits 256 (a + b) ∧ ¬Fits 256 (a + c) ∧ ¬Fits 256 (b + c) := by
  dsimp [Fits]
  decide +kernel

end Navier.Stokes3Analytic.Observation.AbsolutePatchGrouping
