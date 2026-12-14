import Navier.Grid3.XPatchWeightClamps
import Navier.PeriodicPatchTractionSource.RatioRelative
import Navier.PeriodicPatchTractionSource.RatioMode
import Navier.PeriodicPatchTractionSource.WeightTrig

/-! The exact per-mode source calls and signed integer endpoint sums for the
cell-centred point table. -/

open Aeneas Aeneas.Std Result Finset
open NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry (Ratio)
open NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights (PatchWeight3 trig)

namespace Navier.Grid3.XPatchPointWeights

open XPatchPressure
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false

local notation "q48" => (2 : ℝ) ^ 48

/-- The actual relative, mode and trigonometric calls enclose the cosine
in the corresponding strict-band point summand. -/
theorem cosine_of_relative (turn relative : Ratio) (count index mode : Usize)
    (reduced : turn.n.val < turn.d.val) (bounded : turn.d.val ≤ 2 ^ 64)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2 ^ 53) (inside : index.val < count.val)
    (relativeCall : Ratio.relative turn index count 1#u8 = ok (.Ok relative)) :
    ∃ rotated : Ratio, Ratio.mode relative mode = ok rotated ∧
      ∃ cosine sine : PatchWeight3, trig rotated = ok (.Ok (Array.make 2#usize [cosine,sine])) ∧
        let target := Real.cos (angle count.val mode.val ((turn.n.val : ℝ) / turn.d.val)
          ⟨index.val,inside⟩)
        (cosine.lower.val : ℝ) / q48 ≤ target ∧ target ≤ (cosine.upper.val : ℝ) / q48 := by
  let δ : ℝ := (turn.n.val : ℝ) / turn.d.val - ((index.val : ℝ) + 1 / 2) / count.val
  obtain ⟨expected, called, relativeReduced, _, relativeBound, relativeValue⟩ :=
    RatioRelative.relative_slot_zero_returns turn index count reduced bounded countMin countCap inside
  have same : relative = expected :=
    core.result.Result.Ok.inj (Result.ok.inj (relativeCall.symm.trans called))
  subst relative
  change (expected.n.val : ℝ) / expected.d.val = if 0 ≤ δ then δ else δ + 1 at relativeValue
  obtain ⟨rotated, modeCall, denominator, _, modeReduced, modeValue⟩ :=
    RatioMode.mode_returns expected mode relativeReduced
  have modeBound : rotated.d.val ≤ 2 ^ 118 := by rw [denominator]; exact relativeBound
  obtain ⟨cosine,sine,trigCall,cosineBounds,_⟩ := WeightTrig.trig_returns rotated modeReduced modeBound
  let k := mode.val * expected.n.val / expected.d.val
  have shift : 2 * Real.pi * ((rotated.n.val : ℝ) / rotated.d.val) + (k : ℝ) * (2 * Real.pi) =
      2 * Real.pi * ((mode.val : ℝ) * ((expected.n.val : ℝ) / expected.d.val)) := by
    rw [modeValue]
    unfold k
    ring
  have rotate : Real.cos (2 * Real.pi * ((rotated.n.val : ℝ) / rotated.d.val)) =
      Real.cos (2 * Real.pi * ((mode.val : ℝ) * ((expected.n.val : ℝ) / expected.d.val))) := by
    rw [← shift, Real.cos_add_nat_mul_two_pi]
  have seam : Real.cos (2 * Real.pi * ((mode.val : ℝ) * ((expected.n.val : ℝ) / expected.d.val))) =
      Real.cos (angle count.val mode.val ((turn.n.val : ℝ) / turn.d.val) ⟨index.val,inside⟩) := by
    rw [relativeValue]
    change Real.cos (2 * Real.pi * ((mode.val : ℝ) * (if 0 ≤ δ then δ else δ + 1))) =
      Real.cos (2 * Real.pi * (mode.val : ℝ) * δ)
    by_cases nonnegative : 0 ≤ δ
    · rw [if_pos nonnegative]
      congr 1
      ring
    · rw [if_neg nonnegative]
      have offset : 2 * Real.pi * ((mode.val : ℝ) * (δ + 1)) =
          2 * Real.pi * (mode.val : ℝ) * δ + (mode.val : ℝ) * (2 * Real.pi) := by ring
      rw [offset, Real.cos_add_nat_mul_two_pi]
  have exactPhase := rotate.trans seam
  exact ⟨rotated, modeCall, cosine, sine, trigCall,
    cosineBounds.1.trans_eq exactPhase, exactPhase.symm.le.trans cosineBounds.2⟩

/-- The exact signed initial numerator and its ordered mode prefix. -/
def numerator (endpoint : ℕ → I64) (modes : ℕ) : ℤ :=
  2 ^ 48 + ∑ m ∈ range modes, 2 * (endpoint (m + 1)).val

theorem numerator_next (endpoint : ℕ → I64) (modes : ℕ) :
    numerator endpoint (modes + 1) = numerator endpoint modes + 2 * (endpoint (modes + 1)).val := by
  simp only [numerator, sum_range_succ, add_assoc]

private theorem scaled_numerator (endpoint : ℕ → I64) (modes : ℕ) :
    (numerator endpoint modes : ℝ) / q48 =
      1 + ∑ m ∈ range modes, 2 * (((endpoint (m + 1)).val : ℝ) / q48) := by
  unfold numerator
  push_cast
  have base : (281474976710656 : ℝ) / q48 = 1 := by norm_num
  rw [add_div, base, sum_div]
  congr 1
  apply sum_congr rfl
  intro index _
  rw [mul_div_assoc]

/-- Exact integer prefix sums produce outward point bounds after the native
signed count division and unit clamp. -/
theorem point_clamp_of_rounded {n : ℕ} (positive : 0 < n) (plane : ℝ) (i : Fin n)
    (lower upper : ℕ → I64) (floored ceiled : ℤ)
    (enclosed : ∀ m ∈ range ((n - 1) / 2),
      ((lower (m + 1)).val : ℝ) / q48 ≤ Real.cos (angle n (m + 1) plane i) ∧
      Real.cos (angle n (m + 1) plane i) ≤ ((upper (m + 1)).val : ℝ) / q48)
    (floor : (floored : ℝ) ≤ (numerator lower ((n - 1) / 2) : ℝ) / n)
    (ceil : (numerator upper ((n - 1) / 2) : ℝ) / n ≤ (ceiled : ℝ)) :
    max ((floored : ℝ) / q48) (-1) ≤ point n plane i ∧
      point n plane i ≤ min ((ceiled : ℝ) / q48) 1 := by
  have nNonnegative : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have scaleNonnegative : 0 ≤ q48 := by positivity
  have lowerSum := sum_le_sum (fun m member => mul_le_mul_of_nonneg_left (enclosed m member).1
    (by norm_num : (0 : ℝ) ≤ 2))
  have upperSum := sum_le_sum (fun m member => mul_le_mul_of_nonneg_left (enclosed m member).2
    (by norm_num : (0 : ℝ) ≤ 2))
  have lowerPoint : (floored : ℝ) / q48 ≤ point n plane i := calc
    _ ≤ ((numerator lower ((n - 1) / 2) : ℝ) / n) / q48 :=
      div_le_div_of_nonneg_right floor scaleNonnegative
    _ = ((numerator lower ((n - 1) / 2) : ℝ) / q48) / n := by rw [div_div, div_div, mul_comm]
    _ ≤ _ := by
      rw [scaled_numerator, point]
      exact div_le_div_of_nonneg_right (add_le_add_right lowerSum 1) nNonnegative
  have upperPoint : point n plane i ≤ (ceiled : ℝ) / q48 := calc
    _ ≤ ((numerator upper ((n - 1) / 2) : ℝ) / q48) / n := by
      rw [scaled_numerator, point]
      exact div_le_div_of_nonneg_right (add_le_add_right upperSum 1) nNonnegative
    _ = ((numerator upper ((n - 1) / 2) : ℝ) / n) / q48 := by rw [div_div, div_div, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_right ceil scaleNonnegative
  exact XPatchWeightClamps.point_clamped positive plane i _ _ lowerPoint upperPoint

end Navier.Grid3.XPatchPointWeights

/-- info: 'Navier.Grid3.XPatchPointWeights.cosine_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPointWeights.cosine_of_relative

/-- info: 'Navier.Grid3.XPatchPointWeights.point_clamp_of_rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPointWeights.point_clamp_of_rounded
