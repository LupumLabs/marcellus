import Navier.FreeSurfaceGeometrySource.Products
import Navier.FreeSurfaceGeometrySource.Flow

/-! Successful source square calls retain the tightened zero-crossing lower
endpoint, rather than requiring two independent copies of an input value. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Squares

open free_surface.geometry Arithmetic Products Flow

theorem real_bounds {a b x : ℝ} (first : a ≤ x) (last : x ≤ b) :
    (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a*a) (b*b)) ≤ x*x ∧
      x*x ≤ max (a*a) (b*b) := by
  constructor
  · split_ifs with crosses
    · nlinarith [sq_nonneg x]
    · by_cases positive : 0 ≤ a
      · exact (min_le_left _ _).trans (by nlinarith)
      · have negative : b < 0 := lt_of_not_ge
          (fun nonnegative => crosses ⟨(lt_of_not_ge positive).le, nonnegative⟩)
        exact (min_le_right _ _).trans (by nlinarith)
  · by_cases positive : 0 ≤ x
    · exact (show x*x ≤ b*b by nlinarith).trans (le_max_right _ _)
    · exact (show x*x ≤ a*a by nlinarith).trans (le_max_left _ _)

theorem low_value (interval : Interval) (first second : I128) :
    ∃ low,
      (if interval.lower <= 0#i128 then
        if 0#i128 <= interval.upper then ok 0#i128
        else core.cmp.Ord.min.trait_default core.cmp.OrdI128 first second
       else core.cmp.Ord.min.trait_default core.cmp.OrdI128 first second) = ok low ∧
      low.val = if interval.lower.val ≤ 0 ∧ 0 ≤ interval.upper.val
        then 0 else min first.val second.val := by
  obtain ⟨minimum, minimumCall, minimumValue⟩ := minimum_value first second
  by_cases lower : interval.lower.val ≤ 0
  · by_cases upper : 0 ≤ interval.upper.val
    · exact ⟨0#i128, by simp [lower, upper], by simp [lower, upper]⟩
    · exact ⟨minimum, by simp [lower, upper, minimumCall], by simpa [lower, upper] using minimumValue⟩
  · exact ⟨minimum, by simp [lower, minimumCall], by simpa [lower] using minimumValue⟩

theorem square_encloses {interval returned : Interval} {value : ℝ}
    (inside : Contains interval value)
    (called : fixed.Enclosure.square interval = ok (.Ok returned)) :
    Contains returned (value*value) := by
  simp only [fixed.Enclosure.square, lift, bind_tc_ok] at called
  obtain ⟨first, firstCall, tail⟩ := continued called (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  have firstProduct := checked_mul_value (checked_success firstCall)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨second, secondCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  have secondProduct := checked_mul_value (checked_success secondCall)
  obtain ⟨low, lowCall, lowValue⟩ := low_value interval first second
  obtain ⟨high, highCall, highValue⟩ := maximum_value first second
  rw [lowCall] at tail
  simp only [bind_tc_ok, scale_call] at tail
  obtain ⟨floored, floorCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  rw [highCall] at tail
  simp only [bind_tc_ok] at tail
  obtain ⟨ceiling, ceilCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok,
    Result.ok.injEq, core.result.Result.Ok.injEq] at tail
  cases tail
  have lowerBound := (floor_bounds floorCall).2.1
  have upperBound := (ceil_bounds ceilCall).2.1
  norm_num at lowerBound upperBound
  have lowerReal : (floored.val : ℝ) * scale ≤ low.val := by
    norm_num [scale]
    exact_mod_cast lowerBound
  have upperReal : (high.val : ℝ) ≤ (ceiling.val : ℝ) * scale := by
    norm_num [scale]
    exact_mod_cast upperBound
  have squareRange := real_bounds inside.1 inside.2
  have lowerValue : (low.val : ℝ) =
      if (interval.lower.val : ℝ) ≤ 0 ∧ 0 ≤ (interval.upper.val : ℝ)
      then 0 else (min (interval.lower.val*interval.lower.val)
        (interval.upper.val*interval.upper.val) : ℤ) := by
    rw [lowValue, firstProduct, secondProduct]
    split_ifs <;> norm_cast at *
  have upperValue : (high.val : ℝ) =
      (max (interval.lower.val*interval.lower.val)
        (interval.upper.val*interval.upper.val) : ℤ) := by
    rw [highValue, firstProduct, secondProduct]
  push_cast at lowerValue upperValue
  rw [lowerValue] at lowerReal
  rw [upperValue] at upperReal
  have enclosedLower := lowerReal.trans squareRange.1
  have enclosedUpper := squareRange.2.trans upperReal
  unfold Contains
  dsimp only
  norm_num only [scale] at enclosedLower enclosedUpper ⊢
  constructor <;> nlinarith [enclosedLower, enclosedUpper]

#print axioms square_encloses

end Navier.FreeSurfaceGeometrySource.Squares
