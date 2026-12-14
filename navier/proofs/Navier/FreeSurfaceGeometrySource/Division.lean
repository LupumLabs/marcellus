import Navier.FreeSurfaceGeometrySource.Products
import Navier.FreeSurfaceGeometrySource.Flow

/-! Successful positive-denominator source division uses both denominator
endpoints. Numerator sign is unrestricted; no reciprocal approximation occurs. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Division

open free_surface.geometry Arithmetic Products Flow

theorem ratio_between {a b c d x y lower upper : ℝ}
    (x0 : a ≤ x) (x1 : x ≤ b) (y0 : c ≤ y) (y1 : y ≤ d) (positive : 0 < c)
    (lower0 : lower*c ≤ a) (lower1 : lower*d ≤ a)
    (upper0 : b ≤ upper*c) (upper1 : b ≤ upper*d) :
    lower ≤ x/y ∧ x/y ≤ upper := by
  have ypositive : 0 < y := positive.trans_le y0
  have lowerBound : lower*y ≤ a := by
    by_cases nonnegative : 0 ≤ lower
    · exact (mul_le_mul_of_nonneg_left y1 nonnegative).trans lower1
    · exact (mul_le_mul_of_nonpos_left y0 (le_of_not_ge nonnegative)).trans lower0
  have upperBound : b ≤ upper*y := by
    by_cases nonnegative : 0 ≤ upper
    · exact upper0.trans (mul_le_mul_of_nonneg_left y0 nonnegative)
    · exact upper1.trans (mul_le_mul_of_nonpos_left y1 (le_of_not_ge nonnegative))
  exact ⟨(le_div_iff₀ ypositive).mpr (lowerBound.trans x0),
    (div_le_iff₀ ypositive).mpr (x1.trans upperBound)⟩

theorem div_encloses {first second returned : Interval} {x y : ℝ}
    (left : Contains first x) (right : Contains second y)
    (called : fixed.Enclosure.div_positive first second = ok (.Ok returned)) :
    Contains returned (x/y) := by
  by_cases refused : second.lower <= 0#i128
  · simp [fixed.Enclosure.div_positive, refused] at called
  · have positive : 0 < second.lower.val := by scalar_tac
    simp only [fixed.Enclosure.div_positive, if_neg refused, scale_call, lift, bind_tc_ok] at called
    obtain ⟨low, lowCall, tail⟩ := continued called (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    have lowValue := checked_mul_value (checked_success lowCall)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
    obtain ⟨high, highCall, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    have highValue := checked_mul_value (checked_success highCall)
    simp only [bind_tc_ok] at tail
    obtain ⟨lower0, lower0Call, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    obtain ⟨lower1, lower1Call, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    obtain ⟨upper0, upper0Call, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    obtain ⟨upper1, upper1Call, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    obtain ⟨lower, lowerCall, lowerValue⟩ := minimum_value lower0 lower1
    obtain ⟨upper, upperCall, upperValue⟩ := maximum_value upper0 upper1
    simp [Array.index_usize, Array.make, lowerCall, upperCall] at tail
    cases tail
    have lower0Bound := (floor_bounds lower0Call).2.1
    have lower1Bound := (floor_bounds lower1Call).2.1
    have upper0Bound := (ceil_bounds upper0Call).2.1
    have upper1Bound := (ceil_bounds upper1Call).2.1
    have positive1 := (floor_bounds lower1Call).1
    have l0 : lower.val*second.lower.val ≤ first.lower.val*281474976710656 := by
      have ordered : lower.val ≤ lower0.val := by rw [lowerValue]; exact min_le_left _ _
      have product := mul_le_mul_of_nonneg_right ordered positive.le
      norm_num at lowValue
      omega
    have l1 : lower.val*second.upper.val ≤ first.lower.val*281474976710656 := by
      have ordered : lower.val ≤ lower1.val := by rw [lowerValue]; exact min_le_right _ _
      have product := mul_le_mul_of_nonneg_right ordered positive1.le
      norm_num at lowValue
      omega
    have u0 : first.upper.val*281474976710656 ≤ upper.val*second.lower.val := by
      have ordered : upper0.val ≤ upper.val := by rw [upperValue]; exact le_max_left _ _
      have product := mul_le_mul_of_nonneg_right ordered positive.le
      norm_num at highValue
      omega
    have u1 : first.upper.val*281474976710656 ≤ upper.val*second.upper.val := by
      have ordered : upper1.val ≤ upper.val := by rw [upperValue]; exact le_max_right _ _
      have product := mul_le_mul_of_nonneg_right ordered positive1.le
      norm_num at highValue
      omega
    have enclosed := ratio_between
      (a := (first.lower.val : ℝ)*scale) (b := (first.upper.val : ℝ)*scale)
      (c := (second.lower.val : ℝ)) (d := (second.upper.val : ℝ))
      (x := x*scale*scale) (y := y*scale)
      (lower := (lower.val : ℝ)) (upper := (upper.val : ℝ))
      (mul_le_mul_of_nonneg_right left.1 scale_pos.le)
      (mul_le_mul_of_nonneg_right left.2 scale_pos.le) right.1 right.2
      (by exact_mod_cast positive)
      (by norm_num only [scale]; exact_mod_cast l0)
      (by norm_num only [scale]; exact_mod_cast l1)
      (by norm_num only [scale]; exact_mod_cast u0)
      (by norm_num only [scale]; exact_mod_cast u1)
    have ypositive : 0 < y*scale := (by exact_mod_cast positive : 0 < (second.lower.val : ℝ)).trans_le right.1
    have ynonzero : y ≠ 0 := by intro zero; simp [zero] at ypositive
    have same : x*scale*scale/(y*scale) = (x/y)*scale := by
      field_simp [ynonzero, ne_of_gt scale_pos]
    simpa only [Contains, same] using enclosed

#print axioms div_encloses

end Navier.FreeSurfaceGeometrySource.Division
