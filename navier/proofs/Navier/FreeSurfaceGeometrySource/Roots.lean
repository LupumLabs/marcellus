import Navier.FreeSurfaceGeometrySource.Products
import Navier.FreeSurfaceGeometrySource.Flow
import Navier.FreeSurfaceGeometrySource.Root

/-! The interval square-root call uses checked products and the successful
endpoint-square validator. The returned casts are proved to preserve values. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Roots

open free_surface.geometry Arithmetic Products Flow

theorem signed_to_unsigned (word : I128) (nonnegative : 0 ≤ word.val) :
    ((IScalar.hcast .U128 word).val : ℤ) = word.val := by
  have specification := IScalar.hcast_inBounds_spec .U128 word
    ⟨nonnegative, by scalar_tac⟩
  simpa only [lift, WP.spec_ok] using specification

theorem root_to_signed {value : U128} {returned : U128 × U128}
    (called : fixed.sqrt_bounds value = ok (.Ok returned)) :
    (UScalar.hcast .I128 returned.1).val = (returned.1.val : ℤ) ∧
      (UScalar.hcast .I128 returned.2).val = (returned.2.val : ℤ) := by
  have small := Root.successful_small called
  constructor
  · have specification := UScalar.hcast_inBounds_spec .I128 returned.1 (by scalar_tac)
    simpa only [lift, WP.spec_ok] using specification
  · have specification := UScalar.hcast_inBounds_spec .I128 returned.2 (by scalar_tac)
    simpa only [lift, WP.spec_ok] using specification

theorem sqrt_encloses {interval returned : Interval} {value : ℝ}
    (inside : Contains interval value)
    (called : fixed.Enclosure.sqrt interval = ok (.Ok returned)) :
    Contains returned (Real.sqrt value) := by
  by_cases refused : interval.lower < 0#i128
  · simp [fixed.Enclosure.sqrt, refused] at called
  · have nonnegative : 0 ≤ interval.lower.val := by scalar_tac
    have ordered := contains_ordered inside
    have upperNonnegative : 0 ≤ interval.upper.val := nonnegative.trans ordered
    simp only [fixed.Enclosure.sqrt, if_neg refused, scale_call, lift, bind_tc_ok] at called
    obtain ⟨low, lowCall, tail⟩ := continued called (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    have lowProduct := Root.checked_mul_value (checked_success lowCall)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
    obtain ⟨high, highCall, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    have highProduct := Root.checked_mul_value (checked_success highCall)
    simp only [bind_tc_ok] at tail
    obtain ⟨lowRoot, lowRootCall, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    obtain ⟨highRoot, highRootCall, tail⟩ := continued tail (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    cases tail
    have lowEnclosed := Root.successful_encloses lowRootCall
    have highEnclosed := Root.successful_encloses highRootCall
    have lowCasts := root_to_signed lowRootCall
    have highCasts := root_to_signed highRootCall
    have lowStored := signed_to_unsigned interval.lower nonnegative
    have highStored := signed_to_unsigned interval.upper upperNonnegative
    have scaleStored : ((IScalar.hcast .U128 281474976710656#i128).val : ℤ) = 281474976710656 := by rfl
    have lowValue : (low.val : ℝ) = (interval.lower.val : ℝ)*scale := by
      have exactValue : (low.val : ℤ) = interval.lower.val*281474976710656 := by
        have castValue := congrArg (fun n : ℕ => (n : ℤ)) lowProduct
        push_cast at castValue
        rw [lowStored, scaleStored] at castValue
        exact castValue
      norm_num only [scale]
      exact_mod_cast exactValue
    have highValue : (high.val : ℝ) = (interval.upper.val : ℝ)*scale := by
      have exactValue : (high.val : ℤ) = interval.upper.val*281474976710656 := by
        have castValue := congrArg (fun n : ℕ => (n : ℤ)) highProduct
        push_cast at castValue
        rw [highStored, scaleStored] at castValue
        exact castValue
      norm_num only [scale]
      exact_mod_cast exactValue
    have lowSquare : (lowRoot.1.val : ℝ)^2 ≤ low.val := by exact_mod_cast lowEnclosed.1
    have highSquare : (high.val : ℝ) ≤ (highRoot.2.val : ℝ)^2 := by exact_mod_cast highEnclosed.2.1
    rw [lowValue] at lowSquare
    rw [highValue] at highSquare
    have valueNonnegative : 0 ≤ value := by
      have lo : (0 : ℝ) ≤ interval.lower.val := by exact_mod_cast nonnegative
      nlinarith [inside.1, scale_pos]
    have rootNonnegative := Real.sqrt_nonneg value
    have rootSquare := Real.sq_sqrt valueNonnegative
    have lowBound : (lowRoot.1.val : ℝ) ≤ Real.sqrt value*scale := by
      have lo : (0 : ℝ) ≤ lowRoot.1.val := Nat.cast_nonneg _
      have lowerScaled := mul_le_mul_of_nonneg_right inside.1 scale_pos.le
      norm_num only [scale] at lowerScaled lowSquare ⊢
      nlinarith
    have highBound : Real.sqrt value*scale ≤ (highRoot.2.val : ℝ) := by
      have hi : (0 : ℝ) ≤ highRoot.2.val := Nat.cast_nonneg _
      have upperScaled := mul_le_mul_of_nonneg_right inside.2 scale_pos.le
      norm_num only [scale] at upperScaled highSquare ⊢
      nlinarith
    unfold Contains
    dsimp only
    rw [lowCasts.1, highCasts.2]
    push_cast
    exact ⟨lowBound, highBound⟩

#print axioms signed_to_unsigned
#print axioms root_to_signed
#print axioms sqrt_encloses

end Navier.FreeSurfaceGeometrySource.Roots
