import Navier.FreeSurfaceGeometrySource.Funs
import Mathlib.Tactic

/-! Successful square-root admission is established by the endpoint checks.
The fixed search supplies proposals; no numerical search-accuracy assumption is
needed for these accepted-result theorems. Work and totality are separate. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Root

open free_surface.geometry

def Contains (value : U128) (returned : U128 × U128) : Prop :=
  returned.1.val ^ 2 ≤ value.val ∧ value.val ≤ returned.2.val ^ 2 ∧
    returned.1.val ≤ returned.2.val ∧ returned.2.val - returned.1.val ≤ 1

theorem checked_mul_value {first second returned : U128}
    (called : U128.checked_mul first second = some returned) :
    returned.val = first.val * second.val := by
  have specification := U128.checked_mul_bv_spec first second
  rw [called] at specification
  exact specification.2.1

theorem checked_mul_overflow {first second : U128}
    (called : U128.checked_mul first second = none) :
    U128.max < first.val * second.val := by
  have specification := U128.checked_mul_bv_spec first second
  rw [called] at specification
  exact specification

theorem checked_sub_value {upper lower gap : U128}
    (called : U128.checked_sub upper lower = some gap) :
    lower.val ≤ upper.val ∧ gap.val = upper.val-lower.val := by
  have specification := U128.checked_sub_bv_spec upper lower
  rw [called] at specification
  exact ⟨specification.1, specification.2.1⟩

private theorem finish {value lower upper square : U128} {returned : U128 × U128}
    (squareValue : square.val = lower.val * lower.val)
    (lowerBound : square.val ≤ value.val) (upperBound : value.val ≤ upper.val * upper.val)
    (ordered : lower.val ≤ upper.val) (gap : upper.val-lower.val = 1)
    (called : (if square = value then ok (.Ok (lower, lower))
      else ok (.Ok (lower, upper))) =
        (ok (.Ok returned) : Result (core.result.Result (U128 × U128) fixed.Capacity))) :
    Contains value returned := by
  by_cases perfect : square = value
  · simp only [if_pos perfect, Result.ok.injEq, core.result.Result.Ok.injEq] at called
    cases called
    have same := congrArg (fun word : U128 => word.val) perfect
    simp only [Contains, pow_two]
    omega
  · simp only [if_neg perfect, Result.ok.injEq, core.result.Result.Ok.injEq] at called
    cases called
    refine ⟨?_, ?_, ordered, ?_⟩
    · change lower.val ^ 2 ≤ value.val
      simpa only [pow_two, ← squareValue] using lowerBound
    · change value.val ≤ upper.val ^ 2
      simpa only [pow_two] using upperBound
    · change upper.val-lower.val ≤ 1
      omega

theorem admitted_encloses {value lower upper : U128} {returned : U128 × U128}
    (called : fixed.admit_root value lower upper = ok (.Ok returned)) :
    Contains value returned := by
  cases lowerCall : U128.checked_mul lower lower with
  | none =>
    simp [fixed.admit_root, lowerCall, fixed.checked, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some square =>
    cases gapCall : U128.checked_sub upper lower with
    | none =>
      simp [fixed.admit_root, lowerCall, gapCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | some gap =>
      have squareValue := checked_mul_value lowerCall
      have gapValue := checked_sub_value gapCall
      by_cases lowerBad : value.val < square.val
      · simp [fixed.admit_root, lowerCall, gapCall, lowerBad, fixed.checked, lift,
          core.result.Result.Insts.CoreOpsTry.branch] at called
      · have lowerBound : square.val ≤ value.val := by omega
        by_cases gapBad : gap.val ≠ 1
        · simp [fixed.admit_root, lowerCall, gapCall, gapBad, fixed.checked, lift,
            core.result.Result.Insts.CoreOpsTry.branch] at called
        · have one : gap.val = 1 := by omega
          have unitGap : upper.val-lower.val = 1 := by omega
          cases upperCall : U128.checked_mul upper upper with
          | none =>
            have overflow := checked_mul_overflow upperCall
            have bounded := value.le_max
            rw [U128.max_eq] at overflow
            have upperBound : value.val ≤ upper.val*upper.val := by omega
            simp [fixed.admit_root, lowerCall, gapCall, lowerBad, one,
              upperCall, fixed.checked, lift,
              core.result.Result.Insts.CoreOpsTry.branch] at called
            exact finish squareValue lowerBound upperBound gapValue.1 unitGap called
          | some upperSquare =>
            by_cases upperBad : upperSquare.val < value.val
            · simp [fixed.admit_root, lowerCall, gapCall,
                upperCall, upperBad, fixed.checked, lift,
                core.result.Result.Insts.CoreOpsTry.branch] at called
            · have upperValue := checked_mul_value upperCall
              have upperBound : value.val ≤ upper.val*upper.val := by scalar_tac
              simp [fixed.admit_root, lowerCall, gapCall, lowerBad, one,
                upperCall, upperBad, fixed.checked, lift,
                core.result.Result.Insts.CoreOpsTry.branch] at called
              exact finish squareValue lowerBound upperBound gapValue.1 unitGap called

theorem initial_upper : (1#u128 <<< 64#i32) = ok 18446744073709551616#u128 := by rfl

theorem successful_encloses {value : U128} {returned : U128 × U128}
    (called : fixed.sqrt_bounds value = ok (.Ok returned)) : Contains value returned := by
  cases proposalCall : fixed.sqrt_bounds_loop { start := 0#i32, «end» := 65#i32 }
      value (.Ok (0#u128, 18446744073709551616#u128)) with
  | fail error =>
    simp [fixed.sqrt_bounds, initial_upper, proposalCall] at called
  | div =>
    simp [fixed.sqrt_bounds, initial_upper, proposalCall] at called
  | ok result =>
    cases result with
    | Err error =>
      simp [fixed.sqrt_bounds, initial_upper, proposalCall,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | Ok pair =>
      rcases pair with ⟨lower, upper⟩
      have admission : fixed.admit_root value lower upper = ok (.Ok returned) := by
        simpa [fixed.sqrt_bounds, initial_upper, proposalCall,
          core.result.Result.Insts.CoreOpsTry.branch] using called
      exact admitted_encloses admission

theorem successful_small {value : U128} {returned : U128 × U128}
    (called : fixed.sqrt_bounds value = ok (.Ok returned)) :
    returned.1.val < 18446744073709551616 ∧ returned.2.val ≤ 18446744073709551616 := by
  have enclosed := successful_encloses called
  have bounded := value.le_max
  have lower : returned.1.val < 18446744073709551616 := by nlinarith [enclosed.1]
  have width := enclosed.2.2.2
  exact ⟨lower, by omega⟩

#print axioms successful_small
#print axioms checked_mul_overflow
#print axioms admitted_encloses
#print axioms successful_encloses

end Navier.FreeSurfaceGeometrySource.Root
