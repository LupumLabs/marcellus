import Navier.FreeSurfaceGeometrySource.FixedTotal

/-! Typed return of the actual root proposal round and endpoint validator for
all machine inputs, including checked refusals. Numerical enclosure and the
fixed 65-round driver/resource proof are separate obligations. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.SqrtTotal

open free_surface.geometry

theorem round_total (state : core.result.Result (U128 × U128) fixed.Capacity) (value : U128) :
    ∃ returned, fixed.sqrt_round state value = ok returned := by
  cases state with
  | Err failure =>
    simp [fixed.sqrt_round, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok pair =>
    rcases pair with ⟨lower, upper⟩
    cases gapCall : U128.checked_sub upper lower with
    | none =>
      simp [fixed.sqrt_round, gapCall, fixed.checked, lift, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some gap =>
      by_cases small : gap.val ≤ 1
      · simp [fixed.sqrt_round, gapCall, small, fixed.checked, lift, core.result.Result.Insts.CoreOpsTry.branch]
      · obtain ⟨half, halfCall, _⟩ := UScalar.div_spec gap (y := 2#u128) (by decide)
        cases middleCall : U128.checked_add lower half with
        | none =>
          simp [fixed.sqrt_round, gapCall, small, halfCall, middleCall, fixed.checked, lift,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | some middle =>
          cases squareCall : U128.checked_mul middle middle with
          | none =>
            simp [fixed.sqrt_round, gapCall, small, halfCall, middleCall, squareCall, fixed.checked, lift,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | some square =>
            by_cases below : square.val ≤ value.val <;>
              simp [fixed.sqrt_round, gapCall, small, halfCall, middleCall, squareCall, below, fixed.checked, lift,
                core.result.Result.Insts.CoreOpsTry.branch]

theorem admit_total (value lower upper : U128) :
    ∃ returned, fixed.admit_root value lower upper = ok returned := by
  cases lowerCall : U128.checked_mul lower lower with
  | none =>
    simp [fixed.admit_root, lowerCall, fixed.checked, lift, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some square =>
    cases gapCall : U128.checked_sub upper lower with
    | none =>
      simp [fixed.admit_root, lowerCall, gapCall, fixed.checked, lift, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some gap =>
      by_cases belowBad : value.val < square.val
      · simp [fixed.admit_root, lowerCall, gapCall, belowBad, fixed.checked, lift,
          core.result.Result.Insts.CoreOpsTry.branch]
      · by_cases gapBad : gap.val ≠ 1
        · simp [fixed.admit_root, lowerCall, gapCall, gapBad, fixed.checked, lift,
            core.result.Result.Insts.CoreOpsTry.branch]
        · have unitGap : gap.val = 1 := by omega
          simp [fixed.admit_root, lowerCall, gapCall, belowBad, unitGap, fixed.checked, lift,
            core.result.Result.Insts.CoreOpsTry.branch]
          cases upperCall : U128.checked_mul upper upper
          all_goals repeat' split
          all_goals exact ⟨_, rfl⟩

#print axioms round_total
#print axioms admit_total

end Navier.FreeSurfaceGeometrySource.SqrtTotal
