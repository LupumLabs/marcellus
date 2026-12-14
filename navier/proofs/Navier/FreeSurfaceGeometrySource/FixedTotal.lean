import Navier.FreeSurfaceGeometrySource.Arithmetic

/-! Unconditional typed-return leaves. Capacity errors are returned Rust
results; they are not extracted panic/divergence. Inclusion is proved elsewhere. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.FixedTotal

open free_surface.geometry Arithmetic

theorem checked_total {α : Type} (option : Option α) :
    ∃ returned, fixed.checked option = ok returned := by
  cases option <;> exact ⟨_, rfl⟩

theorem maximum_total (first second : I128) :
    ∃ returned, fixed.maximum first second = ok returned := by
  by_cases less : first < second <;> simp [fixed.maximum, less]

theorem width_total (interval : Interval) :
    ∃ returned, fixed.Enclosure.width interval = ok returned := by
  exact checked_total _

theorem add3_total (first second third : I128) :
    ∃ returned, fixed.add3 first second third = ok returned := by
  cases firstCall : I128.checked_add first second with
  | none =>
    simp [fixed.add3, firstCall, fixed.checked, lift, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some pair =>
    cases secondCall : I128.checked_add pair third <;>
      simp [fixed.add3, firstCall, secondCall, fixed.checked, lift, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem add_total (first second : Interval) :
    ∃ returned, fixed.Enclosure.add first second = ok returned := by
  cases lowerCall : I128.checked_add first.lower second.lower <;>
    cases upperCall : I128.checked_add first.upper second.upper <;>
      simp [fixed.Enclosure.add, lowerCall, upperCall, fixed.checked, lift, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem neg_total (interval : Interval) :
    ∃ returned, fixed.Enclosure.neg interval = ok returned := by
  cases lowerCall : I128.checked_sub 0#i128 interval.upper <;>
    cases upperCall : I128.checked_sub 0#i128 interval.lower <;>
      simp [fixed.Enclosure.neg, lowerCall, upperCall, fixed.checked, lift, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem sub_total (first second : Interval) :
    ∃ returned, fixed.Enclosure.sub first second = ok returned := by
  obtain ⟨negative, negativeCall⟩ := neg_total second
  cases negative with
  | Err failure =>
    simp [fixed.Enclosure.sub, negativeCall, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok negative =>
    obtain ⟨returned, added⟩ := add_total first negative
    exact ⟨returned, by simpa [fixed.Enclosure.sub, negativeCall,
      core.result.Result.Insts.CoreOpsTry.branch] using added⟩

theorem floor_div_total (numerator denominator : I128) :
    ∃ returned, fixed.floor_div numerator denominator = ok returned := by
  by_cases bad : denominator <= 0#i128
  · simp [fixed.floor_div, bad]
  · cases divided : I128.checked_div numerator denominator with
    | none =>
      simp [fixed.floor_div, bad, divided, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some quotient =>
      cases remainderCall : I128.checked_rem numerator denominator with
      | none =>
        simp [fixed.floor_div, bad, divided, remainderCall, fixed.checked, lift,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | some remainder =>
        cases decreased : I128.checked_sub quotient 1#i128 <;>
          by_cases negative : remainder.val < 0 <;>
          simp [fixed.floor_div, bad, divided, remainderCall, decreased, negative, fixed.checked, lift,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem ceil_div_total (numerator denominator : I128) :
    ∃ returned, fixed.ceil_div numerator denominator = ok returned := by
  cases negated : I128.checked_sub 0#i128 numerator with
  | none =>
    simp [fixed.ceil_div, negated, fixed.checked, lift, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some negative =>
    obtain ⟨floor, floorCall⟩ := floor_div_total negative denominator
    cases floor with
    | Err failure =>
      simp [fixed.ceil_div, negated, floorCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok floor =>
      cases positive : I128.checked_sub 0#i128 floor <;>
        simp [fixed.ceil_div, negated, floorCall, positive, fixed.checked, lift,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

#print axioms checked_total
#print axioms maximum_total
#print axioms width_total
#print axioms add3_total
#print axioms add_total
#print axioms neg_total
#print axioms sub_total
#print axioms floor_div_total
#print axioms ceil_div_total

end Navier.FreeSurfaceGeometrySource.FixedTotal
