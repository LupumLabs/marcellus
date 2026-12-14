import Navier.FreeSurfaceGeometrySource.FixedTotal
import Navier.FreeSurfaceGeometrySource.TotalFlow
import Navier.FreeSurfaceGeometrySource.Products
import Navier.FreeSurfaceGeometrySource.SqrtLoop

/-! Typed return for the actual interval leaves. Integer capacity refusals are
ordinary Rust results. Successful inclusion is supplied by the separate checked
endpoint theorems, not by these control-flow statements. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.IntervalTotal

open free_surface.geometry Arithmetic TotalFlow

theorem mul_total (first second : Interval) :
    ∃ returned, fixed.Enclosure.mul first second = ok returned := by
  simp only [fixed.Enclosure.mul, lift, bind_tc_ok]
  apply bind_total (FixedTotal.checked_total (I128.checked_mul first.lower second.lower))
  intro result
  cases result with
  | Err failure =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok p00 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply bind_total (FixedTotal.checked_total (I128.checked_mul first.lower second.upper))
    intro result
    cases result with
    | Err failure =>
      simp [
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok p01 =>
      simp only [bind_tc_ok]
      apply bind_total (FixedTotal.checked_total (I128.checked_mul first.upper second.lower))
      intro result
      cases result with
      | Err failure =>
        simp [
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok p10 =>
        simp only [bind_tc_ok]
        apply bind_total (FixedTotal.checked_total (I128.checked_mul first.upper second.upper))
        intro result
        cases result with
        | Err failure =>
          simp [
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok p11 =>
          simp only [bind_tc_ok]
          obtain ⟨low01, low01Call, _⟩ := minimum_value p00 p01
          obtain ⟨low10, low10Call, _⟩ := minimum_value low01 p10
          obtain ⟨lower, lowerCall, _⟩ := minimum_value low10 p11
          obtain ⟨high01, high01Call, _⟩ := maximum_value p00 p01
          obtain ⟨high10, high10Call, _⟩ := maximum_value high01 p10
          obtain ⟨upper, upperCall, _⟩ := maximum_value high10 p11
          simp [Array.index_usize, Array.make, low01Call, low10Call, lowerCall,
            high01Call, high10Call, upperCall, Products.scale_call]
          apply bind_total (FixedTotal.floor_div_total lower _)
          intro result
          cases result with
          | Err failure =>
            simp [
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok low =>
            simp only [bind_tc_ok]
            apply bind_total (FixedTotal.ceil_div_total upper _)
            intro result
            cases result with
            | Err failure =>
              simp [
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok high => exact ⟨.Ok { lower := low, upper := high }, rfl⟩

theorem div_positive_total (first second : Interval) :
    ∃ returned, fixed.Enclosure.div_positive first second = ok returned := by
  simp only [fixed.Enclosure.div_positive, lift, bind_tc_ok, Products.scale_call]
  by_cases nonpositive : second.lower <= 0#i128
  · rw [if_pos nonpositive]
    exact ⟨_, rfl⟩
  · rw [if_neg nonpositive]
    apply bind_total (FixedTotal.checked_total _)
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok low =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      apply bind_total (FixedTotal.checked_total _)
      intro result
      cases result with
      | Err failure =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok high =>
        simp only [bind_tc_ok]
        apply bind_total (FixedTotal.floor_div_total low second.lower)
        intro result
        cases result with
        | Err failure =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok lowFirst =>
          simp only [bind_tc_ok]
          apply bind_total (FixedTotal.floor_div_total low second.upper)
          intro result
          cases result with
          | Err failure =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok lowSecond =>
            simp only [bind_tc_ok]
            apply bind_total (FixedTotal.ceil_div_total high second.lower)
            intro result
            cases result with
            | Err failure =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok highFirst =>
              simp only [bind_tc_ok]
              apply bind_total (FixedTotal.ceil_div_total high second.upper)
              intro result
              cases result with
              | Err failure =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              | Ok highSecond =>
                obtain ⟨lower, lowerCall, _⟩ := minimum_value lowFirst lowSecond
                obtain ⟨upper, upperCall⟩ := FixedTotal.maximum_total highFirst highSecond
                exact ⟨.Ok { lower, upper }, by
                  simp [Array.index_usize, Array.make, lowerCall, upperCall]⟩

theorem square_total (interval : Interval) :
    ∃ returned, fixed.Enclosure.square interval = ok returned := by
  simp only [fixed.Enclosure.square, lift, bind_tc_ok]
  apply bind_total (FixedTotal.checked_total _)
  intro result
  cases result with
  | Err failure =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply bind_total (FixedTotal.checked_total _)
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok second =>
      simp only [bind_tc_ok]
      have lowTotal : ∃ low, (if interval.lower <= 0#i128 then
          if 0#i128 <= interval.upper then ok 0#i128
          else core.cmp.Ord.min.trait_default core.cmp.OrdI128 first second
        else core.cmp.Ord.min.trait_default core.cmp.OrdI128 first second) = ok low := by
        obtain ⟨low, called, _⟩ := minimum_value first second
        by_cases left : interval.lower <= 0#i128 <;>
          by_cases right : 0#i128 <= interval.upper <;> simp [left, right, called]
      apply bind_total lowTotal
      intro low
      simp only [Products.scale_call, bind_tc_ok]
      apply bind_total (FixedTotal.floor_div_total low _)
      intro result
      cases result with
      | Err failure =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok lower =>
        simp only [bind_tc_ok]
        apply bind_total (FixedTotal.maximum_total first second)
        intro high
        apply bind_total (FixedTotal.ceil_div_total high _)
        intro result
        cases result with
        | Err failure =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok upper => exact ⟨.Ok { lower, upper }, rfl⟩

theorem magnitude_total (interval : Interval) :
    ∃ returned, fixed.Enclosure.magnitude interval = ok returned := by
  simp only [fixed.Enclosure.magnitude, lift, bind_tc_ok]
  by_cases left : interval.lower < 0#i128
  · rw [if_pos left]
    apply bind_total (FixedTotal.checked_total _)
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok lower =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      by_cases right : interval.upper < 0#i128
      · rw [if_pos right]
        apply bind_total (FixedTotal.checked_total _)
        intro result
        cases result with
        | Err failure =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok upper =>
          apply bind_total (FixedTotal.maximum_total lower upper)
          intro magnitude
          exact ⟨.Ok magnitude, rfl⟩
      · rw [if_neg right]
        apply bind_total (FixedTotal.maximum_total lower interval.upper)
        intro magnitude
        exact ⟨.Ok magnitude, rfl⟩
  · rw [if_neg left]
    by_cases right : interval.upper < 0#i128
    · rw [if_pos right]
      apply bind_total (FixedTotal.checked_total _)
      intro result
      cases result with
      | Err failure =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok upper =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        apply bind_total (FixedTotal.maximum_total interval.lower upper)
        intro magnitude
        exact ⟨.Ok magnitude, rfl⟩
    · rw [if_neg right]
      apply bind_total (FixedTotal.maximum_total interval.lower interval.upper)
      intro magnitude
      exact ⟨.Ok magnitude, rfl⟩

#print axioms mul_total
#print axioms div_positive_total
#print axioms square_total
#print axioms magnitude_total

end Navier.FreeSurfaceGeometrySource.IntervalTotal
