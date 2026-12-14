import Navier.FreeSurfaceGeometrySource.KernelBoxTotal
import Navier.FreeSurfaceGeometrySource.MeterTotal
import Navier.FreeSurfaceGeometrySource.PhaseIdentity

/-! Typed return of the actual point bundle, including its finite phase kernel.
No incoming coordinate enclosure or independent cancellation value is assumed
accurate here. Numerical inclusion and arbitrary-observation search safety are
separate theorems. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.KernelPointTotal

open free_surface.geometry Arithmetic TotalFlow
open Navier.FreeSurface.PhaseSource (arrayWord)

-- Each tactic branch applies one checked source-leaf theorem. Failed matching
-- cannot unfold another numerical function body to manufacture a match.
macro "geometry_state_step" : tactic => `(tactic|
  first
  | (with_reducible exact ⟨_, rfl⟩)
  | (with_reducible apply bind_total (FixedTotal.checked_total _)
     intro result
     cases result <;> try dsimp only
     all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_total (IntervalTotal.mul_total _ _)
     intro result
     cases result <;> try dsimp only
     all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_total (FixedTotal.add_total _ _)
     intro result
     cases result <;> try dsimp only
     all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_total (FixedTotal.sub_total _ _)
     intro result
     cases result <;> try dsimp only
     all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_total (IntervalSimpleTotal.expand_total _ _)
     intro result
     cases result <;> try dsimp only
     all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_total (MeterTotal.phase_total _)
     intro pair
     rcases pair with ⟨result, next⟩
     cases result <;> try dsimp only
     all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_total (MeterTotal.point_total _)
     intro pair
     rcases pair with ⟨result, next⟩
     cases result <;> try dsimp only
     all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2]))
theorem contribution_total (graph : Graph) (mode : Usize)
    (coordinates : Array free_surface.phase.TurnCoordinate 2#usize)
    (errors : Array I128 2#usize) (meter : Meter) (inside : mode.val < 3) :
    ∃ returned, kernel.contribution graph mode coordinates errors meter = ok returned := by
  have waveRead := Arrays.read3 free_surface.response.WAVES mode inside
  have coefficientRead := Arrays.read3 graph.coefficients mode inside
  obtain ⟨firstFactor, firstCall, _⟩ := Machine.i32_scaled
    (arrayWord (Arrays.at3 free_surface.response.WAVES ⟨mode.val, inside⟩) 0)
  obtain ⟨secondFactor, secondCall, _⟩ := Machine.i32_scaled
    (arrayWord (Arrays.at3 free_surface.response.WAVES ⟨mode.val, inside⟩) 1)
  obtain ⟨phase, phaseCall, _⟩ := PhaseIdentity.evaluate_encloses
    (Arrays.at3 free_surface.response.WAVES ⟨mode.val, inside⟩) coordinates
  obtain ⟨meterPair, meterCall⟩ := MeterTotal.phase_total meter
  rcases meterPair with ⟨meterResult, nextMeter⟩
  simp only [kernel.contribution, waveRead, coefficientRead, Arrays.read0, Arrays.read1,
    lift, Products.scale_call, firstCall, secondCall, fixed.Enclosure.point, phaseCall,
    free_surface.phase.PhaseEnclosure.impl.cosine, free_surface.phase.PhaseEnclosure.impl.sine,
    free_surface.phase.Q48Interval.lower_q48, free_surface.phase.Q48Interval.upper_q48,
    meterCall, bind_tc_ok]
  cases meterResult with
  | Err failure =>
    repeat' geometry_state_step
  | Ok unitValue =>
    repeat' geometry_state_step
    change ∃ returned, (do let result ← fixed.Enclosure.expand _ _; _) = ok returned
    repeat' geometry_state_step

theorem point_total (graph : Graph) (ray : Ray) (parameter : I128) (meter : Meter) :
    ∃ returned, kernel.point graph ray parameter meter = ok returned := by
  obtain ⟨meterPair, meterCall⟩ := MeterTotal.point_total meter
  rcases meterPair with ⟨meterResult, nextMeter⟩
  simp only [kernel.point, fixed.Enclosure.point, Arrays.read0, Arrays.read1,
    Arrays.read3_0, Arrays.read3_1, Arrays.read3_2, meterCall, bind_tc_ok]
  cases meterResult with
  | Err failure => exact ⟨_, rfl⟩
  | Ok unitValue =>
    change ∃ returned, (do let result ← fixed.Enclosure.mul _ _; _) = ok returned
    repeat' geometry_state_step
    apply bind_total (BridgeTotal.coordinate_total _)
    intro result
    cases result with
    | Err failure => exact ⟨_, rfl⟩
    | Ok coordinate =>
      rcases coordinate with ⟨firstWord, firstError⟩
      change ∃ returned, (do let result ← fixed.Enclosure.mul _ _; _) = ok returned
      repeat' geometry_state_step
      apply bind_total (BridgeTotal.coordinate_total _)
      intro result
      cases result with
      | Err failure => exact ⟨_, rfl⟩
      | Ok coordinate =>
        rcases coordinate with ⟨secondWord, secondError⟩
        change ∃ returned, (do let pair ← kernel.contribution graph 0#usize _ _ nextMeter; _) = ok returned
        apply bind_total (contribution_total graph 0#usize _ _ nextMeter (by decide))
        intro pair
        rcases pair with ⟨result, firstMeter⟩
        cases result with
        | Err failure => exact ⟨_, rfl⟩
        | Ok first =>
          change ∃ returned, (do let pair ← kernel.contribution graph 1#usize _ _ firstMeter; _) = ok returned
          apply bind_total (contribution_total graph 1#usize _ _ firstMeter (by decide))
          intro pair
          rcases pair with ⟨result, secondMeter⟩
          cases result with
          | Err failure => exact ⟨_, rfl⟩
          | Ok second =>
            change ∃ returned, (do let pair ← kernel.contribution graph 2#usize _ _ secondMeter; _) = ok returned
            apply bind_total (contribution_total graph 2#usize _ _ secondMeter (by decide))
            intro pair
            rcases pair with ⟨result, thirdMeter⟩
            cases result with
            | Err failure => exact ⟨_, rfl⟩
            | Ok third =>
              change ∃ returned, (do let result ← fixed.Enclosure.add _ _; _) = ok returned
              repeat' geometry_state_step

#print axioms contribution_total
#print axioms point_total

end Navier.FreeSurfaceGeometrySource.KernelPointTotal
