import Navier.FreeSurfaceGeometrySource.KernelPointTotal
import Navier.FreeSurfaceGeometrySource.Accounting
import Navier.FreeSurfaceGeometrySource.RefineControl

/-! Bounds on the actual contribution and point counters, including partial
refusals. Each frame bound composes equations of the actual called Meter or
contribution function. A finite numerical result is not assumed accurate here. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.KernelAccounting

open free_surface.geometry Arithmetic RefineControl
open Navier.FreeSurface.PhaseSource (arrayWord)

macro "geometry_counter_finish" : tactic => `(tactic|
  first
  | (with_reducible refine ⟨_, rfl, ?_⟩
     first
     | exact Accounting.reflexive _ _ _ _ _
     | (apply Accounting.weaken
        · assumption
        all_goals omega)))

macro "geometry_counter_step" : tactic => `(tactic|
  first
  | geometry_counter_finish
  | (with_reducible apply bind_post (FixedTotal.checked_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_post (IntervalTotal.mul_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_post (FixedTotal.add_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_post (FixedTotal.sub_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2])
  | (with_reducible apply bind_post (IntervalSimpleTotal.expand_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       GeometryRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok, fixed.Enclosure.point,
       Arrays.read0, Arrays.read1, Arrays.read3_0, Arrays.read3_1, Arrays.read3_2]))

theorem contribution_post (graph : Graph) (mode : Usize)
    (coordinates : Array free_surface.phase.TurnCoordinate 2#usize)
    (errors : Array I128 2#usize) (meter : Meter) (inside : mode.val < 3) :
    ∃ returned, kernel.contribution graph mode coordinates errors meter = ok returned ∧
      Accounting.Bound meter returned.2 0 0 0 1 := by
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
  have phaseBound := Accounting.phase_bound meterCall
  simp only [kernel.contribution, waveRead, coefficientRead, Arrays.read0, Arrays.read1,
    lift, Products.scale_call, firstCall, secondCall, fixed.Enclosure.point, phaseCall,
    free_surface.phase.PhaseEnclosure.impl.cosine, free_surface.phase.PhaseEnclosure.impl.sine,
    free_surface.phase.Q48Interval.lower_q48, free_surface.phase.Q48Interval.upper_q48,
    meterCall, bind_tc_ok]
  cases meterResult with
  | Err failure => repeat' geometry_counter_step
  | Ok unitValue =>
    repeat' geometry_counter_step
    change ∃ returned, (do let result ← fixed.Enclosure.expand _ _; _) = ok returned ∧ _
    repeat' geometry_counter_step

theorem contribution_bound {graph : Graph} {mode : Usize}
    {coordinates : Array free_surface.phase.TurnCoordinate 2#usize}
    {errors : Array I128 2#usize} {meter after : Meter}
    {returned : core.result.Result kernel.Contribution GeometryRefusal}
    (inside : mode.val < 3)
    (called : kernel.contribution graph mode coordinates errors meter = ok (returned, after)) :
    Accounting.Bound meter after 0 0 0 1 := by
  obtain ⟨pair, exactCall, property⟩ := contribution_post graph mode coordinates errors meter inside
  rw [called] at exactCall
  cases exactCall
  exact property

theorem point_post (graph : Graph) (ray : Ray) (parameter : I128) (meter : Meter) :
    ∃ returned, kernel.point graph ray parameter meter = ok returned ∧
      Accounting.Bound meter returned.2 1 0 1 3 := by
  obtain ⟨meterPair, meterCall⟩ := MeterTotal.point_total meter
  rcases meterPair with ⟨meterResult, nextMeter⟩
  have pointBound := Accounting.point_bound meterCall
  simp only [kernel.point, fixed.Enclosure.point, Arrays.read0, Arrays.read1,
    Arrays.read3_0, Arrays.read3_1, Arrays.read3_2, meterCall, bind_tc_ok]
  cases meterResult with
  | Err failure => geometry_counter_finish
  | Ok unitValue =>
    change ∃ returned, (do let result ← fixed.Enclosure.mul _ _; _) = ok returned ∧ _
    repeat' geometry_counter_step
    apply bind_post (BridgeTotal.coordinate_total _)
    intro result
    cases result with
    | Err failure => geometry_counter_finish
    | Ok coordinate =>
      rcases coordinate with ⟨firstWord, firstError⟩
      change ∃ returned, (do let result ← fixed.Enclosure.mul _ _; _) = ok returned ∧ _
      repeat' geometry_counter_step
      apply bind_post (BridgeTotal.coordinate_total _)
      intro result
      cases result with
      | Err failure => geometry_counter_finish
      | Ok coordinate =>
        rcases coordinate with ⟨secondWord, secondError⟩
        change ∃ returned, (do let pair ← kernel.contribution graph 0#usize _ _ nextMeter; _) = ok returned ∧ _
        obtain ⟨firstPair, firstCall, firstCost⟩ := contribution_post graph 0#usize _ _ nextMeter (by decide)
        rcases firstPair with ⟨firstResult, firstMeter⟩
        have firstBound := Accounting.transitive pointBound firstCost
        rw [firstCall, bind_tc_ok]
        cases firstResult with
        | Err failure => geometry_counter_finish
        | Ok first =>
          change ∃ returned, (do let pair ← kernel.contribution graph 1#usize _ _ firstMeter; _) = ok returned ∧ _
          obtain ⟨secondPair, secondCall, secondCost⟩ := contribution_post graph 1#usize _ _ firstMeter (by decide)
          rcases secondPair with ⟨secondResult, secondMeter⟩
          have secondBound := Accounting.transitive firstBound secondCost
          rw [secondCall, bind_tc_ok]
          cases secondResult with
          | Err failure => geometry_counter_finish
          | Ok second =>
            change ∃ returned, (do let pair ← kernel.contribution graph 2#usize _ _ secondMeter; _) = ok returned ∧ _
            obtain ⟨thirdPair, thirdCall, thirdCost⟩ := contribution_post graph 2#usize _ _ secondMeter (by decide)
            rcases thirdPair with ⟨thirdResult, thirdMeter⟩
            have thirdBound := Accounting.transitive secondBound thirdCost
            rw [thirdCall, bind_tc_ok]
            cases thirdResult with
            | Err failure => geometry_counter_finish
            | Ok third =>
              change ∃ returned, (do let result ← fixed.Enclosure.add _ _; _) = ok returned ∧ _
              repeat' geometry_counter_step

theorem point_bound {graph : Graph} {ray : Ray} {parameter : I128} {meter after : Meter}
    {returned : core.result.Result kernel.Point GeometryRefusal}
    (called : kernel.point graph ray parameter meter = ok (returned, after)) :
    Accounting.Bound meter after 1 0 1 3 := by
  obtain ⟨pair, exactCall, property⟩ := point_post graph ray parameter meter
  rw [called] at exactCall
  cases exactCall
  exact property

#print axioms contribution_post
#print axioms contribution_bound
#print axioms point_post
#print axioms point_bound

end Navier.FreeSurfaceGeometrySource.KernelAccounting
