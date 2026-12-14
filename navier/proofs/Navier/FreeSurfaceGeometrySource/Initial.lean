import Navier.FreeSurfaceGeometrySource.InitialMath
import Navier.FreeSurfaceGeometrySource.Division

/-! The actual initial search admits either a strict full-domain height miss
or a closed window containing every possible root. Its existence bit is proved
from continuity and the checked outward upper height crossing. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Initial

open free_surface.geometry Arithmetic Flow Products SearchMeaning

structure WindowSound (query : Query) (node : search.Node) : Prop where
  shape : 0 ≤ node.interval.lower.val ∧ node.interval.lower.val ≤ node.interval.upper.val ∧
    node.interval.upper.val ≤ query.ray.cutoff.val
  captures : ∀ parameter, Domain query parameter → Root query parameter → In node.interval parameter
  prefix_free : PrefixFree query node.interval.lower
  existence : node.existence = true → Exists query node.interval
  depth : node.depth = 0#u8

theorem initial_sound {query : Query} {returned : search.Initial}
    (facts : Facts query) (called : search.initial query = ok (.Ok returned)) :
    if returned.miss then Miss query else WindowSound query returned.node := by
  simp only [search.initial, Arrays.read3_2, fixed.Enclosure.point, bind_tc_ok] at called
  obtain ⟨direction, directionCall, tail⟩ := continued called (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨last, lastCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨vertical, verticalCall, verticalValue⟩ := minimum_value
    (Arrays.at3 query.ray.origin 2).lower last.lower
  rw [verticalCall, bind_tc_ok] at tail
  have lastInside := add_encloses (facts.ray.origin 2)
    (mul_encloses (facts.ray.direction 2) (Arithmetic.point_encloses query.ray.cutoff).2 directionCall) lastCall
  change Contains last (Meaning.position query.words (real query.ray.cutoff) 2) at lastInside
  by_cases separated : vertical > query.graph.height
  · simp only [if_pos separated] at tail
    obtain ⟨empty, emptyCall, tail⟩ := bind_success tail
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at tail
    cases tail
    exact InitialMath.miss_of_height_separation facts lastInside verticalValue (by scalar_tac)
  · simp only [if_neg separated] at tail
    obtain ⟨down, downCall, tail⟩ := continued tail (by
      intro failure
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    simp only [bind_tc_ok] at tail
    by_cases notDown : down.lower <= 0#i128
    · simp only [if_pos notDown] at tail
      cases tail
    · simp only [if_neg notDown, lift] at tail
      obtain ⟨lowerNumerator, lowerNumeratorCall, tail⟩ := continued tail (by
        intro failure
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
      simp only [bind_tc_ok] at tail
      obtain ⟨upperNumerator, upperNumeratorCall, tail⟩ := continued tail (by
        intro failure
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
      simp only [bind_tc_ok] at tail
      obtain ⟨lowerDivision, lowerDivisionCall, tail⟩ := continued tail (by
        intro failure
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
      simp only [bind_tc_ok] at tail
      obtain ⟨upperDivision, upperDivisionCall, tail⟩ := continued tail (by
        intro failure
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
      simp only [bind_tc_ok] at tail
      obtain ⟨maximum, maximumCall, maximumValue⟩ := maximum_value lowerDivision.lower 0#i128
      rw [maximumCall, bind_tc_ok] at tail
      obtain ⟨lower, lowerCall, lowerValue⟩ := minimum_value maximum query.ray.cutoff
      rw [lowerCall, bind_tc_ok] at tail
      obtain ⟨upper, upperCall, upperValue⟩ := minimum_value upperDivision.upper query.ray.cutoff
      rw [upperCall, bind_tc_ok] at tail
      by_cases unordered : lower > upper
      · simp only [if_pos unordered] at tail
        cases tail
      · simp only [if_neg unordered, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
        cases tail
        let data : InitialMath.Data := {
          down, lowerNumerator, upperNumerator, lowerDivision, upperDivision, lower, upper }
        have equations : InitialMath.Equations query data := {
          down := neg_encloses (facts.ray.direction 2) downCall
          positive := by scalar_tac
          lowerNumerator := checked_sub_value (checked_success lowerNumeratorCall)
          upperNumerator := checked_add_value (checked_success upperNumeratorCall)
          lowerDivision := Division.div_encloses
            (Arithmetic.point_encloses lowerNumerator).2 (Arithmetic.point_encloses down.upper).2 lowerDivisionCall
          upperDivision := Division.div_encloses
            (Arithmetic.point_encloses upperNumerator).2 (Arithmetic.point_encloses down.lower).2 upperDivisionCall
          lower := by simpa only [maximumValue, show (0#i128).val = 0 from rfl] using lowerValue
          upper := upperValue
          ordered := by scalar_tac }
        constructor
        · exact InitialMath.shape facts equations
        · intro parameter domain root
          exact InitialMath.captures facts equations domain root
        · exact InitialMath.prefix_free facts equations
        · intro existsBit
          have within : upperDivision.upper.val ≤ query.ray.cutoff.val := by scalar_tac
          exact InitialMath.exists_when_closed facts equations within
        · rfl

#print axioms initial_sound

end Navier.FreeSurfaceGeometrySource.Initial
