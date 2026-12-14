import Navier.FreeSurfaceResponseCurl.Source.JetValue
import Navier.FreeSurfaceResponseCurl.Source.Receipt
import Navier.FreeSurfaceResponseCurl.Source.Scale

/-! The emitted evaluator uses one physical and temporal chart for all six phases. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_call)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open free_surface.response.vorticity
open SharedArithmetic
open scoped Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure ModeCalls (rows : Array free_surface.response.words.RowWords 2#usize)
    (time : CellInterpolation) (depth : kernel.Depth) (scale : kernel.PhysicalScale)
    (output : VorticityMode) (cosine sine : kernel.Jets) : Prop where
  cosine_jets : kernel.phase_jets (entry rows (0 : Fin 2)) time depth = ok (.Ok cosine)
  sine_jets : kernel.phase_jets (entry rows (1 : Fin 2)) time depth = ok (.Ok sine)
  cosine_assembly : kernel.assemble_phase cosine sine 0#usize (entry rows (0 : Fin 2)).integer_wave scale =
    ok (.Ok output.cosine)
  sine_assembly : kernel.assemble_phase sine cosine 1#usize (entry rows (0 : Fin 2)).integer_wave scale =
    ok (.Ok output.sine)
  wave_eq : output.wave = (entry rows (0 : Fin 2)).integer_wave

theorem mode_calls (rows : Array free_surface.response.words.RowWords 2#usize)
    (time : CellInterpolation) (depth : kernel.Depth) (scale : kernel.PhysicalScale)
    (output : VorticityMode) (actual : kernel.mode rows time depth scale = ok (.Ok output)) :
    ∃ cosine sine, ModeCalls rows time depth scale output cosine sine := by
  let cosineRow := entry rows (0 : Fin 2)
  let sineRow := entry rows (1 : Fin 2)
  unfold kernel.mode at actual
  simp only [entry_call rows 0#usize (by decide), entry_call rows 1#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (kernel.phase_jets cosineRow time depth) as cosine, cosineCall at actual
  unwrap_checked (kernel.phase_jets sineRow time depth) as sine, sineCall at actual
  unwrap_checked (kernel.assemble_phase cosine sine 0#usize cosineRow.integer_wave scale)
    as cx, cosineAssembly at actual
  unwrap_checked (kernel.assemble_phase sine cosine 1#usize cosineRow.integer_wave scale)
    as sx, sineAssembly at actual
  cases actual
  exact ⟨cosine, sine, cosineCall, sineCall, cosineAssembly, sineAssembly, rfl⟩

structure EvaluationCalls (input : VorticityWords) (output : Array VorticityMode 3#usize)
    (time : CellInterpolation) (depth : kernel.Depth) (exponent : I32) (scale : kernel.PhysicalScale) : Prop where
  time_call : free_surface.response.vertical_enstrophy.kernel.CellInterpolation.new
    input.time (rows input 0 0).temporal.stages = ok (.Ok time)
  depth_call : kernel.depth_parts input.depth = ok (.Ok depth)
  scale_call : kernel.physical_scale (rows input 0 0).«parameters» exponent = ok (.Ok scale)
  mode_calls : ∀ mode : Fin 3, kernel.mode (entry input.rows mode) time depth scale = ok (.Ok (entry output mode))
  exponent_eq : depth.fraction.val ≤ 1074 → exponent.val = fieldExponent time depth

theorem evaluation_calls (input : VorticityWords) (output : Array VorticityMode 3#usize)
    (actual : kernel.evaluate input = ok (.Ok output)) :
    ∃ time depth exponent scale, EvaluationCalls input output time depth exponent scale := by
  let base := rows input 0 0
  let firstMode := entry input.rows (0 : Fin 3)
  let secondMode := entry input.rows (1 : Fin 3)
  let thirdMode := entry input.rows (2 : Fin 3)
  unfold kernel.evaluate at actual
  rw [entry_call input.rows 0#usize (by decide), bind_tc_ok] at actual
  rw [entry_call (entry input.rows ⟨(0#usize : Usize).val, by decide⟩) 0#usize (by decide), bind_tc_ok] at actual
  unwrap_checked (free_surface.response.vertical_enstrophy.kernel.CellInterpolation.new
    input.time base.temporal.stages) as time, timeCall at actual
  unwrap_checked (kernel.depth_parts input.depth) as depth, depthCall at actual
  let weights : free_surface.response.vertical_enstrophy.kernel.TimeWeights := time
  have fractionalCall : free_surface.response.vertical_enstrophy.kernel.CellInterpolation.denominator_exponent
      time = ok weights.fractional_bits := rfl
  have degreeCall : kernel.DEGREE = ok 9#usize := by
    rw [kernel.DEGREE, free_surface.response.MAX_VERTICAL]
    obtain ⟨degree, called, value⟩ := spec_imp_exists
      (Usize.add_spec (x := 8#usize) (y := 1#usize) (by scalar_tac))
    have same : degree = 9#usize := UScalar.eq_imp _ _ (by scalar_tac)
    simpa only [same] using called
  have coefficientConst : kernel.COEFFICIENT_EXPONENT = (-1074)#i32 := by with_unfolding_all rfl
  simp only [fractionalCall, degreeCall, coefficientConst, bind_tc_ok] at actual
  obtain ⟨timeExponent, timeExponentCall, rest⟩ := bind_success ((-1074)#i32 - weights.fractional_bits) _ _ actual
  obtain ⟨spaceExponent, spaceExponentCall, rest⟩ := bind_success (9#usize * depth.fraction) _ _ rest
  simp only [lift, bind_tc_ok] at rest
  obtain ⟨exponent, exponentCall, rest⟩ := bind_success (timeExponent - UScalar.hcast .I32 spaceExponent) _ _ rest
  unwrap_checked (kernel.physical_scale base.«parameters» exponent) as scale, scaleCall at rest
  unwrap_checked (kernel.mode firstMode time depth scale) as first, firstCall at rest
  rw [entry_call input.rows 1#usize (by decide), bind_tc_ok] at rest
  unwrap_checked (kernel.mode secondMode time depth scale) as second, secondCall at rest
  rw [entry_call input.rows 2#usize (by decide), bind_tc_ok] at rest
  unwrap_checked (kernel.mode thirdMode time depth scale) as third, thirdCall at rest
  cases rest
  refine ⟨time, depth, exponent, scale, timeCall, depthCall, scaleCall, ?_, ?_⟩
  · intro mode
    fin_cases mode
    · exact firstCall
    · exact secondCall
    · exact thirdCall
  · intro bounded
    have spaceValue : spaceExponent.val = 9 * depth.fraction.val := unsigned_mul_value spaceExponentCall
    have cast : (UScalar.hcast .I32 spaceExponent).val = (spaceExponent.val : ℤ) := by
      simpa only [lift, spec_ok] using (UScalar.hcast_inBounds_spec .I32 spaceExponent (by scalar_tac))
    rw [sub_value exponentCall, sub_value timeExponentCall, cast, spaceValue]
    simp only [fieldExponent, Nat.cast_mul, Nat.cast_ofNat]
    rfl

end Navier.FreeSurfaceResponseCurl.Source
