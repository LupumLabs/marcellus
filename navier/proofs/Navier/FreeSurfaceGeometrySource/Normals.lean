import Navier.FreeSurfaceGeometrySource.Roots
import Navier.FreeSurfaceGeometrySource.Squares
import Navier.FreeSurfaceGeometrySource.Division
import Navier.FreeSurfaceGeometrySource.Arrays

/-! Direct inclusion of the actual returned normal component boxes. This does
not transfer their diameter through subsequent host normalization or rounding. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Normals

open free_surface.geometry Arithmetic Flow Products
open Navier.FreeSurface.PhaseSource (arrayWord)

theorem one_call : fixed.Enclosure.ONE =
    ok {lower := 281474976710656#i128, upper := 281474976710656#i128} := by
  unfold fixed.Enclosure.ONE
  rw [scale_call]
  rfl

theorem one_contains : Contains
    {lower := 281474976710656#i128, upper := 281474976710656#i128} (1 : ℝ) := by
  norm_num [Contains, scale]

theorem normals_enclose {gradient : Array Interval 2#usize} {first second : ℝ}
    {returned : Array Interval 3#usize}
    (firstInside : Contains (arrayWord gradient 0) first)
    (secondInside : Contains (arrayWord gradient 1) second)
    (called : kernel.normals gradient = ok (.Ok returned)) :
    let denominator := Real.sqrt (1+first*first+second*second)
    Contains (Arrays.at3 returned 0) (-first/denominator) ∧
      Contains (Arrays.at3 returned 1) (-second/denominator) ∧
      Contains (Arrays.at3 returned 2) (1/denominator) := by
  simp only [kernel.normals, one_call, bind_tc_ok, Arrays.read0, Arrays.read1] at called
  obtain ⟨firstSquare, firstSquareCall, tail⟩ := continued called (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨firstSum, firstSumCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨secondSquare, secondSquareCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨squared, squaredCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨denominator, denominatorCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨firstNegative, firstNegativeCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨normal0, normal0Call, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨secondNegative, secondNegativeCall, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨normal1, normal1Call, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨normal2, normal2Call, tail⟩ := continued tail (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
  cases tail
  have firstSquareInside := Squares.square_encloses firstInside firstSquareCall
  have secondSquareInside := Squares.square_encloses secondInside secondSquareCall
  have squaredInside := add_encloses
    (add_encloses one_contains firstSquareInside firstSumCall) secondSquareInside squaredCall
  have denominatorInside := Roots.sqrt_encloses squaredInside denominatorCall
  refine ⟨?_, ?_, ?_⟩
  · simpa [Arrays.at3, Array.make] using Division.div_encloses
      (neg_encloses firstInside firstNegativeCall) denominatorInside normal0Call
  · simpa [Arrays.at3, Array.make] using Division.div_encloses
      (neg_encloses secondInside secondNegativeCall) denominatorInside normal1Call
  · simpa [Arrays.at3, Array.make] using Division.div_encloses one_contains denominatorInside normal2Call

#print axioms normals_enclose

end Navier.FreeSurfaceGeometrySource.Normals
