import Navier.FreeSurfaceGeometrySource.Contribution
import Navier.FreeSurfaceGeometrySource.Meaning

/-! Inclusion of the actual point bundle at the represented ray parameter.
The graph and ray data premises name concrete original-word enclosures; their
admission is a separate source theorem, not an input validity Boolean. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Point

open free_surface.geometry Arithmetic Flow Products
open Navier.FreeSurface.PhaseSource (arrayWord)

private theorem finite_mode
    {graph : Graph} {mode : Fin 3} {nativeMode : Usize}
    {coordinates : Array free_surface.phase.TurnCoordinate 2#usize}
    {errors : Array I128 2#usize} {work after : Meter} {returned : kernel.Contribution}
    {x y : ℝ} (decoded : Meaning.GraphDecoded graph)
    (waveRead : Array.index_usize free_surface.response.WAVES nativeMode = ok (Meaning.wave mode))
    (coefficientRead : Array.index_usize graph.coefficients nativeMode =
      ok (Arrays.at3 graph.coefficients mode))
    (first : Quadratures.CoordinateBound (arrayWord coordinates 0) (arrayWord errors 0)
      (Meaning.wavenumber graph*x))
    (second : Quadratures.CoordinateBound (arrayWord coordinates 1) (arrayWord errors 1)
      (Meaning.wavenumber graph*y))
    (called : kernel.contribution graph nativeMode coordinates errors work = ok (.Ok returned, after)) :
    Contains returned.height (Meaning.modeHeight graph mode x y) ∧
      Contains (arrayWord returned.gradient 0) (Meaning.modeSlope graph mode 0 x y) ∧
      Contains (arrayWord returned.gradient 1) (Meaning.modeSlope graph mode 1 x y) := by
  have signs := Arrays.waves_nonnegative mode
  have included := Contribution.contribution_encloses waveRead coefficientRead signs.1 signs.2
    first second (decoded.coefficients mode 0) (decoded.coefficients mode 1) decoded.k0 called
  simpa only [Meaning.modeHeight, Meaning.modeSlope, Meaning.angle, Meaning.wave] using included

theorem point_encloses {graph : Graph} {ray : Ray} {words : RayWords}
    {parameter : I128} {work after : Meter} {returned : kernel.Point}
    (graphDecoded : Meaning.GraphDecoded graph) (rayDecoded : Meaning.RayDecoded ray words)
    (called : kernel.point graph ray parameter work = ok (.Ok returned, after)) :
    Contains returned.clearance (Meaning.clearance graph words ((parameter.val : ℝ)/scale)) ∧
      Contains returned.derivative (Meaning.derivative graph words ((parameter.val : ℝ)/scale)) ∧
      Contains (arrayWord returned.gradient 0)
        (Meaning.slope graph 0 (Meaning.position words ((parameter.val : ℝ)/scale) 0)
          (Meaning.position words ((parameter.val : ℝ)/scale) 1)) ∧
      Contains (arrayWord returned.gradient 1)
        (Meaning.slope graph 1 (Meaning.position words ((parameter.val : ℝ)/scale) 0)
          (Meaning.position words ((parameter.val : ℝ)/scale) 1)) := by
  simp only [kernel.point] at called
  obtain ⟨pointUnit, pointWork, pointCall, tail⟩ := action_continued called (by
    intro failure prior
    refine ⟨failure, prior, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fixed.Enclosure.point,
    Arrays.read3_0, Arrays.read3_1, Arrays.read3_2] at tail
  obtain ⟨dx, dxCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨x, xCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨dy, dyCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨y, yCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨radiansX, radiansXCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨coordinateX, coordinateXCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  rcases coordinateX with ⟨turnX, errorX⟩
  simp only [bind_tc_ok] at tail
  obtain ⟨radiansY, radiansYCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨coordinateY, coordinateYCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, pointWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  rcases coordinateY with ⟨turnY, errorY⟩
  simp only [bind_tc_ok] at tail
  obtain ⟨first, firstWork, firstCall, tail⟩ := action_continued tail (by
    intro failure prior
    refine ⟨failure, prior, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  obtain ⟨second, secondWork, secondCall, tail⟩ := action_continued tail (by
    intro failure prior
    refine ⟨failure, prior, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  obtain ⟨third, thirdWork, thirdCall, tail⟩ := action_continued tail (by
    intro failure prior
    refine ⟨failure, prior, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Arrays.read0, Arrays.read1, Arrays.make0, Arrays.make1] at tail
  obtain ⟨height01, height01Call, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨height, heightCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradient01X, gradient01XCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradientX, gradientXCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradient01Y, gradient01YCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradientY, gradientYCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨dz, dzCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨z, zCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨clearance, clearanceCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨directionX, directionXCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨directionY, directionYCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨horizontal, horizontalCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨derivative, derivativeCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, thirdWork, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at tail
  obtain ⟨same, _⟩ := tail
  cases same
  have parameterInside := (Arithmetic.point_encloses parameter).2
  have xInside := add_encloses (rayDecoded.origin 0)
    (mul_encloses (rayDecoded.direction 0) parameterInside dxCall) xCall
  have yInside := add_encloses (rayDecoded.origin 1)
    (mul_encloses (rayDecoded.direction 1) parameterInside dyCall) yCall
  have radiansXInside := mul_encloses graphDecoded.k0 xInside radiansXCall
  have radiansYInside := mul_encloses graphDecoded.k0 yInside radiansYCall
  have firstBound := Quadratures.coordinate_bound radiansXInside coordinateXCall
  have secondBound := Quadratures.coordinate_bound radiansYInside coordinateYCall
  have firstArray : Quadratures.CoordinateBound
      (arrayWord (Array.make 2#usize [turnX, turnY]) 0)
      (arrayWord (Array.make 2#usize [errorX, errorY]) 0)
      (Meaning.wavenumber graph*Meaning.position words ((parameter.val : ℝ)/scale) 0) := by
    simpa only [Arrays.make0, Meaning.position] using firstBound
  have secondArray : Quadratures.CoordinateBound
      (arrayWord (Array.make 2#usize [turnX, turnY]) 1)
      (arrayWord (Array.make 2#usize [errorX, errorY]) 1)
      (Meaning.wavenumber graph*Meaning.position words ((parameter.val : ℝ)/scale) 1) := by
    simpa only [Arrays.make1, Meaning.position] using secondBound
  have firstIncluded := finite_mode graphDecoded (Arrays.read3_0 free_surface.response.WAVES)
    (Arrays.read3_0 graph.coefficients) firstArray secondArray firstCall
  have secondIncluded := finite_mode graphDecoded (Arrays.read3_1 free_surface.response.WAVES)
    (Arrays.read3_1 graph.coefficients) firstArray secondArray secondCall
  have thirdIncluded := finite_mode graphDecoded (Arrays.read3_2 free_surface.response.WAVES)
    (Arrays.read3_2 graph.coefficients) firstArray secondArray thirdCall
  have heightInside := add_encloses
    (add_encloses firstIncluded.1 secondIncluded.1 height01Call) thirdIncluded.1 heightCall
  have gradientXInside := add_encloses
    (add_encloses firstIncluded.2.1 secondIncluded.2.1 gradient01XCall) thirdIncluded.2.1 gradientXCall
  have gradientYInside := add_encloses
    (add_encloses firstIncluded.2.2 secondIncluded.2.2 gradient01YCall) thirdIncluded.2.2 gradientYCall
  have zInside := add_encloses (rayDecoded.origin 2)
    (mul_encloses (rayDecoded.direction 2) parameterInside dzCall) zCall
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Meaning.clearance, Meaning.position, Meaning.height]
      using sub_encloses zInside heightInside clearanceCall
  · simpa only [Meaning.derivative, Meaning.slope]
      using sub_encloses (rayDecoded.direction 2)
        (add_encloses (mul_encloses gradientXInside (rayDecoded.direction 0) directionXCall)
          (mul_encloses gradientYInside (rayDecoded.direction 1) directionYCall) horizontalCall) derivativeCall
  · simpa only [Arrays.make0, Meaning.slope] using gradientXInside
  · simpa only [Arrays.make1, Meaning.slope] using gradientYInside

#print axioms point_encloses

end Navier.FreeSurfaceGeometrySource.Point
