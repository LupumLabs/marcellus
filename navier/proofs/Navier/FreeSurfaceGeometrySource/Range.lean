import Navier.FreeSurfaceGeometrySource.Point
import Navier.FreeSurfaceGeometrySource.Rates
import Navier.FreeSurfaceGeometrySource.Taylor

/-! The actual interval widening encloses every real parameter at the stated
represented radius, including all points between sampled parameters. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Range

open free_surface.geometry Arithmetic Flow Products
open Navier.FreeSurface.PhaseSource (arrayWord)

theorem over_interval_encloses {graph : Graph} {ray : Ray} {words : RayWords}
    {center radius : I128} {work after : Meter} {point : kernel.Point}
    {rates : kernel.Rates} {returned : Interval × Interval × Array Interval 2#usize}
    {parameter : ℝ}
    (graphSound : AdmissionGraph.Sound graph) (rayDecoded : Meaning.RayDecoded ray words)
    (ratesSound : Rates.Sound graph words rates)
    (pointCall : kernel.point graph ray center work = ok (.Ok point, after))
    (distance : |parameter-(center.val : ℝ)/scale| * scale ≤ radius.val)
    (called : kernel.over_interval point radius rates = ok (.Ok returned)) :
    Contains returned.1 (Meaning.clearance graph words parameter) ∧
      Contains returned.2.1 (Meaning.derivative graph words parameter) ∧
      ∀ axis, Contains (arrayWord returned.2.2 axis) (Calculus.slopeAlong graph words axis parameter) := by
  simp only [kernel.over_interval, fixed.Enclosure.point, bind_tc_ok] at called
  obtain ⟨magnitude, magnitudeCall, tail⟩ := continued called (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨first, firstCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨squared, squaredCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨second, secondCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨half, halfCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, lift] at tail
  obtain ⟨clearanceRadius, clearanceRadiusCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨derivativeRadius, derivativeRadiusCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Arrays.read0] at tail
  obtain ⟨gradientRadius0, gradientRadius0Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradient0, gradient0Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Arrays.read1] at tail
  obtain ⟨gradientRadius1, gradientRadius1Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradient1, gradient1Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨clearance, clearanceCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨derivative, derivativeCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
  cases tail
  let midpoint : ℝ := (center.val : ℝ)/scale
  let r : ℝ := (radius.val : ℝ)/scale
  let c : ℝ := (rates.curvature.val : ℝ)/scale
  have pointData := Point.point_encloses graphSound.decoded rayDecoded pointCall
  have close : |parameter-midpoint| ≤ r := (le_div_iff₀ scale_pos).mpr distance
  have radiusNonnegative : 0 ≤ r := (abs_nonneg _).trans close
  have curvatureNonnegative : 0 ≤ c :=
    div_nonneg (by exact_mod_cast Rates.curvature_nonnegative ratesSound) scale_pos.le
  have curvatureBound := Rates.curvature_encloses ratesSound
  have derivativeMagnitude := Magnitude.magnitude_bounds pointData.2.1 magnitudeCall
  have magnitudeBound : |Meaning.derivative graph words midpoint| ≤ (magnitude.val : ℝ)/scale :=
    (le_div_iff₀ scale_pos).mpr derivativeMagnitude.2
  have firstInside := mul_encloses (Arithmetic.point_encloses magnitude).2
    (Arithmetic.point_encloses radius).2 firstCall
  have secondInside := mul_encloses (Arithmetic.point_encloses rates.curvature).2
    (Squares.square_encloses (Arithmetic.point_encloses radius).2 squaredCall) secondCall
  have firstBound : |Meaning.derivative graph words midpoint| * r*scale ≤ first.upper.val :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right magnitudeBound radiusNonnegative) scale_pos.le).trans firstInside.2
  have halfInteger := (ceil_bounds halfCall).2.1
  have halfReal : (second.upper.val : ℝ) ≤ (half.val : ℝ)*2 := by exact_mod_cast halfInteger
  have halfBound : (c*r^2/2)*scale ≤ half.val := by
    have upper := secondInside.2
    change c*(r*r)*scale ≤ (second.upper.val : ℝ) at upper
    nlinarith only [upper, halfReal]
  have clearanceRadiusValue := checked_add_value (checked_success clearanceRadiusCall)
  have clearanceRadiusReal : (clearanceRadius.val : ℝ) = first.upper.val+(half.val : ℝ) := by
    exact_mod_cast clearanceRadiusValue
  have clearanceVariation := mul_le_mul_of_nonneg_right
    (Taylor.clearance_variation curvatureBound curvatureNonnegative radiusNonnegative close) scale_pos.le
  have clearanceDistance : |Meaning.clearance graph words parameter-
        Meaning.clearance graph words midpoint| * scale ≤ clearanceRadius.val := by
    rw [clearanceRadiusReal]
    nlinarith only [clearanceVariation, firstBound, halfBound]
  have derivativeInside := mul_encloses (Arithmetic.point_encloses rates.curvature).2
    (Arithmetic.point_encloses radius).2 derivativeRadiusCall
  have derivativeVariation := (Taylor.derivative_variation curvatureBound).trans
    (mul_le_mul_of_nonneg_left close curvatureNonnegative)
  have derivativeDistance := (mul_le_mul_of_nonneg_right derivativeVariation scale_pos.le).trans
    derivativeInside.2
  have gradientInside0 := mul_encloses (Arithmetic.point_encloses (arrayWord rates.gradient 0)).2
    (Arithmetic.point_encloses radius).2 gradientRadius0Call
  have gradientInside1 := mul_encloses (Arithmetic.point_encloses (arrayWord rates.gradient 1)).2
    (Arithmetic.point_encloses radius).2 gradientRadius1Call
  have gradientNonnegative0 : 0 ≤ ((arrayWord rates.gradient 0).val : ℝ)/scale :=
    div_nonneg (by exact_mod_cast Rates.gradient_nonnegative graphSound ratesSound 0) scale_pos.le
  have gradientNonnegative1 : 0 ≤ ((arrayWord rates.gradient 1).val : ℝ)/scale :=
    div_nonneg (by exact_mod_cast Rates.gradient_nonnegative graphSound ratesSound 1) scale_pos.le
  have gradientVariation0 := (Taylor.gradient_variation (Rates.gradient_encloses graphSound ratesSound 0)).trans
    (mul_le_mul_of_nonneg_left close gradientNonnegative0)
  have gradientVariation1 := (Taylor.gradient_variation (Rates.gradient_encloses graphSound ratesSound 1)).trans
    (mul_le_mul_of_nonneg_left close gradientNonnegative1)
  have gradientDistance0 := (mul_le_mul_of_nonneg_right gradientVariation0 scale_pos.le).trans
    gradientInside0.2
  have gradientDistance1 := (mul_le_mul_of_nonneg_right gradientVariation1 scale_pos.le).trans
    gradientInside1.2
  refine ⟨Expansion.expand_encloses pointData.1 clearanceDistance clearanceCall,
    Expansion.expand_encloses pointData.2.1 derivativeDistance derivativeCall, ?_⟩
  intro axis
  fin_cases axis
  · simpa [arrayWord, Array.make] using Expansion.expand_encloses pointData.2.2.1 gradientDistance0 gradient0Call
  · simpa [arrayWord, Array.make] using Expansion.expand_encloses pointData.2.2.2 gradientDistance1 gradient1Call

#print axioms over_interval_encloses

end Navier.FreeSurfaceGeometrySource.Range
