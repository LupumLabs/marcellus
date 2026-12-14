import Navier.FreeSurfaceGeometrySource.Quadratures
import Navier.FreeSurfaceGeometrySource.Products
import Navier.FreeSurfaceGeometrySource.Machine
import Navier.FreeSurfaceGeometrySource.Flow
import Navier.FreeSurfaceGeometrySource.Arrays

/-! Numerical inclusion for an actual successful mode contribution. Every
array selection, work action, phase call and checked arithmetic call is exposed
from the emitted body; no caller validity flag supplies geometry authority. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Contribution

open free_surface.geometry Arithmetic Flow Products
open Navier.FreeSurface.PhaseSource (arrayWord array_read)

theorem contribution_encloses
    {graph : Graph} {mode : Usize} {wave : Array I32 2#usize}
    {coefficients : Array Interval 2#usize}
    {coordinates : Array free_surface.phase.TurnCoordinate 2#usize}
    {errors : Array I128 2#usize} {work after : Meter} {returned : kernel.Contribution}
    {a b kappa x y : ℝ}
    (waveRead : Array.index_usize free_surface.response.WAVES mode = ok wave)
    (coefficientRead : Array.index_usize graph.coefficients mode = ok coefficients)
    (firstMode : 0 ≤ (arrayWord wave 0).val) (secondMode : 0 ≤ (arrayWord wave 1).val)
    (first : Quadratures.CoordinateBound (arrayWord coordinates 0) (arrayWord errors 0) x)
    (second : Quadratures.CoordinateBound (arrayWord coordinates 1) (arrayWord errors 1) y)
    (aInside : Contains (arrayWord coefficients 0) a)
    (bInside : Contains (arrayWord coefficients 1) b) (kInside : Contains graph.k0 kappa)
    (called : kernel.contribution graph mode coordinates errors work = ok (.Ok returned, after)) :
    let angle := ((arrayWord wave 0).val : ℝ)*x+((arrayWord wave 1).val : ℝ)*y
    let cosine := Real.sqrt 2*Real.cos angle
    let sine := Real.sqrt 2*Real.sin angle
    Contains returned.height (a*cosine+b*sine) ∧
      Contains (arrayWord returned.gradient 0) ((b*cosine-a*sine)*kappa*((arrayWord wave 0).val : ℝ)) ∧
      Contains (arrayWord returned.gradient 1) ((b*cosine-a*sine)*kappa*((arrayWord wave 1).val : ℝ)) := by
  have wave0 := Arrays.read0 wave
  have wave1 := Arrays.read1 wave
  have error0 := Arrays.read0 errors
  have error1 := Arrays.read1 errors
  have coefficient0 := Arrays.read0 coefficients
  have coefficient1 := Arrays.read1 coefficients
  obtain ⟨evaluated, evaluation, _⟩ := PhaseIdentity.evaluate_encloses wave coordinates
  obtain ⟨scaled0, scaled0Call, scaled0Value⟩ := Machine.i32_scaled (arrayWord wave 0)
  obtain ⟨scaled1, scaled1Call, scaled1Value⟩ := Machine.i32_scaled (arrayWord wave 1)
  simp only [kernel.contribution, waveRead, wave0, wave1, error0, error1,
    coefficientRead, coefficient0, coefficient1, lift, bind_tc_ok] at called
  obtain ⟨firstError, firstErrorCall, tail⟩ := state_continued called (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, work, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  have firstErrorValue := checked_mul_value (checked_success firstErrorCall)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨secondError, secondErrorCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, work, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  have secondErrorValue := checked_mul_value (checked_success secondErrorCall)
  simp only [bind_tc_ok] at tail
  obtain ⟨totalError, totalErrorCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, work, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  have totalErrorValue := checked_add_value (checked_success totalErrorCall)
  simp only [bind_tc_ok] at tail
  obtain ⟨phaseError, phaseErrorCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, work, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  have phaseErrorValue := checked_mul_value (checked_success phaseErrorCall)
  simp only [bind_tc_ok] at tail
  obtain ⟨phaseUnit, charged, phaseCall, tail⟩ := action_continued tail (by
    intro failure prior
    refine ⟨failure, prior, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, evaluation, free_surface.phase.PhaseEnclosure.impl.cosine,
    free_surface.phase.PhaseEnclosure.impl.sine, free_surface.phase.Q48Interval.lower_q48,
    free_surface.phase.Q48Interval.upper_q48] at tail
  obtain ⟨cosine, cosineCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨sine, sineCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨aCosine, aCosineCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨bSine, bSineCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨height, heightCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨bCosine, bCosineCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨aSine, aSineCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨difference, differenceCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨derivative, derivativeCall, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok, scale_call, scaled0Call, scaled1Call, fixed.Enclosure.point] at tail
  obtain ⟨gradient0, gradient0Call, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradient1, gradient1Call, tail⟩ := state_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, charged, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at tail
  obtain ⟨same, _⟩ := tail
  cases same
  have firstCast := core.convert.num.FromI128I32.from_val_eq (arrayWord wave 0)
  have secondCast := core.convert.num.FromI128I32.from_val_eq (arrayWord wave 1)
  rw [firstCast] at firstErrorValue
  rw [secondCast] at secondErrorValue
  norm_num at phaseErrorValue
  have radiusMeaning : phaseError.val =
      2*((arrayWord wave 0).val*(arrayWord errors 0).val+
        (arrayWord wave 1).val*(arrayWord errors 1).val) := by
    rw [totalErrorValue, firstErrorValue, secondErrorValue] at phaseErrorValue
    nlinarith
  have budget : 2*(((arrayWord wave 0).val : ℝ)*(arrayWord errors 0).val+
      ((arrayWord wave 1).val : ℝ)*(arrayWord errors 1).val) ≤ phaseError.val := by
    exact_mod_cast radiusMeaning.symm.le
  have phases := Quadratures.expanded_phase firstMode secondMode first second budget
    evaluation cosineCall sineCall
  have heightInside := add_encloses (mul_encloses aInside phases.1 aCosineCall)
    (mul_encloses bInside phases.2 bSineCall) heightCall
  have derivativeInside := mul_encloses
    (sub_encloses (mul_encloses bInside phases.1 bCosineCall)
      (mul_encloses aInside phases.2 aSineCall) differenceCall) kInside derivativeCall
  have firstInside : Contains {lower := scaled0, upper := scaled0} ((arrayWord wave 0).val : ℝ) := by
    convert (point_encloses scaled0).2 using 1
    rw [scaled0Value]
    norm_num [scale]
  have secondInside : Contains {lower := scaled1, upper := scaled1} ((arrayWord wave 1).val : ℝ) := by
    convert (point_encloses scaled1).2 using 1
    rw [scaled1Value]
    norm_num [scale]
  exact ⟨heightInside,
    by simpa [arrayWord, Array.make] using mul_encloses derivativeInside firstInside gradient0Call,
    by simpa [arrayWord, Array.make] using mul_encloses derivativeInside secondInside gradient1Call⟩

#print axioms contribution_encloses

end Navier.FreeSurfaceGeometrySource.Contribution
