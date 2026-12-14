import Navier.XPatchReductionSource.RoundedEvaluation
import Navier.XPatchNormalSampleCapture.Observation
import Navier.Grid3.XPatchRadauScaledDual

/-! The arithmetic and discrete pressure bounds share the exact signed fold read from
one returned X patch. The caller supplies the relation between its borrowed
reduction input and the retained observation. -/

namespace Navier.Grid3.XPatchRadauReturned

open Aeneas Aeneas.Std Result
open FaceTable
open NavierGrid3Source.cartesian.grid3.layout (Layout3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierRadauEndpointLimitCapture.cartesian.grid3 (Grid3)
open Navier.RadauEndpointTermsCapture
open Navier.PeriodicPatchTractionSource
open Navier.XPatchReductionSource (XInputs patchWords sampleX weightsX xComponent)
open NavierXPatchReductionSource.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch.reduction (PreparedPatch)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Navier.XPatchNormalSampleBoundCapture

set_option autoImplicit false

noncomputable section

private def pullWords {left right : Layout3} (same : left = right)
    (words : Cells right → U64) (cell : Cells left) : U64 :=
  words (Fin.cast (congrArg (fun grid => grid.cells.val) same) cell)

private def pullTables {left right : Layout3} (same : left = right)
    (tables : XPatchPressure.Tables right) : XPatchPressure.Tables left :=
  same.symm ▸ tables

private theorem tables_enclose {left right : Layout3} (same : left = right)
    (words : XPatchPressure.Words) (tables : XPatchPressure.Tables right)
    (outward : XPatchPressure.TablesEnclose words tables) :
    XPatchPressure.TablesEnclose words (pullTables same tables) := by
  subst right
  exact outward

private theorem pressure_list {left right : Layout3} (same : left = right)
    (words : Cells right → U64) : List.ofFn (pullWords same words) = List.ofFn words := by
  subst right
  rfl

private theorem fold_pull {left right : Layout3} (same : left = right)
    (admitted : AdmittedIntegerLayout left) (owner : AdmittedIntegerLayout right)
    (words : XPatchPressure.Words) (sample pressure : Cells right → U64) :
    XPatchPressure.fold admitted words (XPatchPressure.decode (pullWords same sample))
      (XPatchPressure.decode (pullWords same pressure)) =
    XPatchPressure.fold owner words (XPatchPressure.decode sample) (XPatchPressure.decode pressure) := by
  subst right
  rfl

private theorem layout_match (p : PreparedRadauTransport3) (reduction : PreparedPatch)
    (grid : reduction.grid = p.source.current.velocity.operator.grid) :
    reduction.grid.layout = sourceLayout p :=
  congrArg Grid3.layout grid

/-- The X reduction's own geometry, diagonal samples and slot-zero table
endpoints match the exact words read from the retained observation. -/
structure MatchedX (p : PreparedRadauTransport3) (obs : PatchTraction3) (fits : ObservationFits p obs)
    (outward : Geometry.OutwardTables p obs) (reduction : PreparedPatch) (fit : XInputs reduction) : Prop where
  grid : reduction.grid = p.source.current.velocity.operator.grid
  words : patchWords reduction = (Geometry.geometry obs).words p
  samples : sampleX reduction fit = pullWords (layout_match p reduction grid) (sampleWords p obs fits)
  weights : ∀ cell, weightsX reduction fit cell = XPatchPressureTerm.weightsAt fit.admitted
    (pullTables (layout_match p reduction grid) (Geometry.tables p obs outward.fits)) cell

/-- The returned X centre has one arithmetic radius, one scaled pressure
margin and a signed sample bound on this retained observation. -/
theorem returned_error (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (rows : EndpointRows p) (obs : PatchTraction3) (fits : ObservationFits p obs)
    (outward : Geometry.OutwardTables p obs)
    (reduction : PreparedPatch) (fit : XInputs reduction)
    (matched : MatchedX p obs fits outward reduction fit)
    (summed : PressureSum.accumulate (List.ofFn (XPatchRadauPressure.endpointWords p inputs))
      PressureSum.initial = ok (.Ok reduction.pressure))
    (reductionBudget reductionAfter : Stokes3Budget)
    (returned : PreparedPatch.evaluate reduction reductionBudget = ok (.Ok obs.components, reductionAfter))
    (sampleRadius : ℝ) (samples : Geometry.SignedSampleBound p inputs obs sampleRadius)
    (pRef w : Cells (sourceLayout p) → ℝ) (positive : ∀ axis, 0 < inverseValue p axis)
    {pressureRadius : ℝ} (nonnegative : 0 ≤ pressureRadius)
    (margin : XPatchRadauScaledDual.PressureMargin p inputs (Geometry.geometry obs) pRef w pressureRadius) :
    let component := xComponent obs.components
    Word104.FiniteWord component.center ∧ Word104.FiniteWord component.radius ∧
    0 ≤ Word104.decoded component.radius ∧
    |Word104.decoded component.center -
      XPatchRadauScaledDual.correctedReference p inputs (Geometry.geometry obs)
        (XPatchNormalSample.viscousX p inputs) pRef w| ≤
      Word104.decoded component.radius + pressureRadius + sampleRadius := by
  have same := layout_match p reduction matched.grid
  let pressure := XPatchRadauPressure.endpointWords p inputs
  let tables := pullTables same (Geometry.tables p obs outward.fits)
  have encloses : XPatchPressure.TablesEnclose (patchWords reduction) tables :=
    matched.words.symm ▸ tables_enclose same _ _ outward.enclosure
  have scanned : PressureSum.accumulate (List.ofFn (pullWords same pressure)) PressureSum.initial =
      ok (.Ok reduction.pressure) := (pressure_list same pressure).symm ▸ summed
  obtain ⟨finiteCenter, finiteRadius, radiusNonnegative, arithmetic⟩ :=
    Navier.XPatchReductionSource.evaluate_encloses_fold reduction fit reductionBudget reductionAfter
      obs.components (pullWords same pressure) tables encloses matched.weights scanned returned
  rw [matched.words, matched.samples, fold_pull same fit.admitted inputs.admitted,
    XPatchRadauPressure.endpointWords_decode] at arithmetic
  have defectBound := XPatchRadauScaledDual.fold_error p inputs rows (Geometry.geometry obs)
    (sampleWords p obs fits) (XPatchNormalSample.viscousX p inputs) pRef w positive nonnegative margin
    (samples fits)
  let center := Word104.decoded (xComponent obs.components).center
  let fold := XPatchPressure.fold inputs.admitted ((Geometry.geometry obs).words p)
    (XPatchPressure.decode (sampleWords p obs fits)) (pressureValues p inputs 1)
  let reference := XPatchRadauScaledDual.correctedReference p inputs (Geometry.geometry obs)
    (XPatchNormalSample.viscousX p inputs) pRef w
  refine ⟨finiteCenter, finiteRadius, radiusNonnegative, ?_⟩
  change |center - reference| ≤
    Word104.decoded (xComponent obs.components).radius + pressureRadius + sampleRadius
  calc
    _ ≤ |center - fold| + |fold - reference| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm center fold, add_assoc]
      exact add_le_add arithmetic defectBound

end
end Navier.Grid3.XPatchRadauReturned

/-- info: 'Navier.Grid3.XPatchRadauReturned.returned_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauReturned.returned_error
