import Navier.XPatchCallerAssemblyCapture.Publication
import Navier.Grid3.XPatchRadauPreparation
import Navier.Grid3.XPatchRadauReturned

/-! The successful public X patch, its reducer, and the subsequent sample
check refer to the same returned frame and stored operands. -/

namespace Navier.Grid3.XPatchRadauPublication

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3.layout (Layout3)
open NavierRadauEndpointLimitCapture.cartesian.grid3 (Grid3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.XPatchCallerAssemblyCapture (Table WeightBudgetLaws publishes_x reductionInput)
open NavierXPatchCallerAssemblyCapture (PlanCall PointCall IntegralCall)
open NavierXPatchCallerAssemblyCapture.cartesian.stokes3.stress.patch (PatchTraction3Limits)
open NavierXPatchCallerAssemblyCapture.cartesian.stokes3.stress.patch.StaggeredStress3 (patch_traction)
open NavierXPatchCallerCapture (StressRead)
open NavierXPatchCallerCapture.cartesian.stokes3.stress (StaggeredStress3)
open NavierXPatchReductionSource.cartesian.stokes3 (Stokes3Budget)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch (PeriodicPatch3)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch.reduction (PreparedPatch)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch.arithmetic (Integer)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch.weights (PatchWeight3)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open NavierXPatchNormalSampleCapture (F64)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Navier.XPatchNormalSampleBoundCapture
open Navier.XPatchReductionSource (XInputs patchWords sampleX weightsX xComponent)
open Navier.PeriodicPatchTractionSource
open XPatchRadauReturned (MatchedX)
open FaceTable

set_option autoImplicit false

noncomputable section

private theorem owner_grid (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate) (patch : PeriodicPatch3)
    (pressure : Integer) (out : PatchTraction3) :
    (reductionInput stress patch pressure out).grid = p.source.current.velocity.operator.grid := by
  change stress.frame.velocity.operator.grid = p.source.current.velocity.operator.grid
  rw [owner, inputs.endpointOperator]

private theorem fit_reduction (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate) (patch : PeriodicPatch3)
    (axis : patch.axis = NavierGrid3Source.cartesian.grid3.Axis3.X)
    (pressure : Integer) (out : PatchTraction3) (outward : Geometry.OutwardTables p out)
    (count : out.samples.val.length = (sourceLayout p).cells.val) :
    XInputs (reductionInput stress patch pressure out) := by
  let reduction := reductionInput stress patch pressure out
  have layout : reduction.grid.layout = sourceLayout p :=
    congrArg Grid3.layout (owner_grid p inputs stress owner patch pressure out)
  refine ⟨layout.symm ▸ inputs.admitted, axis, ?_, ?_, ?_, ?_⟩
  · exact count.trans (congrArg (fun grid => grid.cells.val) layout.symm)
  · rw [layout]
    exact outward.fits.x
  · rw [layout]
    exact outward.fits.y
  · rw [layout]
    exact outward.fits.z

private theorem words_match (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate) (patch : PeriodicPatch3)
    (pressure : Integer) (out : PatchTraction3) (samePatch : out.patch = patch) :
    patchWords (reductionInput stress patch pressure out) = (Geometry.geometry out).words p := by
  have lengths : stress.frame.velocity.operator.grid.lengths = p.source.current.velocity.operator.grid.lengths := by
    rw [owner, inputs.endpointOperator]
  have y := congrArg (fun words : Std.Array F64 3#usize =>
    (words.val[1]'(by rw [words.property]; decide)).bits) lengths
  have z := congrArg (fun words : Std.Array F64 3#usize =>
    (words.val[2]'(by rw [words.property]; decide)).bits) lengths
  rw [← samePatch]
  simp only [patchWords, reductionInput, Geometry.geometry, XPatchRadauPressure.PatchGeometry.words,
    Navier.XPatchReductionSource.isNegative]
  congr 1

private theorem weights_across_layout {left right : Layout3} (layout : left = right)
    (a : AdmittedIntegerLayout left) (b : AdmittedIntegerLayout right)
    (tables : XPatchPressure.Tables right) (cell : Cells left) :
    XPatchPressureTerm.weightsAt a (layout.symm ▸ tables) cell =
      XPatchPressureTerm.weightsAt b tables (Fin.cast (congrArg (fun g => g.cells.val) layout) cell) := by
  subst right
  rfl

private theorem coordinate_values {left right : Layout3} (layout : left = right)
    (a : AdmittedIntegerLayout left) (b : AdmittedIntegerLayout right) (cell : Cells left) :
    let lhs := Coordinates.decode left a cell
    let rhs := Coordinates.decode right b (Fin.cast (congrArg (fun g => g.cells.val) layout) cell)
    lhs.1.val = rhs.1.val ∧ lhs.2.1.val = rhs.2.1.val ∧ lhs.2.2.val = rhs.2.2.val := by
  subst right
  exact ⟨rfl, rfl, rfl⟩

private def table_at (out : PatchTraction3) (axis : Fin (3#usize).val) : Table :=
  out.tables.val[axis.val]'(by rw [out.tables.property]; exact axis.isLt)

private def normal_weight (table : Table) (i : Nat) (inside : i < table.val.length) : PatchWeight3 :=
  let row := table.val[i]'inside
  row.val[0]'(by rw [row.property]; decide)

private theorem weight_at_same_index (table : Table) {n : Nat} (length : table.val.length = n)
    (i : Nat) (j : Fin n) (same : i = j.val) :
    normal_weight table i (by rw [length, same]; exact j.isLt) =
      normal_weight table j.val (by rw [length]; exact j.isLt) := by
  subst i
  rfl

private theorem match_reduction (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate) (patch : PeriodicPatch3)
    (pressure : Integer) (out : PatchTraction3) (samePatch : out.patch = patch)
    (fits : ObservationFits p out) (outward : Geometry.OutwardTables p out)
    (fit : XInputs (reductionInput stress patch pressure out)) :
    MatchedX p out fits outward (reductionInput stress patch pressure out) fit := by
  let reduction := reductionInput stress patch pressure out
  have grid := owner_grid p inputs stress owner patch pressure out
  have layout : reduction.grid.layout = sourceLayout p := congrArg Grid3.layout grid
  refine ⟨grid, words_match p inputs stress owner patch pressure out samePatch, ?_, ?_⟩
  · funext cell
    rfl
  · intro cell
    change weightsX reduction fit cell =
      XPatchPressureTerm.weightsAt fit.admitted (layout.symm ▸ Geometry.tables p out outward.fits) cell
    rw [weights_across_layout layout fit.admitted inputs.admitted]
    obtain ⟨sameX, sameY, sameZ⟩ := coordinate_values layout fit.admitted inputs.admitted cell
    let coords := Coordinates.decode (sourceLayout p) inputs.admitted
      (Fin.cast (congrArg (fun g => g.cells.val) layout) cell)
    have x := weight_at_same_index (table_at out ⟨0, by decide⟩) outward.fits.x _ coords.1 sameX
    have y := weight_at_same_index (table_at out ⟨1, by decide⟩) outward.fits.y _ coords.2.1 sameY
    have z := weight_at_same_index (table_at out ⟨2, by decide⟩) outward.fits.z _ coords.2.2 sameZ
    simp only [weightsX, XPatchPressureTerm.weightsAt, Geometry.tables]
    congr 1
    simp only [List.cons.injEq, and_true]
    exact ⟨x, y, z⟩

/-- Bound the discrete centre returned by the successful emitted X patch of the
same Radau candidate. The signed sample bound uses that exact observation. -/
theorem published_error [NavierSource.ProgramOperations]
    (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (plan : PlanCall) (point : PointCall) (integral : IntegralCall) (normal shear : StressRead)
    (weightBudgets : WeightBudgetLaws point integral)
    (stress : StaggeredStress3) (owner : stress.frame = p.candidate)
    (patch : PeriodicPatch3) (limits : PatchTraction3Limits)
    (axis : patch.axis = NavierGrid3Source.cartesian.grid3.Axis3.X)
    (budget after : Stokes3Budget) (out : PatchTraction3)
    (actual : patch_traction plan point integral normal shear stress patch limits budget = ok (.Ok out, after))
    (outward : Geometry.OutwardTables p out)
    (sampleRadius : ℝ) (samples : Geometry.SignedSampleBound p inputs out sampleRadius)
    (pRef w : Cells (sourceLayout p) → ℝ) (positive : ∀ axis, 0 < inverseValue p axis)
    {pressureRadius : ℝ} (nonnegative : 0 ≤ pressureRadius)
    (margin : XPatchRadauScaledDual.PressureMargin p inputs (Geometry.geometry out) pRef w pressureRadius) :
    let component := xComponent out.components
    Word104.FiniteWord component.center ∧ Word104.FiniteWord component.radius ∧
    0 ≤ Word104.decoded component.radius ∧
    |Word104.decoded component.center -
      XPatchRadauScaledDual.correctedReference p inputs (Geometry.geometry out)
        (XPatchNormalSample.viscousX p inputs) pRef w| ≤
      Word104.decoded component.radius + pressureRadius + sampleRadius := by
  obtain ⟨pub⟩ := publishes_x plan point integral normal shear weightBudgets stress patch limits axis budget after out actual
  obtain ⟨count, summed⟩ := XPatchRadauPreparation.prepare_cells_endpoint_pressure p inputs stress owner
    normal shear pub.reserveSamples out.samples pub.afterTables pub.afterSamples pub.pressure
    pub.sampleStartsEmpty pub.samplePreparation
  let fits : ObservationFits p out := ⟨pub.frame.trans owner, by rw [pub.geometry]; exact axis, count⟩
  let reduction := reductionInput stress patch pub.pressure out
  let fit := fit_reduction p inputs stress owner patch axis pub.pressure out outward count
  have matching := match_reduction p inputs stress owner patch pub.pressure out pub.geometry fits outward fit
  obtain ⟨rows⟩ := endpoint_rows_exist p inputs
  exact XPatchRadauReturned.returned_error p inputs rows out fits outward reduction fit matching summed
    pub.afterSamples after pub.evaluation sampleRadius samples pRef w
    positive nonnegative margin

end
end Navier.Grid3.XPatchRadauPublication

/-- info: 'Navier.Grid3.XPatchRadauPublication.published_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchRadauPublication.published_error
